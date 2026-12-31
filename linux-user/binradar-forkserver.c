#include "binradar-forkserver.h"

#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <sys/resource.h>
#ifdef __linux__
#include <sys/syscall.h>
/* QEMU's bundled Linux headers predate pidfd_open. Its syscall number is
 * fixed for the x86-64 LP64 host ABI; do not apply it to x32 or other hosts. */
#if !defined(SYS_pidfd_open) && defined(__x86_64__) && !defined(__ILP32__)
#define SYS_pidfd_open 434
#endif
#endif
#include <sys/wait.h>
#include <unistd.h>

int binradar_forkserver_read_exact(int fd, void *buffer, size_t length)
{
    uint8_t *bytes = buffer;
    size_t total = 0;
    while (total < length) {
        ssize_t count = read(fd, bytes + total, length - total);
        if (count < 0 && errno == EINTR) continue;
        if (count <= 0) return -1;
        total += (size_t)count;
    }
    return 0;
}

int binradar_forkserver_write_exact(int fd, const void *buffer,
                                            size_t length)
{
    const uint8_t *bytes = buffer;
    size_t total = 0;
    while (total < length) {
        ssize_t count = write(fd, bytes + total, length - total);
        if (count < 0 && errno == EINTR) continue;
        if (count <= 0) return -1;
        total += (size_t)count;
    }
    return 0;
}

const char *binradar_forkserver_attempt_result_name(uint32_t result)
{
    switch (result) {
    case BINRADAR_FORKSERVER_ATTEMPT_COMPLETED: return "completed";
    case BINRADAR_FORKSERVER_ATTEMPT_NO_OBSERVATION: return "no-observation";
    case BINRADAR_FORKSERVER_ATTEMPT_UNUSABLE_EXIT: return "unusable-exit";
    case BINRADAR_FORKSERVER_ATTEMPT_TIMEOUT: return "timeout";
    case BINRADAR_FORKSERVER_ATTEMPT_CAPACITY: return "capacity";
    }
    return "invalid";
}

const char *binradar_forkserver_stop_reason_name(uint32_t reason)
{
    switch (reason) {
    case BINRADAR_FORKSERVER_STOP_CONTINUE: return "continue";
    case BINRADAR_FORKSERVER_STOP_EXHAUSTED: return "exhausted";
    case BINRADAR_FORKSERVER_STOP_BASELINE_UNAVAILABLE:
        return "baseline-unavailable";
    case BINRADAR_FORKSERVER_STOP_FAILURE_LIMIT: return "failure-limit";
    case BINRADAR_FORKSERVER_STOP_RESOURCE_FAILURE: return "resource-failure";
    case BINRADAR_FORKSERVER_STOP_CAPACITY: return "capacity";
    case BINRADAR_FORKSERVER_STOP_MISSING_ARTIFACT_ORACLE:
        return "missing-artifact-oracle";
    case BINRADAR_FORKSERVER_STOP_UNSUPPORTED_BOUNDARY:
        return "unsupported-boundary";
    case BINRADAR_FORKSERVER_STOP_NO_OBSERVATION_LIMIT:
        return "no-observation-limit";
    }
    return "invalid";
}

static int64_t binradar_parse_timeout_ms(const char *value)
{
    if (value == NULL) return -1;
    int64_t seconds = atoll(value);
    if (seconds <= 0 || seconds > INT64_MAX / 1000) return -1;
    return seconds * 1000;
}

static int64_t binradar_forkserver_child_timeout_ms(
    const BinradarForkserverDriver *driver, bool generation, uint32_t attempt)
{
    /* The full symbolic/OSPREY baseline needs more time than subsequent
     * observation-only children. A standalone explicit child cap covers
     * both unless the launcher supplies a separate baseline budget.
     * When a separate baseline budget is larger than the mutation default
     * (e.g. default 900s baseline / 60s mutation), scale mutation children
     * to at least ceil(2 * attempt-1 elapsed) capped by the baseline budget
     * so slow subjects do not fail every mutation at a fixed 60s cutoff. */
    const char *baseline_env = getenv("BINRADAR_FORKSERVER_BASELINE_TIMEOUT");
    const char *child_env = getenv("BINRADAR_FORKSERVER_CHILD_TIMEOUT");
    if (!generation) {
        return binradar_parse_timeout_ms(child_env);
    }
    int64_t baseline_ms = baseline_env != NULL
        ? binradar_parse_timeout_ms(baseline_env)
        : (child_env != NULL ? binradar_parse_timeout_ms(child_env) : 900000);
    if (attempt == 1) {
        return baseline_ms;
    }
    int64_t child_ms = child_env != NULL
        ? binradar_parse_timeout_ms(child_env) : 60000;
    if (driver != NULL && driver->baseline_elapsed_ms > 0 &&
        child_ms > 0 && baseline_ms > child_ms) {
        int64_t scaled_ms = driver->baseline_elapsed_ms <= (INT64_MAX - 999) / 2
            ? ((driver->baseline_elapsed_ms * 2 + 999) / 1000) * 1000
            : baseline_ms;
        if (scaled_ms > baseline_ms) scaled_ms = baseline_ms;
        if (scaled_ms > child_ms) child_ms = scaled_ms;
    }
    return child_ms;
}

static int64_t binradar_forkserver_attempt_deadline(void)
{
    const char *value = getenv("BINRADAR_FORKSERVER_ITERATION_TIMEOUT");
    if (value == NULL) return -1;
    int64_t seconds = atoll(value);
    if (seconds <= 0 || seconds > INT64_MAX / G_USEC_PER_SEC) return -1;
    return g_get_monotonic_time() + seconds * G_USEC_PER_SEC;
}

static bool binradar_forkserver_set_nonblock(int fd)
{
    int flags = fcntl(fd, F_GETFL);
    return flags >= 0 && fcntl(fd, F_SETFL, flags | O_NONBLOCK) == 0;
}

static int binradar_replay_setting(const char *name, int minimum, int fallback)
{
    const char *value = getenv(name);
    if (value == NULL) return fallback;
    char *end;
    errno = 0;
    int64_t parsed = g_ascii_strtoll(value, &end, 10);
    if (value[0] < '0' || value[0] > '9' || *end != '\0' || errno != 0 ||
        parsed < minimum || parsed > INT_MAX) {
        log_msg("[replay] [config-error] [name %s]\n", name);
        return -1;
    }
    return (int)parsed;
}

bool binradar_forkserver_driver_init(BinradarForkserverDriver *driver,
                                     int control_fd, int status_fd)
{
    const char *limit_text;
    if (driver == NULL || control_fd < 0 || status_fd < 0) return false;
    memset(driver, 0, sizeof(*driver));
    driver->control_fd = control_fd;
    driver->status_fd = status_fd;
    driver->replay_mode = g_strcmp0(getenv("BINRADAR_REPLAY_SERVER"), "1") == 0;
    driver->gpe_mode = g_strcmp0(getenv("BINRADAR_GPE_ENABLE"), "1") == 0;
    driver->cancel_fd = -1;
    if (driver->replay_mode) {
        int seconds = binradar_replay_setting("BINRADAR_REPLAY_CHILD_TIMEOUT", 1, 60);
        int limit = binradar_replay_setting(
            "BINRADAR_REPLAY_NO_OBSERVATION_LIMIT", 0, 64);
        if (seconds < 0 || limit < 0) return false;
        driver->replay_child_timeout_ms = (int64_t)seconds * 1000;
        driver->no_observation_limit = (uint32_t)limit;
        const char *fd = getenv("BINRADAR_REPLAY_CANCEL_FD");
        if (fd == NULL || atoi(fd) < 3) return false;
        driver->cancel_fd = atoi(fd);
        if (!binradar_forkserver_set_nonblock(driver->cancel_fd)) return false;
    }
    /* Consecutive-bad-attempt limit.  Child timeouts and unusable exits
     * advance it; a committed attempt resets it; an ordinary no-observation
     * miss leaves it alone so a long tail of mutation misses cannot stop a
     * healthy queue. */
    limit_text = getenv("BINRADAR_FORKSERVER_TIMEOUT_ABORT_COUNT");
    driver->bad_attempt_limit = limit_text != NULL
        ? atoi(limit_text) : BINRADAR_FORKSERVER_BAD_ATTEMPT_DEFAULT;
    driver->attempt_deadline_us = -1;
    return true;
}

bool binradar_forkserver_handshake(BinradarForkserverDriver *driver)
{
    const uint32_t version = driver != NULL && driver->gpe_mode
        ? (driver->replay_mode ? BINRADAR_FORKSERVER_PROTOCOL_GPE_REPLAY
                               : BINRADAR_FORKSERVER_PROTOCOL_GPE)
        : (driver != NULL && driver->replay_mode
            ? BINRADAR_FORKSERVER_PROTOCOL_REPLAY : BINRADAR_FORKSERVER_PROTOCOL_V6);
    const uint32_t expected = version ^ UINT32_MAX;
    uint32_t reply = 0;
    return driver != NULL &&
           binradar_forkserver_write_exact(driver->status_fd, &version,
                                            sizeof(version)) == 0 &&
           binradar_forkserver_read_exact(driver->control_fd, &reply,
                                           sizeof(reply)) == 0 &&
           reply == expected &&
           binradar_forkserver_write_exact(driver->status_fd, &version,
                                            sizeof(version)) == 0;
}

bool binradar_forkserver_next(BinradarForkserverDriver *driver,
                              uint32_t *was_killed)
{
    if (driver == NULL || was_killed == NULL ||
        binradar_forkserver_read_exact(driver->control_fd, was_killed,
                                       sizeof(*was_killed)) < 0) {
        return false;
    }
    binradar_forkserver_begin_attempt(driver);
    return true;
}

void binradar_forkserver_begin_attempt(BinradarForkserverDriver *driver)
{
    if (driver == NULL) return;
    driver->attempt++;
    driver->next_attempt = driver->attempt + 1u;
    driver->attempt_result = BINRADAR_FORKSERVER_ATTEMPT_COMPLETED;
    driver->last_wait_result = 0;
    driver->cancel_requested = false;
    /* A cancel token is consumed by wait_child for the request it targets;
     * draining here would silently drop a cutoff that arrived before fork. */
    driver->attempt_deadline_us = binradar_forkserver_attempt_deadline();
}

bool binradar_forkserver_next_command(BinradarForkserverDriver *driver,
                                      uint32_t *command)
{
    if (driver == NULL || command == NULL) return false;
    if (binradar_forkserver_read_exact(driver->control_fd, command,
                                       sizeof(*command)) < 0) {
        return false;
    }
    uint32_t request_id;
    if (binradar_forkserver_read_exact(driver->control_fd, &request_id,
                                       sizeof(request_id)) < 0 ||
        request_id == 0 || request_id <= driver->request_id) return false;
    driver->request_id = request_id;
    if (*command == BINRADAR_REPLAY_SHUTDOWN) return true;
    if (*command != BINRADAR_REPLAY_GENERATE &&
        *command != BINRADAR_REPLAY_FINISH &&
        *command != BINRADAR_REPLAY_CASE &&
        *command != BINRADAR_REPLAY_LIST &&
        *command != BINRADAR_REPLAY_VALIDATE &&
        *command != BINRADAR_REPLAY_INVENTORY) return false;
    driver->cancel_requested = false;
    return true;
}

bool binradar_forkserver_replay_case_request(BinradarForkserverDriver *driver,
                                             uint32_t *mutation,
                                             char **descriptor)
{
    uint32_t length = 0;
    if (driver == NULL || mutation == NULL || descriptor == NULL) return false;
    if (binradar_forkserver_read_exact(driver->control_fd, mutation,
                                       sizeof(*mutation)) < 0 ||
        binradar_forkserver_read_exact(driver->control_fd, &length,
                                       sizeof(length)) < 0) {
        return false;
    }
    if (length > (driver->gpe_mode ? BRGPE_LIMIT : BRCACHE_MAX_DESCRIPTOR)) return false;
    char *text = g_malloc0((gsize)length + 1u);
    if (length > 0 &&
        binradar_forkserver_read_exact(driver->control_fd, text, length) < 0) {
        g_free(text);
        return false;
    }
    text[length] = '\0';
    if (driver->gpe_mode) {
        *descriptor = brgpe_hex((const uint8_t *)text, length);
        g_free(text);
    } else {
        *descriptor = text;
    }
    return true;
}

bool binradar_forkserver_send_ack(BinradarForkserverDriver *driver,
                                  uint32_t code)
{
    if (driver == NULL) return false;
    uint32_t reply[3] = {BINRADAR_REPLAY_REPLY_ACK, driver->request_id, code};
    return driver != NULL &&
           binradar_forkserver_write_exact(driver->status_fd, reply,
                                            sizeof(reply)) == 0;
}

bool binradar_forkserver_send_replay_list(BinradarForkserverDriver *driver,
                                          const uint32_t *ids, uint32_t count)
{
    if (driver == NULL || (ids == NULL && count != 0)) return false;
    uint32_t header[3] = {BINRADAR_REPLAY_REPLY_LIST, driver->request_id, count};
    if (binradar_forkserver_write_exact(driver->status_fd, header,
                                         sizeof(header)) != 0) {
        return false;
    }
    return count == 0 ||
        binradar_forkserver_write_exact(driver->status_fd, ids,
                                         count * sizeof(*ids)) == 0;
}

bool binradar_forkserver_send_replay_case(BinradarForkserverDriver *driver,
                                          uint32_t source, uint32_t outcome,
                                          uint32_t reason, const char *text)
{
    const size_t length = text != NULL ? strlen(text) : 0;
    if (driver == NULL || length > BINRADAR_REPLAY_CASE_TEXT_MAX) return false;
    uint32_t header[6] = {BINRADAR_REPLAY_REPLY_CASE, driver->request_id, source, outcome,
                          reason, (uint32_t)length};
    return binradar_forkserver_write_exact(driver->status_fd, header,
                                            sizeof(header)) == 0 &&
        (length == 0 ||
         binradar_forkserver_write_exact(driver->status_fd, text, length) == 0);
}

int binradar_forkserver_wait_child(
    BinradarForkserverDriver *driver, pid_t child_pid,
    BinradarManager *cache, uint32_t *status_out,
    BinradarForkserverSalvage salvage, void *salvage_opaque)
{
    int status = 0;
    if (driver == NULL || status_out == NULL) return -1;
    bool generation = !driver->replay_case && cache && cache->cache_enabled &&
                      cache->patch_cnt == 0;
    int64_t wait_start_us = g_get_monotonic_time();
    int64_t child_timeout_ms = binradar_forkserver_child_timeout_ms(
        driver, generation, driver->attempt);
    if (driver->replay_case) {
        int64_t replay_timeout_ms = driver->replay_child_timeout_ms;
        if (child_timeout_ms < 0 || replay_timeout_ms < child_timeout_ms)
            child_timeout_ms = replay_timeout_ms;
    }
    int64_t child_deadline = child_timeout_ms >= 0
        ? wait_start_us + child_timeout_ms * 1000 : -1;
    enum { PATCH_FD, CAPTURE_FD, CANCEL_FD, CHILD_FD, POLL_FD_COUNT };
    struct pollfd poll_fds[POLL_FD_COUNT] = {
        [PATCH_FD] = {.fd = cache != NULL ? cache->patch_fd_r : -1,
                      .events = POLLIN},
        [CAPTURE_FD] = {.fd = cache != NULL ? cache->cache_fd_r : -1,
                        .events = POLLIN},
        [CANCEL_FD] = {.fd = driver->cancel_fd, .events = POLLIN},
        [CHILD_FD] = {.fd = -1, .events = POLLIN},
    };
    int result = -1;
    int saved_errno;
    bool reaped = false;
    bool drain_patch = false;
    bool drain_capture = false;

    /* Only ordinary verification needs per-hit debug copies. Parsing and
     * authentication still see every byte, including on all final drains. */
    bool log_patch_results = cache != NULL && !driver->replay_case && !generation;
    log_msg("[forkserver] [wait-child] [pid %d] [cache %p] [timeout-ms %ld]\n",
            (int)child_pid, (void *)cache, (long)child_timeout_ms);
    if (cache != NULL) {
        drain_patch = binradar_forkserver_set_nonblock(cache->patch_fd_r);
        int patch_errno = errno;
        if (cache->cache_fd_r >= 0) {
            drain_capture = binradar_forkserver_set_nonblock(cache->cache_fd_r);
        }
        if (!drain_patch || (cache->cache_fd_r >= 0 && !drain_capture)) {
            if (!drain_patch) errno = patch_errno;
            goto done;
        }
    }

#if defined(__linux__) && defined(SYS_pidfd_open)
    /* pidfd_open needs neither a SIGCHLD handler nor a changed signal mask.
     * It also covers a child that exited before this syscall. Old kernels,
     * seccomp filters and fd exhaustion retain the bounded polling fallback.
     * A successful pidfd is close-on-exec and owned only by this wait. */
    poll_fds[CHILD_FD].fd = syscall(SYS_pidfd_open, child_pid, 0);
#endif

    for (;;) {
        if (driver->cancel_fd >= 0) {
            ssize_t cancelled = read(driver->cancel_fd,
                driver->cancel_bytes + driver->cancel_bytes_used,
                sizeof(uint32_t) - driver->cancel_bytes_used);
            if (cancelled == 0) {
                errno = EPIPE;
                goto done;
            }
            if (cancelled < 0 && errno != EINTR &&
                errno != EAGAIN && errno != EWOULDBLOCK) goto done;
            if (cancelled > 0) driver->cancel_bytes_used += (size_t)cancelled;
            uint32_t cancel_id = 0;
            if (driver->cancel_bytes_used == sizeof(uint32_t)) {
                memcpy(&cancel_id, driver->cancel_bytes, sizeof(cancel_id));
                driver->cancel_bytes_used = 0;
            }
            if (cancel_id != 0 && cancel_id == driver->request_id) {
                result = 3;
                break;
            }
        }
        pid_t waited = waitpid(child_pid, &status, WNOHANG);
        if (waited == child_pid) {
            reaped = true;
            result = 0;
            break;
        }
        if (waited < 0) {
            if (errno == EINTR) continue;
            /* ECHILD means there is no longer a child to kill or reap. */
            reaped = errno == ECHILD;
            goto done;
        }
        int64_t now = g_get_monotonic_time();
        bool attempt_timeout = driver->attempt_deadline_us >= 0 &&
                               now >= driver->attempt_deadline_us;
        bool child_timeout = child_deadline >= 0 && now >= child_deadline;
        if (attempt_timeout || child_timeout) {
            log_msg(attempt_timeout
                    ? "[forkserver] [iteration-timeout] killing child %d\n"
                    : "[forkserver] [child-timeout] killing child %d after %ld ms\n",
                    (int)child_pid, (long)child_timeout_ms);
            result = attempt_timeout ? 2 : 1;
            break;
        }

        /* Without a pidfd, periodically check waitpid even if the inherited
         * write ends keep both evidence pipes open. Cancellation is polled in
         * either mode, including DIRECTED waits with no cache channels. */
        int poll_timeout_ms = poll_fds[CHILD_FD].fd >= 0 ? -1 : 50;
        int64_t deadline = child_deadline;
        if (driver->attempt_deadline_us >= 0 &&
            (deadline < 0 || driver->attempt_deadline_us < deadline)) {
            deadline = driver->attempt_deadline_us;
        }
        if (deadline >= 0) {
            int64_t remaining_us = deadline - now;
            int64_t remaining_ms = remaining_us / 1000 +
                                   (remaining_us % 1000 != 0);
            if (poll_timeout_ms < 0 || remaining_ms < poll_timeout_ms) {
                poll_timeout_ms = remaining_ms > INT_MAX
                    ? INT_MAX : (int)remaining_ms;
            }
        }
        int polled = poll(poll_fds, POLL_FD_COUNT, poll_timeout_ms);
        if (polled < 0 && errno == EINTR) continue;
        if (polled < 0) goto done;
        for (unsigned i = 0; i < POLL_FD_COUNT; i++) {
            if (poll_fds[i].revents & POLLNVAL) {
                errno = EBADF;
                goto done;
            }
        }
        if (poll_fds[PATCH_FD].revents & (POLLIN | POLLHUP | POLLERR)) {
            binradar_cache_drain_patch(cache, log_patch_results);
            if (poll_fds[PATCH_FD].revents & POLLHUP)
                poll_fds[PATCH_FD].fd = -1;
        }
        if (poll_fds[CAPTURE_FD].revents & (POLLIN | POLLHUP | POLLERR)) {
            binradar_cache_drain_capture(cache);
            if (poll_fds[CAPTURE_FD].revents & POLLHUP)
                poll_fds[CAPTURE_FD].fd = -1;
        }
    }

done:
    saved_errno = errno;
    if (!reaped) {
        kill(child_pid, SIGKILL);
        /* Keep usage local to the killed child, not cumulative across earlier
         * attempts. Interrupted blocking reaps must still finish ownership. */
        struct rusage child_usage;
        struct rusage *usage = result == 1 || result == 2 ? &child_usage : NULL;
        pid_t waited;
        do {
            waited = wait4(child_pid, &status, 0, usage);
        } while (waited < 0 && errno == EINTR);
        if (waited < 0) {
            result = -1;
            saved_errno = errno;
        } else if (result == 1 || result == 2) {
            log_msg("[forkserver] [child-cpu] [pid %d] [user-ms %ld] "
                    "[sys-ms %ld] [max-rss-kb %ld]\n", (int)child_pid,
                    (long)(child_usage.ru_utime.tv_sec * 1000 +
                           child_usage.ru_utime.tv_usec / 1000),
                    (long)(child_usage.ru_stime.tv_sec * 1000 +
                           child_usage.ru_stime.tv_usec / 1000),
                    (long)child_usage.ru_maxrss);
        }
    }
    if (poll_fds[CHILD_FD].fd >= 0) close(poll_fds[CHILD_FD].fd);
    if (result == 1 || result == 2) {
        if (salvage != NULL) salvage(salvage_opaque, (uint32_t *)&status);
    } else if (result == 3) {
        driver->cancel_requested = true;
    } else if (result == 0 && generation && driver->attempt == 1) {
        int64_t elapsed_ms = (g_get_monotonic_time() - wait_start_us) / 1000;
        if (elapsed_ms > 0) driver->baseline_elapsed_ms = elapsed_ms;
    }
    /* A failed nonblocking setup must not turn error cleanup into a blocking
     * read while the parent still owns a pipe's write end. */
    if (drain_patch) binradar_cache_drain_patch(cache, log_patch_results);
    if (drain_capture) binradar_cache_drain_capture(cache);
    if (result < 0) {
        errno = saved_errno;
    } else {
        *status_out = (uint32_t)status;
    }
    return result;
}

BinradarForkserverStopReason binradar_forkserver_stop_reason(
    BinradarForkserverDriver *driver,
    BinradarForkserverAttemptResult attempt_result, bool discarded,
    bool deadline_kill, int host_signal, bool baseline_attempt,
    uint32_t remaining_plans)
{
    if (driver == NULL) return BINRADAR_FORKSERVER_STOP_EXHAUSTED;
    driver->attempt_result = (uint32_t)attempt_result;
    if (driver->retained_mutations != 0) driver->consecutive_empty_misses = 0;
    if (attempt_result == BINRADAR_FORKSERVER_ATTEMPT_CAPACITY) {
        return BINRADAR_FORKSERVER_STOP_CAPACITY;
    }
    if (attempt_result == BINRADAR_FORKSERVER_ATTEMPT_COMPLETED &&
        !deadline_kill) {
        driver->consecutive_bad_attempts = 0;
    } else if (deadline_kill ||
               (discarded && attempt_result !=
                    BINRADAR_FORKSERVER_ATTEMPT_NO_OBSERVATION)) {
        driver->consecutive_bad_attempts++;
    }
    if (host_signal) {
        /* A reaped mutation child can fault during translation without
         * damaging the snapshot parent. Never retry a failed baseline or
         * treat a resource/termination signal (e.g. SIGKILL) as local. */
        bool isolated = !baseline_attempt &&
            (host_signal == SIGABRT || host_signal == SIGSEGV ||
             host_signal == SIGBUS || host_signal == SIGILL ||
             host_signal == SIGFPE || host_signal == SIGTRAP);
        log_msg("[forkserver] [%s] [attempt %u] [consecutive-bad %d] "
                "[remaining %u] [signal %d]\n",
                isolated ? "mutation-child-fault" : "resource-failure",
                driver->attempt, driver->consecutive_bad_attempts,
                remaining_plans, host_signal);
        if (!isolated) return BINRADAR_FORKSERVER_STOP_RESOURCE_FAILURE;
    }
    if (baseline_attempt && discarded) {
        log_msg("[forkserver] [baseline-unavailable] [attempt %u] "
                "[result %s] [remaining %u]\n", driver->attempt,
                binradar_forkserver_attempt_result_name(attempt_result),
                remaining_plans);
        return BINRADAR_FORKSERVER_STOP_BASELINE_UNAVAILABLE;
    }
    if (driver->bad_attempt_limit > 0 &&
        driver->consecutive_bad_attempts >= driver->bad_attempt_limit) {
        log_msg("[forkserver] [failure-limit] [consecutive-bad %d] "
                "[attempt %u] [remaining %u]\n",
                driver->consecutive_bad_attempts, driver->attempt,
                remaining_plans);
        return BINRADAR_FORKSERVER_STOP_FAILURE_LIMIT;
    }
    /* The wire name is historical. Bound work until the first retention,
     * including completed but unusable or audit-excluded mutations. */
    if (driver->retained_mutations > 0) driver->consecutive_empty_misses = 0;
    if (driver->replay_mode && driver->no_observation_limit > 0 &&
        driver->retained_mutations == 0 && !baseline_attempt) {
        driver->consecutive_empty_misses++;
        if (remaining_plans > 0 && driver->consecutive_empty_misses >=
                driver->no_observation_limit) {
            log_msg("[replay] [no-observation-limit] [consecutive %u] "
                    "[remaining %u]\n", driver->consecutive_empty_misses,
                    remaining_plans);
            return BINRADAR_FORKSERVER_STOP_NO_OBSERVATION_LIMIT;
        }
    }
    return remaining_plans > 0 ? BINRADAR_FORKSERVER_STOP_CONTINUE
                              : BINRADAR_FORKSERVER_STOP_EXHAUSTED;
}

bool binradar_forkserver_send_summary(
    BinradarForkserverDriver *driver, uint32_t representative_runs,
    uint32_t remaining_plans, BinradarForkserverStopReason stop_reason)
{
    uint32_t summary[BINRADAR_REPLAY_SUMMARY_WORDS];
    size_t words;
    if (driver == NULL) return false;
    if (driver->replay_mode) {
        /* Bind every resident reply to its command before payload parsing. */
        summary[0] = BINRADAR_REPLAY_REPLY_SUMMARY;
        summary[1] = driver->request_id;
        summary[2] = driver->attempt;
        summary[3] = representative_runs;
        summary[4] = remaining_plans;
        summary[5] = driver->attempt_result;
        summary[6] = (uint32_t)stop_reason;
        summary[7] = driver->retained_mutations;
        words = BINRADAR_REPLAY_SUMMARY_WORDS;
    } else {
        summary[0] = driver->attempt;
        summary[1] = representative_runs;
        summary[2] = remaining_plans;
        summary[3] = driver->attempt_result;
        summary[4] = (uint32_t)stop_reason;
        words = BINRADAR_FORKSERVER_SUMMARY_WORDS;
    }
    if (binradar_forkserver_write_exact(driver->status_fd, summary,
            words * sizeof(uint32_t)) != 0) {
        return false;
    }
    log_msg("[forkserver] [summary] [attempt %u] [runs %u] "
            "[remaining %u] [result %s] [stop %s]\n", driver->attempt,
            representative_runs, remaining_plans,
            binradar_forkserver_attempt_result_name(driver->attempt_result),
            binradar_forkserver_stop_reason_name((uint32_t)stop_reason));
    return true;
}

void binradar_forkserver_child_close(const BinradarForkserverDriver *driver)
{
    if (driver == NULL) return;
    close(driver->control_fd);
    close(driver->status_fd);
    if (driver->replay_mode) close(driver->cancel_fd);
}
