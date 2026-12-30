#ifndef BINRADAR_GPE_H
#define BINRADAR_GPE_H

/* Frozen GPE/1 evaluator. No guest pointers or live providers are admitted. */
#define BRGPE_LIMIT 4096u
#define BRGPE_BINDING_SIZE 256u
#define BRGPE_PLAN_SIZE 2200u

typedef struct BrGpeRef { uint8_t op, width; uint64_t value; } BrGpeRef;
typedef struct BrGpeOperand { uint8_t kind, width, index, shift; uint64_t value; } BrGpeOperand;
typedef struct BrGpeRange { BrGpeRef base, size; } BrGpeRange;
typedef struct BrGpePlan {
    uint64_t signed_observations;
    uint32_t stack_size, frame_size;
    uint8_t observation_count, operand_count, memory_count, range_count;
    uint8_t heap_mask, denied_mask, freed_mask, projection;
    BrGpeOperand operands[8];
    BrGpeRange ranges[64];
    size_t operand_offset, observation_offset, status_offset, heap_offset;
    size_t life_offset, stack_offset;
    unsigned life_count;
} BrGpePlan;
typedef struct BrGpeNode {
    BrGpeRef ref;
    uint16_t right;
    uint8_t type, fact;
} BrGpeNode;
typedef struct BrGpeProgram {
    uint32_t count;
    BrGpeNode nodes[];
} BrGpeProgram;
typedef struct BrGpeClamp { uint64_t begin, end; } BrGpeClamp;
typedef struct BrGpeRecord {
    uint32_t selected, iteration, branch;
    size_t size;
    const uint8_t *frame;
    BrGpeClamp clamps[256];
} BrGpeRecord;

bool brgpe_plan_decode(BrGpePlan *plan, const uint8_t *bytes);
bool brgpe_binding_validate(const uint8_t *binding, const BrGpePlan *plan);
BrGpeProgram *brgpe_compile(const BrGpePlan *plan, const uint8_t *bytes, size_t length);
int brgpe_evaluate(const BrGpePlan *plan, const BrGpeProgram *program, const BrGpeRecord *record);
bool brgpe_record_decode(const BrGpePlan *plan, const uint8_t *bytes, size_t length,
                         uint32_t selected, uint32_t iteration, BrGpeRecord *record);
char *brgpe_hex(const uint8_t *bytes, size_t length);
bool brgpe_unhex(const char *hex, uint8_t *bytes, size_t capacity, size_t *length);
#endif
