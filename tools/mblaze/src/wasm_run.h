#ifndef MBLAZE_WASM_RUN_H
#define MBLAZE_WASM_RUN_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/*
 * mblaze Strict ISO C99 Deterministic WebAssembly Interpreter
 *
 * Zero-dependency, auditable, 100% deterministic WASM32 + WASM64 (memory64)
 * binary decoder and stack-machine interpreter designed to run Blaze's
 * portable stepping-stone seed (`blaze-seed.wasm`) on any machine with a C99
 * compiler.
 *
 * Design invariants:
 *   - Strictly ISO C99 headers only (<stdbool.h>, <stddef.h>, <stdint.h>,
 *     <stdio.h>, <stdlib.h>, <string.h>) — zero POSIX/OS headers, zero -lm.
 *   - Sans-IO host interface (`MbWasmHost`) with zero ambient clock,
 *     randomness, or environment leaks.
 *   - Explicit heap-allocated call/control/value stacks (zero C recursion)
 *     plus explicit call-depth, memory, table, and instruction fuel limits.
 *   - Unsigned C99 integer arithmetic everywhere (zero signed-overflow or
 *     shift UB); explicit little-endian memory access (zero unaligned UB or
 *     host-endian dependence); canonical IEEE-754 NaN normalization.
 */

/* =========================================================================
 * Status / Error / Trap Codes
 * ========================================================================= */

typedef enum MbWasmErr {
    MB_WASM_OK = 0,

    /* Clean process exit via proc_exit(code) */
    MB_WASM_EXIT,

    /* Decode / validation / link errors */
    MB_WASM_ERR_NULL_ARG,
    MB_WASM_ERR_BAD_MAGIC,
    MB_WASM_ERR_BAD_VERSION,
    MB_WASM_ERR_TRUNCATED,
    MB_WASM_ERR_LEB_OVERFLOW,
    MB_WASM_ERR_BAD_SECTION_ID,
    MB_WASM_ERR_SECTION_ORDER,
    MB_WASM_ERR_SECTION_SIZE,
    MB_WASM_ERR_BAD_VALTYPE,
    MB_WASM_ERR_BAD_LIMITS,
    MB_WASM_ERR_BAD_IMPORT,
    MB_WASM_ERR_BAD_EXPORT,
    MB_WASM_ERR_BAD_GLOBAL,
    MB_WASM_ERR_BAD_TABLE,
    MB_WASM_ERR_BAD_ELEM,
    MB_WASM_ERR_BAD_DATA,
    MB_WASM_ERR_BAD_CODE,
    MB_WASM_ERR_BAD_CONST_EXPR,
    MB_WASM_ERR_COUNT_MISMATCH,
    MB_WASM_ERR_INDEX_OOB,
    MB_WASM_ERR_LIMIT_EXCEEDED,
    MB_WASM_ERR_OOM,
    MB_WASM_ERR_UNSUPPORTED_OP,
    MB_WASM_ERR_MALFORMED_CTRL,
    MB_WASM_ERR_UNRESOLVED_IMPORT,
    MB_WASM_ERR_EXPORT_NOT_FOUND,
    MB_WASM_ERR_TYPE_MISMATCH,

    /* Runtime traps */
    MB_WASM_TRAP_UNREACHABLE,
    MB_WASM_TRAP_DIV_BY_ZERO,
    MB_WASM_TRAP_INT_OVERFLOW,
    MB_WASM_TRAP_MEM_OOB,
    MB_WASM_TRAP_TABLE_OOB,
    MB_WASM_TRAP_UNINIT_ELEM,
    MB_WASM_TRAP_INDIRECT_TYPE,
    MB_WASM_TRAP_CALL_STACK,
    MB_WASM_TRAP_VAL_STACK,
    MB_WASM_TRAP_OUT_OF_FUEL,
    MB_WASM_TRAP_HOST_ERROR
} MbWasmErr;

const char *mb_wasm_err_str(MbWasmErr err);

/* =========================================================================
 * Value Types & Tagged Values
 * ========================================================================= */

typedef enum MbWasmValType {
    MB_WASM_I32       = 0x7F,
    MB_WASM_I64       = 0x7E,
    MB_WASM_F32       = 0x7D,
    MB_WASM_F64       = 0x7C,
    MB_WASM_FUNCREF   = 0x70,
    MB_WASM_EXTERNREF = 0x6F
} MbWasmValType;

typedef enum MbWasmExportKind {
    MB_WASM_EXPORT_FUNC   = 0x00,
    MB_WASM_EXPORT_TABLE  = 0x01,
    MB_WASM_EXPORT_MEMORY = 0x02,
    MB_WASM_EXPORT_GLOBAL = 0x03
} MbWasmExportKind;

typedef struct MbWasmVal {
    MbWasmValType type;
    uint64_t raw; /* exact bit pattern (low 32 bits for i32/f32/ref) */
} MbWasmVal;

MbWasmVal mb_wasm_val_i32(int32_t v);
MbWasmVal mb_wasm_val_u32(uint32_t v);
MbWasmVal mb_wasm_val_i64(int64_t v);
MbWasmVal mb_wasm_val_u64(uint64_t v);
MbWasmVal mb_wasm_val_f32(float v);
MbWasmVal mb_wasm_val_f64(double v);

int32_t  mb_wasm_as_i32(MbWasmVal v);
uint32_t mb_wasm_as_u32(MbWasmVal v);
int64_t  mb_wasm_as_i64(MbWasmVal v);
uint64_t mb_wasm_as_u64(MbWasmVal v);
float    mb_wasm_as_f32(MbWasmVal v);
double   mb_wasm_as_f64(MbWasmVal v);

/* =========================================================================
 * Runtime Limits Configuration
 * ========================================================================= */

typedef struct MbWasmConfig {
    uint32_t max_call_depth;      /* default: 1024 */
    uint32_t max_value_stack;     /* default: 65536 slots */
    uint32_t max_locals_stack;    /* default: 131072 slots */
    uint32_t max_control_depth;   /* default: 2048 */
    uint64_t max_memory_bytes;    /* default: 64 MiB */
    uint32_t max_table_elems;     /* default: 65536 */
    uint64_t fuel_limit;          /* 0 = unlimited; >0 = max instructions */
} MbWasmConfig;

MbWasmConfig mb_wasm_default_config(void);

/* =========================================================================
 * Sans-IO Deterministic Host Interface (WASI-Seed Subset + Custom Imports)
 * ========================================================================= */

typedef struct MbWasmModule MbWasmModule;
typedef struct MbWasmInstance MbWasmInstance;

typedef uint32_t MbWasmErrno;

#define MB_WASM_ESUCCESS 0u
#define MB_WASM_EBADF    8u
#define MB_WASM_EINVAL   28u
#define MB_WASM_EIO      29u
#define MB_WASM_ENOENT   44u
#define MB_WASM_ENOSYS   52u

/*
 * Pluggable sans-IO host callbacks for deterministic seed execution.
 *
 * Supported deterministic `wasi_snapshot_preview1` imports (both WASM32 and
 * WASM64 pointer widths):
 *   - `args_sizes_get`, `args_get`   -> calls `host->args_get`
 *   - `fd_read`                      -> calls `host->fd_read`
 *   - `fd_write`                     -> calls `host->fd_write`
 *   - `path_open`                    -> calls `host->path_open`
 *   - `fd_close`                     -> calls `host->fd_close`
 *   - `proc_exit`                    -> calls `host->proc_exit` and exits cleanly
 *
 * Non-deterministic ambient WASI imports (`clock_time_get`, `clock_res_get`,
 * `random_get`, `environ_get`, `environ_sizes_get`) are unconditionally
 * rejected to preserve 100% cross-machine determinism.
 *
 * Optional `call_import` handles any non-WASI custom host imports.
 */
typedef struct MbWasmHost {
    void *ctx;

    MbWasmErrno (*args_get)(void *ctx, uint32_t *out_argc,
                            const char *const **out_argv);

    MbWasmErrno (*fd_read)(void *ctx, uint32_t fd, uint8_t *buf, size_t len,
                           size_t *out_nread);

    MbWasmErrno (*fd_write)(void *ctx, uint32_t fd, const uint8_t *buf,
                            size_t len, size_t *out_nwritten);

    MbWasmErrno (*path_open)(void *ctx, uint32_t dirfd, uint32_t dirflags,
                             const char *path, size_t path_len,
                             uint32_t oflags, uint64_t rights_base,
                             uint64_t rights_inheriting, uint32_t fdflags,
                             uint32_t *out_fd);

    MbWasmErrno (*fd_close)(void *ctx, uint32_t fd);

    void (*proc_exit)(void *ctx, uint32_t exit_code);

    MbWasmErr (*call_import)(void *ctx, MbWasmInstance *inst,
                             const char *mod_name, const char *field_name,
                             const MbWasmVal *args, uint32_t nargs,
                             MbWasmVal *results, uint32_t nresults);
} MbWasmHost;

/* =========================================================================
 * Module Load, Instantiation, Execution & Inspection API
 * ========================================================================= */

MbWasmErr mb_wasm_load(const uint8_t *bytes, size_t len,
                       const MbWasmConfig *cfg, MbWasmModule **out_mod);

void mb_wasm_module_free(MbWasmModule *mod);

MbWasmErr mb_wasm_instantiate(const MbWasmModule *mod, const MbWasmHost *host,
                              const MbWasmConfig *cfg,
                              MbWasmInstance **out_inst);

void mb_wasm_instance_free(MbWasmInstance *inst);

MbWasmErr mb_wasm_call(MbWasmInstance *inst, const char *export_name,
                       const MbWasmVal *args, uint32_t nargs,
                       MbWasmVal *results, uint32_t nresults);

MbWasmErr mb_wasm_find_export(const MbWasmModule *mod, const char *name,
                              MbWasmExportKind *out_kind, uint32_t *out_idx);

uint8_t *mb_wasm_memory_data(MbWasmInstance *inst, uint32_t mem_idx,
                             size_t *out_len);

bool mb_wasm_memory_is64(const MbWasmInstance *inst, uint32_t mem_idx);

MbWasmErr mb_wasm_memory_read(const MbWasmInstance *inst, uint32_t mem_idx,
                              uint64_t addr, void *dst, size_t len);

MbWasmErr mb_wasm_memory_write(MbWasmInstance *inst, uint32_t mem_idx,
                               uint64_t addr, const void *src, size_t len);

MbWasmErr mb_wasm_global_get(const MbWasmInstance *inst,
                             const char *export_name, MbWasmVal *out_val);

uint32_t mb_wasm_exit_code(const MbWasmInstance *inst);
uint64_t mb_wasm_fuel_used(const MbWasmInstance *inst);
void     mb_wasm_reset_fuel(MbWasmInstance *inst, uint64_t new_limit);

#endif /* MBLAZE_WASM_RUN_H */
