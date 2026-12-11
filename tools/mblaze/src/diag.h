#ifndef MBLAZE_DIAG_H
#define MBLAZE_DIAG_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#define MB_DIAG_MAX_RECORDS 1024u
#define MB_DIAG_DEFAULT_CAP 64u
#define MB_DIAG_FILE_CAP 256u
#define MB_DIAG_MSG_CAP 256u
#define MB_DIAG_KEY_CAP 256u

typedef enum MbDiagStage {
    MB_DIAG_LEX = 0,
    MB_DIAG_MACRO,
    MB_DIAG_PARSE,
    MB_DIAG_RESOLVE,
    MB_DIAG_EMIT,
    MB_DIAG_CLANG
} MbDiagStage;

typedef struct MbDiagRecord {
    MbDiagStage stage;
    char file[MB_DIAG_FILE_CAP];
    uint32_t line;
    uint32_t col;
    uint64_t identity_hash;
    char raw_msg[MB_DIAG_MSG_CAP];
    char normalized_key[MB_DIAG_KEY_CAP];
} MbDiagRecord;

typedef struct MbDiagSink {
    MbDiagRecord *records;
    size_t count;
    size_t cap;
    size_t storage_cap;
    size_t total_seen;
    bool all_errors;
    bool suppress_stream;
    bool emit_partial;
} MbDiagSink;

const char *mb_diag_stage_name(MbDiagStage stage);
bool mb_diag_init(MbDiagSink *sink, size_t cap, bool all_errors,
                  bool suppress_stream);
void mb_diag_free(MbDiagSink *sink);
void mb_diag_set_active(MbDiagSink *sink);
MbDiagSink *mb_diag_active(void);
bool mb_diag_is_full(const MbDiagSink *sink);
bool mb_diag_keep_going(const MbDiagSink *sink);
void mb_diag_bump_budget(MbDiagSink *sink, size_t extra);
void mb_diag_normalize(const char *raw_msg, char *out_key, size_t out_cap);
bool mb_diag_record(MbDiagSink *sink, MbDiagStage stage, const char *file,
                    uint32_t line, uint32_t col, const char *raw_msg);
void mb_diag_print_grouped(const MbDiagSink *sink, FILE *out);
void mb_diag_print_jsonl(const MbDiagSink *sink, const char *crate_name,
                         FILE *out);

#endif
