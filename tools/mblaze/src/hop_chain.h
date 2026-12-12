/*
 * hop_chain.h — Zero-dependency strict ISO C99 Merkle-chained BootstrapHop /
 * BootstrapChain (`BZHC01`) structural & BLAKE3 hash-linkage verifier for mblaze.
 *
 * Wire format (`BZHC01`) and domain-separated BLAKE3 hop digests match
 * `crates/blaze-security/src/hop_chain.rs` bit-for-bit.
 *
 * Scope boundary: this C99 verifier checks BZHC01 framing, canonical 200-byte
 * hop bodies, UTF-8/zero-padded version tags, and BLAKE3 Merkle/compiler-seed
 * hash linkage. Ed25519 M-of-N quorum and RFC 6962 transparency-log signature
 * authentication are performed by `crates/blaze-security/src/hop_chain.rs`.
 *
 * Uses ONLY standard ISO C99 headers (<stdbool.h>, <stddef.h>, <stdint.h>).
 */
#ifndef MBLAZE_HOP_CHAIN_H
#define MBLAZE_HOP_CHAIN_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define MB_HOP_MAGIC_LEN 6u
#define MB_HOP_WIRE_VERSION 1u
#define MB_HOP_HEADER_LEN 12u
#define MB_HOP_BODY_LEN 200u
#define MB_HOP_SIG_HEADER_LEN 4u
#define MB_HOP_SIG_ENTRY_LEN 96u
#define MB_HOP_HASH_LEN 32u
#define MB_HOP_VERSION_TAG_LEN 32u
#define MB_HOP_DIGEST_DOMAIN "blaze-bootstrap-hop-v1"
#define MB_HOP_DIGEST_DOMAIN_LEN 23u /* 22 ASCII bytes + trailing NUL */
#define MB_MAX_HOP_CHAIN_LEN UINT32_C(4096)
#define MB_MAX_HOP_SIGNATURES 64u
#define MB_MAX_HOP_CHAIN_BYTES (UINT32_C(16) * UINT32_C(1024) * UINT32_C(1024))
#define MB_BLAKE3_CHUNK_LEN 1024u

typedef enum MbHopStatus {
    MB_HOP_OK = 0,
    MB_HOP_ERR_NULL_ARG,
    MB_HOP_ERR_EMPTY_CHAIN,
    MB_HOP_ERR_CHAIN_TOO_LONG,
    MB_HOP_ERR_PAYLOAD_TOO_LARGE,
    MB_HOP_ERR_INVALID_MAGIC,
    MB_HOP_ERR_UNSUPPORTED_VERSION,
    MB_HOP_ERR_NONZERO_RESERVED,
    MB_HOP_ERR_TRUNCATED,
    MB_HOP_ERR_TRAILING_BYTES,
    MB_HOP_ERR_TOO_MANY_SIGNATURES,
    MB_HOP_ERR_CAPACITY_EXCEEDED,
    MB_HOP_ERR_INVALID_VERSION_TAG,
    MB_HOP_ERR_INVALID_GENESIS_INDEX,
    MB_HOP_ERR_NONZERO_GENESIS_PREV_HASH,
    MB_HOP_ERR_ZERO_NON_GENESIS_PREV_HASH,
    MB_HOP_ERR_GENESIS_COMPILER_MISMATCH,
    MB_HOP_ERR_NON_CONSECUTIVE_INDEX,
    MB_HOP_ERR_BROKEN_PREV_HOP_HASH,
    MB_HOP_ERR_BROKEN_COMPILER_LINK,
    MB_HOP_ERR_INVALID_EVIDENCE
} MbHopStatus;

typedef struct MbBootstrapHop {
    uint32_t hop_index;
    uint8_t prev_hop_hash[MB_HOP_HASH_LEN];
    uint8_t compiler_hash[MB_HOP_HASH_LEN];
    uint8_t source_tree_hash[MB_HOP_HASH_LEN];
    uint8_t output_seed_hash[MB_HOP_HASH_LEN];
    uint8_t stage2_eq_3_hash[MB_HOP_HASH_LEN];
    uint8_t version_tag[MB_HOP_VERSION_TAG_LEN];
} MbBootstrapHop;

/* Minimal pure-C99 single-chunk BLAKE3 (len <= 1024 bytes). */
bool mb_blake3_hash_chunk(const uint8_t *data, size_t len, uint8_t out[MB_HOP_HASH_LEN]);

/* Self-tests built-in BLAKE3 against official test vectors. */
bool mb_blake3_self_test(void);

/* Validates canonical UTF-8 + zero-padding invariant on version_tag[32]. */
bool mb_hop_version_tag_valid(const uint8_t tag[MB_HOP_VERSION_TAG_LEN]);

/* Encodes a zero-padded UTF-8 version_tag from a NUL-terminated string (max 32 bytes). */
bool mb_hop_version_tag_from_cstr(const char *s, uint8_t out[MB_HOP_VERSION_TAG_LEN]);

/* Encodes MbBootstrapHop to the exact fixed-size canonical 200-byte body. */
bool mb_hop_encode_body(const MbBootstrapHop *hop, uint8_t out[MB_HOP_BODY_LEN]);

/* Decodes a canonical 200-byte body into MbBootstrapHop (rejects non-zero reserved / bad tag). */
MbHopStatus mb_hop_decode_body(const uint8_t in[MB_HOP_BODY_LEN], MbBootstrapHop *out);

/* Computes domain-separated BLAKE3("blaze-bootstrap-hop-v1\0" || canonical_body(hop)). */
bool mb_hop_digest(const MbBootstrapHop *hop, uint8_t out[MB_HOP_HASH_LEN]);

/* Encodes unsigned hops (sig_count = 0 per hop) into canonical BZHC01 wire bytes. */
MbHopStatus mb_encode_hop_chain(
    const MbBootstrapHop *hops,
    size_t hop_count,
    uint8_t *out_buf,
    size_t out_cap,
    size_t *out_len
);

/* Parses a canonical BZHC01 wire buffer (signed or unsigned) into caller-provided storage. */
MbHopStatus mb_parse_hop_chain(
    const uint8_t *wire,
    size_t wire_len,
    MbBootstrapHop *out_hops,
    uint8_t *out_sig_counts,
    size_t max_hops,
    size_t *out_hop_count
);

/* Verifies all structural & BLAKE3 hash-linkage invariants on an array of hops. */
MbHopStatus mb_verify_hop_chain(
    const MbBootstrapHop *hops,
    size_t hop_count,
    const uint8_t expected_genesis_mblaze[MB_HOP_HASH_LEN],
    uint8_t out_tip_digest[MB_HOP_HASH_LEN],
    uint32_t *out_failed_hop_index
);

/* Parses AND verifies a canonical BZHC01 wire buffer in one zero-allocation pass. */
MbHopStatus mb_verify_hop_chain_wire(
    const uint8_t *wire,
    size_t wire_len,
    const uint8_t expected_genesis_mblaze[MB_HOP_HASH_LEN],
    uint8_t out_tip_digest[MB_HOP_HASH_LEN],
    uint32_t *out_failed_hop_index
);

/* The BZHC01 version_tag discriminates the meaning of output_seed_hash in
 * mblaze receipts without changing the canonical Rust/C wire format. */
#define MB_RECEIPT_LIVE "live_harness"
#define MB_RECEIPT_SUBSET "live_harness_subset29"
#define MB_RECEIPT_STAGE1 "stage1_only"
#define MB_RECEIPT_OVERRIDE "stage1_override"
#define MB_RECEIPT_FIXPOINT "stage2_eq_3_fixpoint"

/* Strict mblaze receipt policy on top of the general BZHC01 verifier. */
MbHopStatus mb_verify_bootstrap_receipt(
    const uint8_t *wire, size_t wire_len,
    const uint8_t expected_genesis_mblaze[MB_HOP_HASH_LEN],
    uint8_t out_tip_digest[MB_HOP_HASH_LEN], uint32_t *out_failed_hop_index
);

/* Human-readable error string for MbHopStatus. */
const char *mb_hop_status_str(MbHopStatus status);

#endif /* MBLAZE_HOP_CHAIN_H */
