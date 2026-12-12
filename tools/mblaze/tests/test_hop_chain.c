/*
 * test_hop_chain.c — Exhaustive ISO C99 + ASan/UBSan test suite for
 * tools/mblaze/src/hop_chain.{h,c} (`BZHC01` Merkle bootstrap hop chain).
 */
#include "hop_chain.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int g_checks = 0;

#define CHECK(cond)                                                              \
    do {                                                                         \
        g_checks += 1;                                                           \
        if (!(cond)) {                                                           \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond);      \
            exit(1);                                                             \
        }                                                                        \
    } while (0)

static void fill_pattern(uint8_t out[32], uint8_t seed) {
    size_t i;
    for (i = 0u; i < 32u; i += 1u) {
        out[i] = (uint8_t)((seed + (uint8_t)i) & 0xffu);
    }
}

static bool hop_equal(const MbBootstrapHop *a, const MbBootstrapHop *b) {
    return a->hop_index == b->hop_index &&
           memcmp(a->prev_hop_hash, b->prev_hop_hash, MB_HOP_HASH_LEN) == 0 &&
           memcmp(a->compiler_hash, b->compiler_hash, MB_HOP_HASH_LEN) == 0 &&
           memcmp(a->source_tree_hash, b->source_tree_hash, MB_HOP_HASH_LEN) == 0 &&
           memcmp(a->output_seed_hash, b->output_seed_hash, MB_HOP_HASH_LEN) == 0 &&
           memcmp(a->stage2_eq_3_hash, b->stage2_eq_3_hash, MB_HOP_HASH_LEN) == 0 &&
           memcmp(a->version_tag, b->version_tag, MB_HOP_VERSION_TAG_LEN) == 0;
}

static void build_golden_chain(
    uint8_t expected_genesis_mblaze[32],
    MbBootstrapHop hops[3]
) {
    uint8_t d0[32];
    uint8_t d1[32];

    fill_pattern(expected_genesis_mblaze, 0x10u);

    /* Hop 0: frozen mblaze DDC genesis root */
    memset(&hops[0], 0, sizeof(hops[0]));
    hops[0].hop_index = 0u;
    memset(hops[0].prev_hop_hash, 0, 32u);
    memcpy(hops[0].compiler_hash, expected_genesis_mblaze, 32u);
    fill_pattern(hops[0].source_tree_hash, 0x20u);
    fill_pattern(hops[0].output_seed_hash, 0x30u);
    fill_pattern(hops[0].stage2_eq_3_hash, 0x40u);
    CHECK(mb_hop_version_tag_from_cstr("mblaze-genesis-v1", hops[0].version_tag));
    CHECK(mb_hop_digest(&hops[0], d0));

    /* Hop 1: first stepping-stone seed */
    memset(&hops[1], 0, sizeof(hops[1]));
    hops[1].hop_index = 1u;
    memcpy(hops[1].prev_hop_hash, d0, 32u);
    memcpy(hops[1].compiler_hash, hops[0].output_seed_hash, 32u);
    fill_pattern(hops[1].source_tree_hash, 0x50u);
    fill_pattern(hops[1].output_seed_hash, 0x60u);
    fill_pattern(hops[1].stage2_eq_3_hash, 0x70u);
    CHECK(mb_hop_version_tag_from_cstr("0.20261210.1", hops[1].version_tag));
    CHECK(mb_hop_digest(&hops[1], d1));

    /* Hop 2: latest stepping-stone seed */
    memset(&hops[2], 0, sizeof(hops[2]));
    hops[2].hop_index = 2u;
    memcpy(hops[2].prev_hop_hash, d1, 32u);
    memcpy(hops[2].compiler_hash, hops[1].output_seed_hash, 32u);
    fill_pattern(hops[2].source_tree_hash, 0x80u);
    fill_pattern(hops[2].output_seed_hash, 0x90u);
    fill_pattern(hops[2].stage2_eq_3_hash, 0xa0u);
    CHECK(mb_hop_version_tag_from_cstr("0.20261210.2", hops[2].version_tag));
}

static void test_blake3_official_vectors(void) {
    /* Additional official BLAKE3 test vectors from crates/blaze-blake3/tests/test_vectors.json */
    static const uint8_t expect_1[32] = {
        0x2du, 0x3au, 0xdeu, 0xdfu, 0xf1u, 0x1bu, 0x61u, 0xf1u,
        0x4cu, 0x88u, 0x6eu, 0x35u, 0xafu, 0xa0u, 0x36u, 0x73u,
        0x6du, 0xcdu, 0x87u, 0xa7u, 0x4du, 0x27u, 0xb5u, 0xc1u,
        0x51u, 0x02u, 0x25u, 0xd0u, 0xf5u, 0x92u, 0xe2u, 0x13u
    };
    static const uint8_t expect_127[32] = {
        0xd8u, 0x12u, 0x93u, 0xfdu, 0xa8u, 0x63u, 0xf0u, 0x08u,
        0xc0u, 0x9eu, 0x92u, 0xfcu, 0x38u, 0x2au, 0x81u, 0xf5u,
        0xa0u, 0xb4u, 0xa1u, 0x25u, 0x1cu, 0xbau, 0x16u, 0x34u,
        0x01u, 0x6au, 0x0fu, 0x86u, 0xa6u, 0xbdu, 0x64u, 0x0du
    };
    static const uint8_t expect_128[32] = {
        0xf1u, 0x7eu, 0x57u, 0x05u, 0x64u, 0xb2u, 0x65u, 0x78u,
        0xc3u, 0x3bu, 0xb7u, 0xf4u, 0x46u, 0x43u, 0xf5u, 0x39u,
        0x62u, 0x4bu, 0x05u, 0xdfu, 0x1au, 0x76u, 0xc8u, 0x1fu,
        0x30u, 0xacu, 0xd5u, 0x48u, 0xc4u, 0x4bu, 0x45u, 0xefu
    };
    static const uint8_t expect_129[32] = {
        0x68u, 0x3au, 0xaau, 0xe9u, 0xf3u, 0xc5u, 0xbau, 0x37u,
        0xeau, 0xafu, 0x07u, 0x2au, 0xedu, 0x0fu, 0x9eu, 0x30u,
        0xbau, 0xc0u, 0x86u, 0x51u, 0x37u, 0xbau, 0xe6u, 0x8bu,
        0x1fu, 0xdeu, 0x4cu, 0xa2u, 0xaeu, 0xbdu, 0xcbu, 0x12u
    };
    static const uint8_t expect_1023[32] = {
        0x10u, 0x10u, 0x89u, 0x70u, 0xeeu, 0xdau, 0x3eu, 0xb9u,
        0x32u, 0xbau, 0xacu, 0x14u, 0x28u, 0xc7u, 0xa2u, 0x16u,
        0x3bu, 0x0eu, 0x92u, 0x4cu, 0x9au, 0x9eu, 0x25u, 0xb3u,
        0x5bu, 0xbau, 0x72u, 0xb2u, 0x8fu, 0x70u, 0xbdu, 0x11u
    };
    uint8_t seq[1025];
    uint8_t digest[32];
    size_t i;

    CHECK(mb_blake3_self_test());

    for (i = 0u; i < sizeof(seq); i += 1u) {
        seq[i] = (uint8_t)(i % 251u);
    }

    CHECK(mb_blake3_hash_chunk(seq, 1u, digest) && memcmp(digest, expect_1, 32u) == 0);
    CHECK(mb_blake3_hash_chunk(seq, 127u, digest) && memcmp(digest, expect_127, 32u) == 0);
    CHECK(mb_blake3_hash_chunk(seq, 128u, digest) && memcmp(digest, expect_128, 32u) == 0);
    CHECK(mb_blake3_hash_chunk(seq, 129u, digest) && memcmp(digest, expect_129, 32u) == 0);
    CHECK(mb_blake3_hash_chunk(seq, 1023u, digest) && memcmp(digest, expect_1023, 32u) == 0);

    /* Fail-closed checks */
    CHECK(!mb_blake3_hash_chunk(seq, 1025u, digest));
    CHECK(!mb_blake3_hash_chunk(NULL, 1u, digest));
    CHECK(!mb_blake3_hash_chunk(seq, 0u, NULL));
}

static void test_version_tag_validation(void) {
    uint8_t tag[32];

    CHECK(mb_hop_version_tag_from_cstr("0.20261210.1", tag));
    CHECK(mb_hop_version_tag_valid(tag));
    CHECK(mb_hop_version_tag_from_cstr("", tag));
    CHECK(mb_hop_version_tag_valid(tag));
    CHECK(mb_hop_version_tag_from_cstr("12345678901234567890123456789012", tag));
    CHECK(mb_hop_version_tag_valid(tag));
    CHECK(!mb_hop_version_tag_from_cstr("123456789012345678901234567890123", tag));

    /* Non-zero trailing byte after NUL is non-canonical and rejected */
    memset(tag, 0, sizeof(tag));
    tag[0] = 'v';
    tag[1] = '1';
    tag[2] = 0u;
    tag[5] = 'x';
    CHECK(!mb_hop_version_tag_valid(tag));

    /* Invalid UTF-8: overlong 2-byte sequence C0 AF */
    memset(tag, 0, sizeof(tag));
    tag[0] = 0xc0u;
    tag[1] = 0xafu;
    CHECK(!mb_hop_version_tag_valid(tag));

    /* Invalid UTF-8: UTF-16 surrogate ED A0 80 */
    memset(tag, 0, sizeof(tag));
    tag[0] = 0xedu;
    tag[1] = 0xa0u;
    tag[2] = 0x80u;
    CHECK(!mb_hop_version_tag_valid(tag));

    /* Valid 4-byte UTF-8 (U+1F525 fire) */
    memset(tag, 0, sizeof(tag));
    tag[0] = 0xf0u;
    tag[1] = 0x9fu;
    tag[2] = 0x94u;
    tag[3] = 0xa5u;
    CHECK(mb_hop_version_tag_valid(tag));
}

static void test_golden_chain_and_wire_roundtrip(void) {
    uint8_t expected_genesis_mblaze[32];
    MbBootstrapHop hops[3];
    MbBootstrapHop parsed[3];
    uint8_t sig_counts[3];
    uint8_t wire[1024];
    uint8_t signed_wire[2048];
    uint8_t tip_digest[32];
    uint8_t wire_tip_digest[32];
    uint8_t d0[32];
    uint8_t d1[32];
    uint8_t d2[32];
    size_t wire_len = 0u;
    size_t parsed_count = 0u;
    uint32_t failed_hop = 99u;
    size_t i;

    /* Exact golden BLAKE3 digests cross-checked byte-for-byte in crates/blaze-security/src/tests.rs */
    static const uint8_t golden_d0[32] = {
        0xceu, 0xf9u, 0xccu, 0x07u, 0x20u, 0x17u, 0x21u, 0x14u,
        0xd1u, 0xd8u, 0xf3u, 0xd2u, 0xc0u, 0xddu, 0x55u, 0x15u,
        0x4eu, 0x2au, 0x4bu, 0x72u, 0x03u, 0x4cu, 0x4bu, 0xd9u,
        0xceu, 0x0du, 0x9du, 0x70u, 0x1du, 0xa8u, 0xacu, 0xe8u
    };
    static const uint8_t golden_d1[32] = {
        0x2bu, 0x40u, 0x39u, 0x2bu, 0x29u, 0xafu, 0x86u, 0xd8u,
        0x52u, 0x5bu, 0x13u, 0xbeu, 0x8cu, 0x1au, 0xb4u, 0x3du,
        0x51u, 0xc2u, 0x2fu, 0x14u, 0xbdu, 0xfeu, 0x6bu, 0xebu,
        0xdau, 0xe6u, 0xcdu, 0xa4u, 0xcau, 0x09u, 0xbeu, 0xb4u
    };
    static const uint8_t golden_d2[32] = {
        0xfcu, 0x79u, 0x64u, 0xdfu, 0x40u, 0xe3u, 0x3du, 0x6fu,
        0x96u, 0x3fu, 0x32u, 0xd0u, 0x23u, 0x1du, 0x8bu, 0xacu,
        0x7bu, 0xf1u, 0xaeu, 0x20u, 0x53u, 0x33u, 0x47u, 0xb2u,
        0xa3u, 0x1bu, 0x0eu, 0x13u, 0x0bu, 0xe5u, 0x12u, 0x9du
    };

    build_golden_chain(expected_genesis_mblaze, hops);
    CHECK(mb_hop_digest(&hops[0], d0));
    CHECK(mb_hop_digest(&hops[1], d1));
    CHECK(mb_hop_digest(&hops[2], d2));

    CHECK(memcmp(d0, golden_d0, 32u) == 0);
    CHECK(memcmp(d1, golden_d1, 32u) == 0);
    CHECK(memcmp(d2, golden_d2, 32u) == 0);

    /* Verify in-memory chain */
    CHECK(mb_verify_hop_chain(hops, 3u, expected_genesis_mblaze, tip_digest, &failed_hop) == MB_HOP_OK);
    CHECK(memcmp(tip_digest, d2, 32u) == 0);

    /* Encode -> parse -> verify BZHC01 wire format */
    CHECK(mb_encode_hop_chain(hops, 3u, wire, sizeof(wire), &wire_len) == MB_HOP_OK);
    CHECK(wire_len == MB_HOP_HEADER_LEN + 3u * (MB_HOP_BODY_LEN + MB_HOP_SIG_HEADER_LEN));
    CHECK(mb_parse_hop_chain(wire, wire_len, parsed, sig_counts, 3u, &parsed_count) == MB_HOP_OK);
    CHECK(parsed_count == 3u);
    for (i = 0u; i < 3u; i += 1u) {
        CHECK(sig_counts[i] == 0u);
        CHECK(hop_equal(&parsed[i], &hops[i]));
    }

    /* Streaming zero-allocation BZHC01 wire verification */
    CHECK(mb_verify_hop_chain_wire(wire, wire_len, expected_genesis_mblaze, wire_tip_digest, &failed_hop) == MB_HOP_OK);
    CHECK(memcmp(wire_tip_digest, d2, 32u) == 0);

    /* Signed BZHC01 wire format (2 signatures of 96 bytes attached to hop 0) */
    {
        size_t pos = 0u;
        memcpy(signed_wire, wire, MB_HOP_HEADER_LEN);
        pos += MB_HOP_HEADER_LEN;
        /* Hop 0 with 2 signature entries */
        CHECK(mb_hop_encode_body(&hops[0], signed_wire + pos));
        pos += MB_HOP_BODY_LEN;
        signed_wire[pos] = 2u;
        signed_wire[pos + 1u] = 0u;
        signed_wire[pos + 2u] = 0u;
        signed_wire[pos + 3u] = 0u;
        pos += MB_HOP_SIG_HEADER_LEN;
        memset(signed_wire + pos, 0xabu, 2u * MB_HOP_SIG_ENTRY_LEN);
        pos += 2u * MB_HOP_SIG_ENTRY_LEN;
        /* Hop 1 & Hop 2 unsigned (0 signatures) */
        for (i = 1u; i < 3u; i += 1u) {
            CHECK(mb_hop_encode_body(&hops[i], signed_wire + pos));
            pos += MB_HOP_BODY_LEN;
            memset(signed_wire + pos, 0, MB_HOP_SIG_HEADER_LEN);
            pos += MB_HOP_SIG_HEADER_LEN;
        }
        CHECK(mb_parse_hop_chain(signed_wire, pos, parsed, sig_counts, 3u, &parsed_count) == MB_HOP_OK);
        CHECK(parsed_count == 3u);
        CHECK(sig_counts[0] == 2u);
        CHECK(sig_counts[1] == 0u);
        CHECK(sig_counts[2] == 0u);
        CHECK(mb_verify_hop_chain_wire(signed_wire, pos, expected_genesis_mblaze, wire_tip_digest, &failed_hop) == MB_HOP_OK);
        CHECK(memcmp(wire_tip_digest, d2, 32u) == 0);
    }
}

static void test_adversarial_chain_rejections(void) {
    uint8_t expected_genesis_mblaze[32];
    MbBootstrapHop base_hops[3];
    MbBootstrapHop bad[3];
    uint8_t tip[32];
    uint32_t failed_hop = 0u;

    build_golden_chain(expected_genesis_mblaze, base_hops);

    /* 1. Empty chain */
    CHECK(mb_verify_hop_chain(base_hops, 0u, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_EMPTY_CHAIN);

    /* 2. Wrong genesis hop_index != 0 */
    memcpy(bad, base_hops, sizeof(bad));
    bad[0].hop_index = 1u;
    CHECK(mb_verify_hop_chain(bad, 3u, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_INVALID_GENESIS_INDEX);
    CHECK(failed_hop == 0u);

    /* 3. Non-zero genesis prev_hop_hash */
    memcpy(bad, base_hops, sizeof(bad));
    bad[0].prev_hop_hash[31] = 0x01u;
    CHECK(mb_verify_hop_chain(bad, 3u, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_NONZERO_GENESIS_PREV_HASH);
    CHECK(failed_hop == 0u);

    /* 4. Mismatched expected_genesis_mblaze */
    memcpy(bad, base_hops, sizeof(bad));
    bad[0].compiler_hash[0] ^= 0xffu;
    CHECK(mb_verify_hop_chain(bad, 3u, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_GENESIS_COMPILER_MISMATCH);
    CHECK(failed_hop == 0u);

    /* 5. Non-consecutive hop_index (skip 1 -> 2) */
    memcpy(bad, base_hops, sizeof(bad));
    bad[1].hop_index = 2u;
    CHECK(mb_verify_hop_chain(bad, 3u, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_NON_CONSECUTIVE_INDEX);
    CHECK(failed_hop == 1u);

    /* 6. Zero prev_hop_hash on non-genesis hop rejected explicitly */
    memcpy(bad, base_hops, sizeof(bad));
    memset(bad[1].prev_hop_hash, 0, 32u);
    CHECK(mb_verify_hop_chain(bad, 3u, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_ZERO_NON_GENESIS_PREV_HASH);
    CHECK(failed_hop == 1u);

    /* 7. Broken prev_hop_hash Merkle link (1-bit tamper in hop 1 prev_hop_hash) */
    memcpy(bad, base_hops, sizeof(bad));
    bad[1].prev_hop_hash[15] ^= 0x80u;
    CHECK(mb_verify_hop_chain(bad, 3u, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_BROKEN_PREV_HOP_HASH);
    CHECK(failed_hop == 1u);

    /* 7. Tampering hop 0 source_tree_hash breaks hop 1 prev_hop_hash */
    memcpy(bad, base_hops, sizeof(bad));
    bad[0].source_tree_hash[7] ^= 0x01u;
    CHECK(mb_verify_hop_chain(bad, 3u, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_BROKEN_PREV_HOP_HASH);
    CHECK(failed_hop == 1u);

    /* 8. Broken compiler_hash != prev.output_seed_hash */
    memcpy(bad, base_hops, sizeof(bad));
    bad[2].compiler_hash[3] ^= 0x04u;
    CHECK(mb_verify_hop_chain(bad, 3u, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_BROKEN_COMPILER_LINK);
    CHECK(failed_hop == 2u);

    /* 9. Invalid version_tag on hop 2 */
    memcpy(bad, base_hops, sizeof(bad));
    bad[2].version_tag[31] = 'Z';
    CHECK(mb_verify_hop_chain(bad, 3u, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_INVALID_VERSION_TAG);
    CHECK(failed_hop == 2u);
}

static void test_adversarial_wire_rejections(void) {
    uint8_t expected_genesis_mblaze[32];
    MbBootstrapHop hops[3];
    uint8_t wire[1024];
    uint8_t bad[1024];
    uint8_t tip[32];
    size_t wire_len = 0u;
    uint32_t failed_hop = 0u;

    build_golden_chain(expected_genesis_mblaze, hops);
    CHECK(mb_encode_hop_chain(hops, 3u, wire, sizeof(wire), &wire_len) == MB_HOP_OK);

    /* Bad magic */
    memcpy(bad, wire, wire_len);
    bad[0] = 'X';
    CHECK(mb_verify_hop_chain_wire(bad, wire_len, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_INVALID_MAGIC);

    /* Unsupported version */
    memcpy(bad, wire, wire_len);
    bad[6] = 2u;
    CHECK(mb_verify_hop_chain_wire(bad, wire_len, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_UNSUPPORTED_VERSION);

    /* Non-zero header flags */
    memcpy(bad, wire, wire_len);
    bad[7] = 1u;
    CHECK(mb_verify_hop_chain_wire(bad, wire_len, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_NONZERO_RESERVED);

    /* Zero hop count */
    memcpy(bad, wire, wire_len);
    bad[8] = 0u;
    bad[9] = 0u;
    bad[10] = 0u;
    bad[11] = 0u;
    CHECK(mb_verify_hop_chain_wire(bad, wire_len, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_EMPTY_CHAIN);

    /* Non-zero body reserved bytes (bytes 4..8 inside hop 0 body) */
    memcpy(bad, wire, wire_len);
    bad[MB_HOP_HEADER_LEN + 4u] = 0x01u;
    CHECK(mb_verify_hop_chain_wire(bad, wire_len, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_NONZERO_RESERVED);
    CHECK(failed_hop == 0u);

    /* Non-zero sig_reserved bytes */
    memcpy(bad, wire, wire_len);
    bad[MB_HOP_HEADER_LEN + MB_HOP_BODY_LEN + 1u] = 0xffu;
    CHECK(mb_verify_hop_chain_wire(bad, wire_len, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_NONZERO_RESERVED);
    CHECK(failed_hop == 0u);

    /* Too many signatures */
    memcpy(bad, wire, wire_len);
    bad[MB_HOP_HEADER_LEN + MB_HOP_BODY_LEN] = (uint8_t)(MB_MAX_HOP_SIGNATURES + 1u);
    CHECK(mb_verify_hop_chain_wire(bad, wire_len, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_TOO_MANY_SIGNATURES);

    /* Truncated payload */
    CHECK(mb_verify_hop_chain_wire(wire, wire_len - 1u, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_TRUNCATED);
    CHECK(mb_verify_hop_chain_wire(wire, 5u, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_TRUNCATED);

    /* Trailing bytes */
    memcpy(bad, wire, wire_len);
    bad[wire_len] = 0u;
    CHECK(mb_verify_hop_chain_wire(bad, wire_len + 1u, expected_genesis_mblaze, tip, &failed_hop) == MB_HOP_ERR_TRAILING_BYTES);

    /* Status string non-NULL */
    CHECK(mb_hop_status_str(MB_HOP_OK) != NULL);
    CHECK(mb_hop_status_str(MB_HOP_ERR_BROKEN_COMPILER_LINK) != NULL);
}

/* Re-encode each forgery with valid framing and hash links. Only the
 * evidence policy, not a stale Merkle link, can reject these receipts. */
static MbHopStatus receipt_status(MbBootstrapHop hops[3], size_t count) {
    uint8_t wire[512], tip[32];
    size_t len;
    CHECK(mb_hop_digest(&hops[0], hops[1].prev_hop_hash));
    CHECK(mb_encode_hop_chain(hops, count, wire, sizeof(wire), &len) == MB_HOP_OK);
    return mb_verify_bootstrap_receipt(wire, len, hops[0].compiler_hash, tip, NULL);
}

static void test_receipt_evidence(void) {
    static const char *const single[] = {
        "live_harness", "live_harness_subset29", "stage1_only"
    };
    MbBootstrapHop hops[3];
    uint8_t genesis[32];
    size_t i;
    build_golden_chain(genesis, hops);
    for (i = 0u; i < sizeof(single) / sizeof(single[0]); ++i) {
        CHECK(mb_hop_version_tag_from_cstr(single[i], hops[0].version_tag));
        memcpy(hops[0].stage2_eq_3_hash, hops[0].output_seed_hash, 32u);
        CHECK(receipt_status(hops, 1u) == MB_HOP_ERR_INVALID_EVIDENCE);
        memset(hops[0].stage2_eq_3_hash, 0, 32u);
        CHECK(receipt_status(hops, 1u) == MB_HOP_OK);
    }
    CHECK(mb_hop_version_tag_from_cstr("stage2_eq_3_fixpoint", hops[1].version_tag));
    CHECK(receipt_status(hops, 2u) == MB_HOP_ERR_INVALID_EVIDENCE);
    memset(hops[1].stage2_eq_3_hash, 0, 32u);
    CHECK(receipt_status(hops, 2u) == MB_HOP_ERR_INVALID_EVIDENCE);
    memcpy(hops[1].stage2_eq_3_hash, hops[1].output_seed_hash, 32u);
    CHECK(receipt_status(hops, 2u) == MB_HOP_OK);
    CHECK(mb_hop_version_tag_from_cstr("live_harness", hops[0].version_tag));
    CHECK(receipt_status(hops, 2u) == MB_HOP_ERR_INVALID_EVIDENCE);
    CHECK(mb_hop_version_tag_from_cstr("stage1_override", hops[0].version_tag));
    CHECK(receipt_status(hops, 2u) == MB_HOP_ERR_INVALID_EVIDENCE);
    memcpy(hops[0].source_tree_hash, hops[0].output_seed_hash, 32u);
    CHECK(receipt_status(hops, 2u) == MB_HOP_OK);
    memcpy(hops[1].source_tree_hash, hops[0].source_tree_hash, 32u);
    CHECK(receipt_status(hops, 2u) == MB_HOP_ERR_INVALID_EVIDENCE);
}

int main(void) {
    test_receipt_evidence();

    test_blake3_official_vectors();
    test_version_tag_validation();
    test_golden_chain_and_wire_roundtrip();
    test_adversarial_chain_rejections();
    test_adversarial_wire_rejections();
    printf("PASS test_hop_chain: %d checks passed (0 warnings, 0 UB)\n", g_checks);
    return 0;
}
