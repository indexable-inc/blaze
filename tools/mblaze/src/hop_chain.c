/*
 * hop_chain.c — Zero-dependency strict ISO C99 Merkle-chained BootstrapHop /
 * BootstrapChain (`BZHC01`) attestation verifier for mblaze.
 *
 * Implements:
 *   1. Minimal pure-C99 single-chunk BLAKE3 (official BLAKE3 spec, <= 1024 B)
 *      self-tested against official BLAKE3 test vectors.
 *   2. Exact canonical 200-byte BootstrapHop body codec & domain-separated
 *      hop digest: BLAKE3("blaze-bootstrap-hop-v1\0" || canonical_body).
 *   3. Exact canonical `BZHC01` chain parser & streaming zero-allocation
 *      structural + hash-linkage verifier matching `crates/blaze-security/src/hop_chain.rs`
 *      bit-for-bit.
 */
#include "hop_chain.h"

#include <string.h>

/* -------------------------------------------------------------------------
 * Minimal Pure ISO C99 Single-Chunk BLAKE3 (official BLAKE3 specification)
 * ------------------------------------------------------------------------- */

#define MB_B3_BLOCK_LEN 64u
#define MB_B3_CHUNK_START (1u << 0u)
#define MB_B3_CHUNK_END (1u << 1u)
#define MB_B3_ROOT (1u << 3u)

static const uint32_t MB_B3_IV[8] = {
    0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
    0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
};

static const size_t MB_B3_MSG_PERM[16] = {
    2u, 6u, 3u, 10u, 7u, 0u, 4u, 13u,
    1u, 11u, 12u, 5u, 9u, 14u, 15u, 8u
};

static uint32_t mb_rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

static uint32_t mb_load_le32(const uint8_t b[4]) {
    return ((uint32_t)b[0]) |
           ((uint32_t)b[1] << 8u) |
           ((uint32_t)b[2] << 16u) |
           ((uint32_t)b[3] << 24u);
}

static void mb_store_le32(uint8_t out[4], uint32_t v) {
    out[0] = (uint8_t)(v & 0xffu);
    out[1] = (uint8_t)((v >> 8u) & 0xffu);
    out[2] = (uint8_t)((v >> 16u) & 0xffu);
    out[3] = (uint8_t)((v >> 24u) & 0xffu);
}

static void mb_b3_g(
    uint32_t state[16],
    size_t a,
    size_t b,
    size_t c,
    size_t d,
    uint32_t mx,
    uint32_t my
) {
    state[a] = state[a] + state[b] + mx;
    state[d] = mb_rotr32(state[d] ^ state[a], 16u);
    state[c] = state[c] + state[d];
    state[b] = mb_rotr32(state[b] ^ state[c], 12u);
    state[a] = state[a] + state[b] + my;
    state[d] = mb_rotr32(state[d] ^ state[a], 8u);
    state[c] = state[c] + state[d];
    state[b] = mb_rotr32(state[b] ^ state[c], 7u);
}

static void mb_b3_round(uint32_t state[16], const uint32_t m[16]) {
    /* Column step */
    mb_b3_g(state, 0u, 4u, 8u, 12u, m[0], m[1]);
    mb_b3_g(state, 1u, 5u, 9u, 13u, m[2], m[3]);
    mb_b3_g(state, 2u, 6u, 10u, 14u, m[4], m[5]);
    mb_b3_g(state, 3u, 7u, 11u, 15u, m[6], m[7]);
    /* Diagonal step */
    mb_b3_g(state, 0u, 5u, 10u, 15u, m[8], m[9]);
    mb_b3_g(state, 1u, 6u, 11u, 12u, m[10], m[11]);
    mb_b3_g(state, 2u, 7u, 8u, 13u, m[12], m[13]);
    mb_b3_g(state, 3u, 4u, 9u, 14u, m[14], m[15]);
}

static void mb_b3_permute(uint32_t m[16]) {
    uint32_t tmp[16];
    size_t i;
    for (i = 0u; i < 16u; i += 1u) {
        tmp[i] = m[MB_B3_MSG_PERM[i]];
    }
    memcpy(m, tmp, sizeof(tmp));
}

static void mb_b3_compress(
    const uint32_t cv[8],
    const uint8_t block[MB_B3_BLOCK_LEN],
    uint64_t counter,
    uint32_t block_len,
    uint32_t flags,
    uint32_t out_state[16]
) {
    uint32_t m[16];
    uint32_t state[16];
    size_t i;

    for (i = 0u; i < 16u; i += 1u) {
        m[i] = mb_load_le32(block + (i * 4u));
    }

    for (i = 0u; i < 8u; i += 1u) {
        state[i] = cv[i];
    }
    state[8] = MB_B3_IV[0];
    state[9] = MB_B3_IV[1];
    state[10] = MB_B3_IV[2];
    state[11] = MB_B3_IV[3];
    state[12] = (uint32_t)(counter & UINT64_C(0xffffffff));
    state[13] = (uint32_t)((counter >> 32u) & UINT64_C(0xffffffff));
    state[14] = block_len;
    state[15] = flags;

    for (i = 0u; i < 7u; i += 1u) {
        mb_b3_round(state, m);
        if (i < 6u) {
            mb_b3_permute(m);
        }
    }

    for (i = 0u; i < 8u; i += 1u) {
        state[i] ^= state[i + 8u];
        state[i + 8u] ^= cv[i];
    }

    memcpy(out_state, state, sizeof(state));
}

bool mb_blake3_hash_chunk(const uint8_t *data, size_t len, uint8_t out[MB_HOP_HASH_LEN]) {
    uint32_t cv[8];
    uint32_t state[16];
    uint8_t last_block[MB_B3_BLOCK_LEN];
    size_t offset = 0u;
    uint32_t start_flag = MB_B3_CHUNK_START;
    size_t i;

    if (out == NULL) {
        return false;
    }
    if (len > MB_BLAKE3_CHUNK_LEN) {
        return false;
    }
    if (len > 0u && data == NULL) {
        return false;
    }

    memcpy(cv, MB_B3_IV, sizeof(cv));

    /* Compress all full 64-byte blocks strictly preceding the final block. */
    while (len - offset > MB_B3_BLOCK_LEN) {
        mb_b3_compress(cv, data + offset, UINT64_C(0), MB_B3_BLOCK_LEN, start_flag, state);
        memcpy(cv, state, sizeof(cv));
        start_flag = 0u;
        offset += MB_B3_BLOCK_LEN;
    }

    /* Final block (0..=64 bytes), zero-padded to 64 bytes. */
    memset(last_block, 0, sizeof(last_block));
    if (len > offset) {
        memcpy(last_block, data + offset, len - offset);
    }
    mb_b3_compress(
        cv,
        last_block,
        UINT64_C(0),
        (uint32_t)(len - offset),
        start_flag | MB_B3_CHUNK_END | MB_B3_ROOT,
        state
    );

    for (i = 0u; i < 8u; i += 1u) {
        mb_store_le32(out + (i * 4u), state[i]);
    }
    return true;
}

bool mb_blake3_self_test(void) {
    /* Official BLAKE3 test vector: "" (len 0) */
    static const uint8_t expect_empty[32] = {
        0xafu, 0x13u, 0x49u, 0xb9u, 0xf5u, 0xf9u, 0xa1u, 0xa6u,
        0xa0u, 0x40u, 0x4du, 0xeau, 0x36u, 0xdcu, 0xc9u, 0x49u,
        0x9bu, 0xcbu, 0x25u, 0xc9u, 0xadu, 0xc1u, 0x12u, 0xb7u,
        0xccu, 0x9au, 0x93u, 0xcau, 0xe4u, 0x1fu, 0x32u, 0x62u
    };
    /* Official BLAKE3 test vector: "abc" */
    static const uint8_t expect_abc[32] = {
        0x64u, 0x37u, 0xb3u, 0xacu, 0x38u, 0x46u, 0x51u, 0x33u,
        0xffu, 0xb6u, 0x3bu, 0x75u, 0x27u, 0x3au, 0x8du, 0xb5u,
        0x48u, 0xc5u, 0x58u, 0x46u, 0x5du, 0x79u, 0xdbu, 0x03u,
        0xfdu, 0x35u, 0x9cu, 0x6cu, 0xd5u, 0xbdu, 0x9du, 0x85u
    };
    /* Official BLAKE3 test vector: len 63 (0..62) */
    static const uint8_t expect_63[32] = {
        0xe9u, 0xbcu, 0x37u, 0xa5u, 0x94u, 0xdau, 0xadu, 0x83u,
        0xbeu, 0x94u, 0x70u, 0xdfu, 0x7fu, 0x7bu, 0x37u, 0x98u,
        0x29u, 0x7cu, 0x3du, 0x83u, 0x4cu, 0xe8u, 0x0bu, 0xa8u,
        0x5du, 0x6eu, 0x20u, 0x76u, 0x27u, 0xb7u, 0xdbu, 0x7bu
    };
    /* Official BLAKE3 test vector: len 64 (0..63) */
    static const uint8_t expect_64[32] = {
        0x4eu, 0xedu, 0x71u, 0x41u, 0xeau, 0x4au, 0x5cu, 0xd4u,
        0xb7u, 0x88u, 0x60u, 0x6bu, 0xd2u, 0x3fu, 0x46u, 0xe2u,
        0x12u, 0xafu, 0x9cu, 0xacu, 0xebu, 0xacu, 0xdcu, 0x7du,
        0x1fu, 0x4cu, 0x6du, 0xc7u, 0xf2u, 0x51u, 0x1bu, 0x98u
    };
    /* Official BLAKE3 test vector: len 65 (0..64) */
    static const uint8_t expect_65[32] = {
        0xdeu, 0x1eu, 0x5fu, 0xa0u, 0xbeu, 0x70u, 0xdfu, 0x6du,
        0x2bu, 0xe8u, 0xffu, 0xfdu, 0x0eu, 0x99u, 0xceu, 0xaau,
        0x8eu, 0xb6u, 0xe8u, 0xc9u, 0x3au, 0x63u, 0xf2u, 0xd8u,
        0xd1u, 0xc3u, 0x0eu, 0xcbu, 0x6bu, 0x26u, 0x3du, 0xeeu
    };
    /* Official BLAKE3 test vector: len 1024 (i % 251) */
    static const uint8_t expect_1024[32] = {
        0x42u, 0x21u, 0x47u, 0x39u, 0xf0u, 0x95u, 0xa4u, 0x06u,
        0xf3u, 0xfcu, 0x83u, 0xdeu, 0xb8u, 0x89u, 0x74u, 0x4au,
        0xc0u, 0x0du, 0xf8u, 0x31u, 0xc1u, 0x0du, 0xaau, 0x55u,
        0x18u, 0x9bu, 0x5du, 0x12u, 0x1cu, 0x85u, 0x5au, 0xf7u
    };
    static const uint8_t abc[3] = { 'a', 'b', 'c' };
    uint8_t seq[MB_BLAKE3_CHUNK_LEN];
    uint8_t digest[32];
    size_t i;

    for (i = 0u; i < MB_BLAKE3_CHUNK_LEN; i += 1u) {
        seq[i] = (uint8_t)(i % 251u);
    }

    if (!mb_blake3_hash_chunk(NULL, 0u, digest) || memcmp(digest, expect_empty, 32u) != 0) {
        return false;
    }
    if (!mb_blake3_hash_chunk(abc, sizeof(abc), digest) || memcmp(digest, expect_abc, 32u) != 0) {
        return false;
    }
    if (!mb_blake3_hash_chunk(seq, 63u, digest) || memcmp(digest, expect_63, 32u) != 0) {
        return false;
    }
    if (!mb_blake3_hash_chunk(seq, 64u, digest) || memcmp(digest, expect_64, 32u) != 0) {
        return false;
    }
    if (!mb_blake3_hash_chunk(seq, 65u, digest) || memcmp(digest, expect_65, 32u) != 0) {
        return false;
    }
    if (!mb_blake3_hash_chunk(seq, 1024u, digest) || memcmp(digest, expect_1024, 32u) != 0) {
        return false;
    }
    return true;
}

/* -------------------------------------------------------------------------
 * Canonical `version_tag` UTF-8 + Zero-Padding Validation (matches Rust)
 * ------------------------------------------------------------------------- */

static bool mb_is_utf8_cont(uint8_t b) {
    return (b & 0xc0u) == 0x80u;
}

static bool mb_is_valid_utf8(const uint8_t *bytes, size_t len) {
    size_t i = 0u;
    while (i < len) {
        uint8_t b0 = bytes[i];
        if (b0 <= 0x7fu) {
            i += 1u;
        } else if (b0 >= 0xc2u && b0 <= 0xdfu) {
            if (i + 2u > len || !mb_is_utf8_cont(bytes[i + 1u])) {
                return false;
            }
            i += 2u;
        } else if (b0 == 0xe0u) {
            if (i + 3u > len ||
                bytes[i + 1u] < 0xa0u || bytes[i + 1u] > 0xbfu ||
                !mb_is_utf8_cont(bytes[i + 2u])) {
                return false;
            }
            i += 3u;
        } else if ((b0 >= 0xe1u && b0 <= 0xecu) || (b0 >= 0xeeu && b0 <= 0xefu)) {
            if (i + 3u > len ||
                !mb_is_utf8_cont(bytes[i + 1u]) ||
                !mb_is_utf8_cont(bytes[i + 2u])) {
                return false;
            }
            i += 3u;
        } else if (b0 == 0xedu) {
            if (i + 3u > len ||
                bytes[i + 1u] < 0x80u || bytes[i + 1u] > 0x9fu ||
                !mb_is_utf8_cont(bytes[i + 2u])) {
                return false;
            }
            i += 3u;
        } else if (b0 == 0xf0u) {
            if (i + 4u > len ||
                bytes[i + 1u] < 0x90u || bytes[i + 1u] > 0xbfu ||
                !mb_is_utf8_cont(bytes[i + 2u]) ||
                !mb_is_utf8_cont(bytes[i + 3u])) {
                return false;
            }
            i += 4u;
        } else if (b0 >= 0xf1u && b0 <= 0xf3u) {
            if (i + 4u > len ||
                !mb_is_utf8_cont(bytes[i + 1u]) ||
                !mb_is_utf8_cont(bytes[i + 2u]) ||
                !mb_is_utf8_cont(bytes[i + 3u])) {
                return false;
            }
            i += 4u;
        } else if (b0 == 0xf4u) {
            if (i + 4u > len ||
                bytes[i + 1u] < 0x80u || bytes[i + 1u] > 0x8fu ||
                !mb_is_utf8_cont(bytes[i + 2u]) ||
                !mb_is_utf8_cont(bytes[i + 3u])) {
                return false;
            }
            i += 4u;
        } else {
            return false;
        }
    }
    return true;
}

bool mb_hop_version_tag_valid(const uint8_t tag[MB_HOP_VERSION_TAG_LEN]) {
    size_t len = 0u;
    size_t i;

    if (tag == NULL) {
        return false;
    }
    while (len < MB_HOP_VERSION_TAG_LEN && tag[len] != 0u) {
        len += 1u;
    }
    for (i = len; i < MB_HOP_VERSION_TAG_LEN; i += 1u) {
        if (tag[i] != 0u) {
            return false;
        }
    }
    return mb_is_valid_utf8(tag, len);
}

bool mb_hop_version_tag_from_cstr(const char *s, uint8_t out[MB_HOP_VERSION_TAG_LEN]) {
    size_t len;
    if (s == NULL || out == NULL) {
        return false;
    }
    len = strlen(s);
    if (len > MB_HOP_VERSION_TAG_LEN) {
        return false;
    }
    /* Copy before padding so an in-place conversion preserves the tag. */
    memmove(out, s, len);
    if (len < MB_HOP_VERSION_TAG_LEN) {
        memset(out + len, 0, MB_HOP_VERSION_TAG_LEN - len);
    }
    return mb_hop_version_tag_valid(out);
}

/* -------------------------------------------------------------------------
 * Canonical 200-Byte BootstrapHop Body & Domain-Separated BLAKE3 Digest
 * ------------------------------------------------------------------------- */

bool mb_hop_encode_body(const MbBootstrapHop *hop, uint8_t out[MB_HOP_BODY_LEN]) {
    if (hop == NULL || out == NULL) {
        return false;
    }
    /* Bytes 0..4: hop_index (u32 LE) */
    mb_store_le32(out, hop->hop_index);
    /* Bytes 4..8: reserved (must be 0; 8-byte alignment for hashes) */
    memset(out + 4u, 0, 4u);
    /* Bytes 8..40: prev_hop_hash */
    memcpy(out + 8u, hop->prev_hop_hash, MB_HOP_HASH_LEN);
    /* Bytes 40..72: compiler_hash */
    memcpy(out + 40u, hop->compiler_hash, MB_HOP_HASH_LEN);
    /* Bytes 72..104: source_tree_hash */
    memcpy(out + 72u, hop->source_tree_hash, MB_HOP_HASH_LEN);
    /* Bytes 104..136: output_seed_hash */
    memcpy(out + 104u, hop->output_seed_hash, MB_HOP_HASH_LEN);
    /* Bytes 136..168: stage2_eq_3_hash */
    memcpy(out + 136u, hop->stage2_eq_3_hash, MB_HOP_HASH_LEN);
    /* Bytes 168..200: version_tag */
    memcpy(out + 168u, hop->version_tag, MB_HOP_VERSION_TAG_LEN);
    return true;
}

MbHopStatus mb_hop_decode_body(const uint8_t in[MB_HOP_BODY_LEN], MbBootstrapHop *out) {
    if (in == NULL || out == NULL) {
        return MB_HOP_ERR_NULL_ARG;
    }
    if (in[4] != 0u || in[5] != 0u || in[6] != 0u || in[7] != 0u) {
        return MB_HOP_ERR_NONZERO_RESERVED;
    }
    if (!mb_hop_version_tag_valid(in + 168u)) {
        return MB_HOP_ERR_INVALID_VERSION_TAG;
    }

    out->hop_index = mb_load_le32(in);
    memcpy(out->prev_hop_hash, in + 8u, MB_HOP_HASH_LEN);
    memcpy(out->compiler_hash, in + 40u, MB_HOP_HASH_LEN);
    memcpy(out->source_tree_hash, in + 72u, MB_HOP_HASH_LEN);
    memcpy(out->output_seed_hash, in + 104u, MB_HOP_HASH_LEN);
    memcpy(out->stage2_eq_3_hash, in + 136u, MB_HOP_HASH_LEN);
    memcpy(out->version_tag, in + 168u, MB_HOP_VERSION_TAG_LEN);
    return MB_HOP_OK;
}

/* Explicit ASCII bytes for "blaze-bootstrap-hop-v1\0" (23 bytes, charset-independent). */
static const uint8_t MB_HOP_DIGEST_DOMAIN_BYTES[MB_HOP_DIGEST_DOMAIN_LEN] = {
    0x62u, 0x6cu, 0x61u, 0x7au, 0x65u, 0x2du, /* "blaze-" */
    0x62u, 0x6fu, 0x6fu, 0x74u, 0x73u, 0x74u, 0x72u, 0x61u, 0x70u, 0x2du, /* "bootstrap-" */
    0x68u, 0x6fu, 0x70u, 0x2du, /* "hop-" */
    0x76u, 0x31u, 0x00u /* "v1\0" */
};

bool mb_hop_digest(const MbBootstrapHop *hop, uint8_t out[MB_HOP_HASH_LEN]) {
    uint8_t msg[MB_HOP_DIGEST_DOMAIN_LEN + MB_HOP_BODY_LEN];
    if (hop == NULL || out == NULL) {
        return false;
    }
    /* Exact 23-byte domain prefix: "blaze-bootstrap-hop-v1\0" */
    memcpy(msg, MB_HOP_DIGEST_DOMAIN_BYTES, MB_HOP_DIGEST_DOMAIN_LEN);
    if (!mb_hop_encode_body(hop, msg + MB_HOP_DIGEST_DOMAIN_LEN)) {
        return false;
    }
    return mb_blake3_hash_chunk(msg, sizeof(msg), out);
}

/* -------------------------------------------------------------------------
 * Canonical `BZHC01` Wire Codec & Merkle Hop-Chain Verifier
 * ------------------------------------------------------------------------- */

/* Explicit ASCII bytes for "BZHC01" (charset-independent). */
static const uint8_t MB_HOP_MAGIC[MB_HOP_MAGIC_LEN] = {
    0x42u, 0x5au, 0x48u, 0x43u, 0x30u, 0x31u
};

static bool mb_is_all_zero_hash(const uint8_t h[MB_HOP_HASH_LEN]) {
    size_t i;
    uint8_t acc = 0u;
    for (i = 0u; i < MB_HOP_HASH_LEN; i += 1u) {
        acc |= h[i];
    }
    return acc == 0u;
}

static MbHopStatus mb_parse_header(
    const uint8_t *wire,
    size_t wire_len,
    uint32_t *out_hop_count
) {
    uint32_t hop_count;

    if (wire == NULL || out_hop_count == NULL) {
        return MB_HOP_ERR_NULL_ARG;
    }
    if (wire_len > MB_MAX_HOP_CHAIN_BYTES) {
        return MB_HOP_ERR_PAYLOAD_TOO_LARGE;
    }
    if (wire_len < MB_HOP_HEADER_LEN) {
        return MB_HOP_ERR_TRUNCATED;
    }
    if (memcmp(wire, MB_HOP_MAGIC, MB_HOP_MAGIC_LEN) != 0) {
        return MB_HOP_ERR_INVALID_MAGIC;
    }
    if (wire[6] != MB_HOP_WIRE_VERSION) {
        return MB_HOP_ERR_UNSUPPORTED_VERSION;
    }
    if (wire[7] != 0u) {
        return MB_HOP_ERR_NONZERO_RESERVED;
    }
    hop_count = mb_load_le32(wire + 8u);
    if (hop_count == 0u) {
        return MB_HOP_ERR_EMPTY_CHAIN;
    }
    if (hop_count > MB_MAX_HOP_CHAIN_LEN) {
        return MB_HOP_ERR_CHAIN_TOO_LONG;
    }

    *out_hop_count = hop_count;
    return MB_HOP_OK;
}

MbHopStatus mb_encode_hop_chain(
    const MbBootstrapHop *hops,
    size_t hop_count,
    uint8_t *out_buf,
    size_t out_cap,
    size_t *out_len
) {
    size_t record_len;
    size_t total_len;
    size_t offset;
    size_t i;

    if (out_len == NULL || (hop_count > 0u && hops == NULL) || out_buf == NULL) {
        return MB_HOP_ERR_NULL_ARG;
    }
    if (hop_count == 0u) {
        return MB_HOP_ERR_EMPTY_CHAIN;
    }
    if (hop_count > MB_MAX_HOP_CHAIN_LEN) {
        return MB_HOP_ERR_CHAIN_TOO_LONG;
    }

    record_len = MB_HOP_BODY_LEN + MB_HOP_SIG_HEADER_LEN;
    if (hop_count > ((size_t)MB_MAX_HOP_CHAIN_BYTES - MB_HOP_HEADER_LEN) / record_len) {
        return MB_HOP_ERR_PAYLOAD_TOO_LARGE;
    }
    total_len = MB_HOP_HEADER_LEN + (hop_count * record_len);
    if (total_len > out_cap) {
        return MB_HOP_ERR_CAPACITY_EXCEEDED;
    }

    for (i = 0u; i < hop_count; i += 1u) {
        if (!mb_hop_version_tag_valid(hops[i].version_tag)) {
            return MB_HOP_ERR_INVALID_VERSION_TAG;
        }
    }

    memcpy(out_buf, MB_HOP_MAGIC, MB_HOP_MAGIC_LEN);
    out_buf[6] = MB_HOP_WIRE_VERSION;
    out_buf[7] = 0u;
    mb_store_le32(out_buf + 8u, (uint32_t)hop_count);
    offset = MB_HOP_HEADER_LEN;

    for (i = 0u; i < hop_count; i += 1u) {
        (void)mb_hop_encode_body(&hops[i], out_buf + offset);
        offset += MB_HOP_BODY_LEN;
        /* sig_count = 0, sig_reserved = [0, 0, 0] */
        memset(out_buf + offset, 0, MB_HOP_SIG_HEADER_LEN);
        offset += MB_HOP_SIG_HEADER_LEN;
    }

    *out_len = offset;
    return MB_HOP_OK;
}

MbHopStatus mb_parse_hop_chain(
    const uint8_t *wire,
    size_t wire_len,
    MbBootstrapHop *out_hops,
    uint8_t *out_sig_counts,
    size_t max_hops,
    size_t *out_hop_count
) {
    uint32_t hop_count = 0u;
    size_t offset = MB_HOP_HEADER_LEN;
    uint32_t i;
    MbHopStatus status;

    if (out_hops == NULL || out_hop_count == NULL) {
        return MB_HOP_ERR_NULL_ARG;
    }
    status = mb_parse_header(wire, wire_len, &hop_count);
    if (status != MB_HOP_OK) {
        return status;
    }
    if ((size_t)hop_count > max_hops) {
        return MB_HOP_ERR_CAPACITY_EXCEEDED;
    }

    for (i = 0u; i < hop_count; i += 1u) {
        uint8_t sig_count;
        size_t sig_bytes;

        if (wire_len - offset < MB_HOP_BODY_LEN + MB_HOP_SIG_HEADER_LEN) {
            return MB_HOP_ERR_TRUNCATED;
        }
        status = mb_hop_decode_body(wire + offset, &out_hops[i]);
        if (status != MB_HOP_OK) {
            return status;
        }
        offset += MB_HOP_BODY_LEN;

        sig_count = wire[offset];
        if (wire[offset + 1u] != 0u || wire[offset + 2u] != 0u || wire[offset + 3u] != 0u) {
            return MB_HOP_ERR_NONZERO_RESERVED;
        }
        if (sig_count > MB_MAX_HOP_SIGNATURES) {
            return MB_HOP_ERR_TOO_MANY_SIGNATURES;
        }
        offset += MB_HOP_SIG_HEADER_LEN;

        sig_bytes = (size_t)sig_count * MB_HOP_SIG_ENTRY_LEN;
        if (wire_len - offset < sig_bytes) {
            return MB_HOP_ERR_TRUNCATED;
        }
        offset += sig_bytes;

        if (out_sig_counts != NULL) {
            out_sig_counts[i] = sig_count;
        }
    }

    if (offset != wire_len) {
        return MB_HOP_ERR_TRAILING_BYTES;
    }

    *out_hop_count = (size_t)hop_count;
    return MB_HOP_OK;
}

static MbHopStatus mb_verify_hop_step(
    const MbBootstrapHop *hop,
    uint32_t expected_index,
    const uint8_t expected_genesis_mblaze[MB_HOP_HASH_LEN],
    uint8_t prev_digest[MB_HOP_HASH_LEN],
    uint8_t prev_output_seed[MB_HOP_HASH_LEN]
) {
    if (!mb_hop_version_tag_valid(hop->version_tag)) {
        return MB_HOP_ERR_INVALID_VERSION_TAG;
    }

    if (expected_index == 0u) {
        if (hop->hop_index != 0u) {
            return MB_HOP_ERR_INVALID_GENESIS_INDEX;
        }
        if (!mb_is_all_zero_hash(hop->prev_hop_hash)) {
            return MB_HOP_ERR_NONZERO_GENESIS_PREV_HASH;
        }
        if (memcmp(hop->compiler_hash, expected_genesis_mblaze, MB_HOP_HASH_LEN) != 0) {
            return MB_HOP_ERR_GENESIS_COMPILER_MISMATCH;
        }
    } else {
        if (hop->hop_index != expected_index) {
            return MB_HOP_ERR_NON_CONSECUTIVE_INDEX;
        }
        if (mb_is_all_zero_hash(hop->prev_hop_hash)) {
            return MB_HOP_ERR_ZERO_NON_GENESIS_PREV_HASH;
        }
        if (memcmp(hop->prev_hop_hash, prev_digest, MB_HOP_HASH_LEN) != 0) {
            return MB_HOP_ERR_BROKEN_PREV_HOP_HASH;
        }
        if (memcmp(hop->compiler_hash, prev_output_seed, MB_HOP_HASH_LEN) != 0) {
            return MB_HOP_ERR_BROKEN_COMPILER_LINK;
        }
    }

    (void)mb_hop_digest(hop, prev_digest);
    memcpy(prev_output_seed, hop->output_seed_hash, MB_HOP_HASH_LEN);
    return MB_HOP_OK;
}

MbHopStatus mb_verify_hop_chain(
    const MbBootstrapHop *hops,
    size_t hop_count,
    const uint8_t expected_genesis_mblaze[MB_HOP_HASH_LEN],
    uint8_t out_tip_digest[MB_HOP_HASH_LEN],
    uint32_t *out_failed_hop_index
) {
    uint8_t prev_digest[MB_HOP_HASH_LEN];
    uint8_t prev_output_seed[MB_HOP_HASH_LEN];
    size_t i;

    if (out_failed_hop_index != NULL) {
        *out_failed_hop_index = 0u;
    }
    if (expected_genesis_mblaze == NULL || out_tip_digest == NULL ||
        (hop_count > 0u && hops == NULL)) {
        return MB_HOP_ERR_NULL_ARG;
    }
    if (hop_count == 0u) {
        return MB_HOP_ERR_EMPTY_CHAIN;
    }
    if (hop_count > MB_MAX_HOP_CHAIN_LEN) {
        return MB_HOP_ERR_CHAIN_TOO_LONG;
    }

    memset(prev_digest, 0, sizeof(prev_digest));
    memset(prev_output_seed, 0, sizeof(prev_output_seed));

    for (i = 0u; i < hop_count; i += 1u) {
        MbHopStatus status = mb_verify_hop_step(
            &hops[i],
            (uint32_t)i,
            expected_genesis_mblaze,
            prev_digest,
            prev_output_seed
        );
        if (status != MB_HOP_OK) {
            if (out_failed_hop_index != NULL) {
                *out_failed_hop_index = (uint32_t)i;
            }
            return status;
        }
    }

    memcpy(out_tip_digest, prev_digest, MB_HOP_HASH_LEN);
    return MB_HOP_OK;
}

MbHopStatus mb_verify_hop_chain_wire(
    const uint8_t *wire,
    size_t wire_len,
    const uint8_t expected_genesis_mblaze[MB_HOP_HASH_LEN],
    uint8_t out_tip_digest[MB_HOP_HASH_LEN],
    uint32_t *out_failed_hop_index
) {
    uint32_t hop_count = 0u;
    uint8_t prev_digest[MB_HOP_HASH_LEN];
    uint8_t prev_output_seed[MB_HOP_HASH_LEN];
    size_t offset = MB_HOP_HEADER_LEN;
    uint32_t i;
    MbHopStatus status;

    if (out_failed_hop_index != NULL) {
        *out_failed_hop_index = 0u;
    }
    if (expected_genesis_mblaze == NULL || out_tip_digest == NULL) {
        return MB_HOP_ERR_NULL_ARG;
    }
    status = mb_parse_header(wire, wire_len, &hop_count);
    if (status != MB_HOP_OK) {
        return status;
    }

    memset(prev_digest, 0, sizeof(prev_digest));
    memset(prev_output_seed, 0, sizeof(prev_output_seed));

    for (i = 0u; i < hop_count; i += 1u) {
        MbBootstrapHop hop;
        uint8_t sig_count;
        size_t sig_bytes;

        if (wire_len - offset < MB_HOP_BODY_LEN + MB_HOP_SIG_HEADER_LEN) {
            if (out_failed_hop_index != NULL) {
                *out_failed_hop_index = i;
            }
            return MB_HOP_ERR_TRUNCATED;
        }
        status = mb_hop_decode_body(wire + offset, &hop);
        if (status != MB_HOP_OK) {
            if (out_failed_hop_index != NULL) {
                *out_failed_hop_index = i;
            }
            return status;
        }
        offset += MB_HOP_BODY_LEN;

        sig_count = wire[offset];
        if (wire[offset + 1u] != 0u || wire[offset + 2u] != 0u || wire[offset + 3u] != 0u) {
            if (out_failed_hop_index != NULL) {
                *out_failed_hop_index = i;
            }
            return MB_HOP_ERR_NONZERO_RESERVED;
        }
        if (sig_count > MB_MAX_HOP_SIGNATURES) {
            if (out_failed_hop_index != NULL) {
                *out_failed_hop_index = i;
            }
            return MB_HOP_ERR_TOO_MANY_SIGNATURES;
        }
        offset += MB_HOP_SIG_HEADER_LEN;

        sig_bytes = (size_t)sig_count * MB_HOP_SIG_ENTRY_LEN;
        if (wire_len - offset < sig_bytes) {
            if (out_failed_hop_index != NULL) {
                *out_failed_hop_index = i;
            }
            return MB_HOP_ERR_TRUNCATED;
        }
        offset += sig_bytes;

        status = mb_verify_hop_step(&hop, i, expected_genesis_mblaze, prev_digest, prev_output_seed);
        if (status != MB_HOP_OK) {
            if (out_failed_hop_index != NULL) {
                *out_failed_hop_index = i;
            }
            return status;
        }
    }

    if (offset != wire_len) {
        return MB_HOP_ERR_TRAILING_BYTES;
    }

    memcpy(out_tip_digest, prev_digest, MB_HOP_HASH_LEN);
    return MB_HOP_OK;
}

static bool mb_receipt_is(const MbBootstrapHop *hop, const char *kind) {
    return strncmp((const char *)hop->version_tag, kind, MB_HOP_VERSION_TAG_LEN) == 0;
}

MbHopStatus mb_verify_bootstrap_receipt(
    const uint8_t *wire, size_t wire_len,
    const uint8_t expected_genesis_mblaze[MB_HOP_HASH_LEN],
    uint8_t out_tip_digest[MB_HOP_HASH_LEN], uint32_t *out_failed_hop_index
) {
    MbBootstrapHop hops[2];
    size_t count = 0u;
    MbHopStatus st;
    if (out_failed_hop_index != NULL) { *out_failed_hop_index = 0u; }
    st = mb_parse_hop_chain(wire, wire_len, hops, NULL, 2u, &count);
    if (st != MB_HOP_OK) { return st; }
    st = mb_verify_hop_chain(hops, count, expected_genesis_mblaze,
                             out_tip_digest, out_failed_hop_index);
    if (st != MB_HOP_OK) { return st; }
    if (mb_is_all_zero_hash(hops[0].output_seed_hash) ||
        mb_is_all_zero_hash(hops[0].source_tree_hash) ||
        !mb_is_all_zero_hash(hops[0].stage2_eq_3_hash)) {
        return MB_HOP_ERR_INVALID_EVIDENCE;
    }
    if (count == 1u) {
        return (mb_receipt_is(&hops[0], MB_RECEIPT_LIVE) ||
                mb_receipt_is(&hops[0], MB_RECEIPT_SUBSET) ||
                mb_receipt_is(&hops[0], MB_RECEIPT_STAGE1))
            ? MB_HOP_OK : MB_HOP_ERR_INVALID_EVIDENCE;
    }
    /* An override consumes the supplied compiler itself as its input. */
    if (!mb_receipt_is(&hops[0], MB_RECEIPT_STAGE1) &&
        (!mb_receipt_is(&hops[0], MB_RECEIPT_OVERRIDE) ||
         memcmp(hops[0].source_tree_hash, hops[0].output_seed_hash, MB_HOP_HASH_LEN) != 0)) {
        return MB_HOP_ERR_INVALID_EVIDENCE;
    }
    if (!mb_receipt_is(&hops[1], MB_RECEIPT_FIXPOINT) ||
        mb_is_all_zero_hash(hops[1].stage2_eq_3_hash) ||
        mb_is_all_zero_hash(hops[1].source_tree_hash) ||
        memcmp(hops[1].source_tree_hash, hops[0].source_tree_hash, MB_HOP_HASH_LEN) == 0 ||
        memcmp(hops[1].stage2_eq_3_hash, hops[1].output_seed_hash, MB_HOP_HASH_LEN) != 0) {
        if (out_failed_hop_index != NULL) { *out_failed_hop_index = 1u; }
        return MB_HOP_ERR_INVALID_EVIDENCE;
    }
    return MB_HOP_OK;
}

const char *mb_hop_status_str(MbHopStatus status) {

    switch (status) {
        case MB_HOP_ERR_INVALID_EVIDENCE: return "invalid bootstrap receipt evidence";
        case MB_HOP_OK: return "ok";
        case MB_HOP_ERR_NULL_ARG: return "null argument";
        case MB_HOP_ERR_EMPTY_CHAIN: return "empty hop chain";
        case MB_HOP_ERR_CHAIN_TOO_LONG: return "hop chain exceeds maximum length";
        case MB_HOP_ERR_PAYLOAD_TOO_LARGE: return "hop chain wire payload too large";
        case MB_HOP_ERR_INVALID_MAGIC: return "invalid BZHC01 magic";
        case MB_HOP_ERR_UNSUPPORTED_VERSION: return "unsupported BZHC01 wire version";
        case MB_HOP_ERR_NONZERO_RESERVED: return "non-zero reserved bytes";
        case MB_HOP_ERR_TRUNCATED: return "truncated BZHC01 wire payload";
        case MB_HOP_ERR_TRAILING_BYTES: return "trailing bytes after BZHC01 hop chain";
        case MB_HOP_ERR_TOO_MANY_SIGNATURES: return "too many signatures on hop";
        case MB_HOP_ERR_CAPACITY_EXCEEDED: return "output buffer capacity exceeded";
        case MB_HOP_ERR_INVALID_VERSION_TAG: return "invalid UTF-8 or non-canonical version_tag";
        case MB_HOP_ERR_INVALID_GENESIS_INDEX: return "genesis hop_index must be 0";
        case MB_HOP_ERR_NONZERO_GENESIS_PREV_HASH: return "genesis prev_hop_hash must be all-zero";
        case MB_HOP_ERR_ZERO_NON_GENESIS_PREV_HASH: return "non-genesis prev_hop_hash must not be all-zero";
        case MB_HOP_ERR_GENESIS_COMPILER_MISMATCH: return "genesis compiler_hash mismatch";
        case MB_HOP_ERR_NON_CONSECUTIVE_INDEX: return "non-consecutive hop_index";
        case MB_HOP_ERR_BROKEN_PREV_HOP_HASH: return "broken prev_hop_hash Merkle link";
        case MB_HOP_ERR_BROKEN_COMPILER_LINK: return "broken compiler_hash != prev.output_seed_hash";
    }
    return "unknown error";
}
