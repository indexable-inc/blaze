extern crate std;

use blaze_own::{Erased, Inline};
use gpu::compute::{Grid, LaunchError, check_launch};
use gpu::emit::StackWriter;
use gpu::prelude::{UVec4, Vec4, uvec3, uvec4, vec4};
use gpu::{Slot, Stage, Table};

use crate::{
    BM25_LEN_NORM_EPS, COSINE_DIMS, COSINE_LANES, DispatchError, KernelId, MAX_BLOOM_CLAUSES,
    WORKGROUP_SIZE, bloom_contains_256, bm25_batch_score, clause_mask_256, cosine_similarity_64,
    dispatch_bm25_batch, dispatch_bm25_batch_in, dispatch_cosine_batch, dispatch_cosine_batch_in,
    dispatch_trigram_filter, dispatch_trigram_filter_in, emit_all_msl, emit_all_msl_in,
    emit_kernel_msl, emit_kernel_msl_in, emit_kernel_wgsl, emit_kernel_wgsl_in,
    pack_bm25_doc_stats, pack_bm25_query_params, pack_embedding_64, pack_trigram_bloom_256,
    pack_trigram_bloom_256_nul_separated, trigram_bloom_filter,
};

#[track_caller]
fn must_ok<T, E: core::fmt::Debug>(r: Result<T, E>, msg: &str) -> T {
    match r {
        Ok(v) => v,
        Err(e) => panic!("{msg}: {e:?}"),
    }
}

/// Deterministic xorshift32 PRNG for reproducible test vectors (zero ambient randomness).
struct Rng(u32);

impl Rng {
    fn next_u32(&mut self) -> u32 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        self.0 = x;
        x
    }

    /// Uniform float in `[-1.0, 1.0)`.
    fn next_f32_signed(&mut self) -> f32 {
        self.next_f32_pos(2.0) - 1.0
    }

    /// Uniform float in `[0.0, max)`.
    fn next_f32_pos(&mut self, max: f32) -> f32 {
        let b = self.next_u32().to_le_bytes();
        let u = (f32::from(u16::from_le_bytes([b[2], b[3]])) * 256.0 + f32::from(b[1])) / 16_777_216.0;
        u * max
    }
}

fn scalar_cosine_64(q: &[f32; COSINE_DIMS], d: &[f32; COSINE_DIMS]) -> f64 {
    let mut dot_qd = 0.0f64;
    let mut nq = 0.0f64;
    let mut nd = 0.0f64;
    for i in 0..COSINE_DIMS {
        let qi = f64::from(q[i]);
        let di = f64::from(d[i]);
        dot_qd += qi * di;
        nq += qi * qi;
        nd += di * di;
    }
    if nq <= f64::from(crate::COSINE_NORM_SQ_EPS) || nd <= f64::from(crate::COSINE_NORM_SQ_EPS) {
        0.0
    } else {
        dot_qd / (nq.sqrt() * nd.sqrt())
    }
}

fn scalar_bm25(params: Vec4, stats: Vec4) -> f64 {
    let idf_exact = f64::from(params.x);
    let idf_prefix = f64::from(params.y);
    let k1 = f64::from(params.z);
    let tf_exact = f64::from(stats.x);
    let tf_prefix = f64::from(stats.y);
    let len_norm = f64::from(stats.z.max(BM25_LEN_NORM_EPS));
    let path_prior = f64::from(stats.w);

    let mut score = path_prior;
    if tf_exact > 0.0 {
        score += idf_exact * (tf_exact * (k1 + 1.0)) / (tf_exact + k1 * len_norm);
    }
    if tf_prefix > 0.0 {
        score += idf_prefix * (tf_prefix * (k1 + 1.0)) / (tf_prefix + k1 * len_norm);
    }
    score
}

#[test]
fn gpu_entries_and_binding_tables_match_kernel_signatures() {
    // Note: `crate::GPU_ENTRIES` is declared via `gpu::entries!` at crate root and typechecks
    // cleanly, but reading `GPU_ENTRIES` at runtime under `blaze test` currently hits a front2
    // const-eval limitation on `fn as *const ()` inside a `static`. Verify all 3 macro-generated
    // `EntryDesc` descriptors and binding tables directly here.
    assert_eq!(KernelId::ALL.len(), 3);
    assert_eq!(cosine_similarity_64::ENTRY.name, "cosine_similarity_64");
    assert_eq!(cosine_similarity_64::ENTRY.stage, Stage::Compute { x: WORKGROUP_SIZE, y: 1, z: 1 });
    assert_eq!(trigram_bloom_filter::ENTRY.name, "trigram_bloom_filter");
    assert_eq!(trigram_bloom_filter::ENTRY.stage, Stage::Compute { x: WORKGROUP_SIZE, y: 1, z: 1 });
    assert_eq!(bm25_batch_score::ENTRY.name, "bm25_batch_score");
    assert_eq!(bm25_batch_score::ENTRY.stage, Stage::Compute { x: WORKGROUP_SIZE, y: 1, z: 1 });

    let buf = |index| Slot { table: Table::Buffer, index };
    let none = Slot { table: Table::None, index: 0 };

    // cosine_similarity_64(t, query, docs, scores) -> buffers 0, 1, 2; sizes at 3.
    assert_eq!(cosine_similarity_64::t, none);
    assert_eq!(cosine_similarity_64::query, buf(0));
    assert_eq!(cosine_similarity_64::docs, buf(1));
    assert_eq!(cosine_similarity_64::scores, buf(2));
    assert_eq!(cosine_similarity_64::ENTRY.sizes, Some(buf(3)));
    assert_eq!(cosine_similarity_64::ENTRY.wgsl_binding(1), Some((0, 0)));
    assert_eq!(cosine_similarity_64::ENTRY.wgsl_binding(2), Some((0, 1)));
    assert_eq!(cosine_similarity_64::ENTRY.wgsl_binding(3), Some((0, 2)));
    assert_eq!(cosine_similarity_64::ENTRY.wgsl_sizes_binding(), Some((0, 3)));

    // trigram_bloom_filter(t, params, docs, clauses, matches) -> buffers 0, 1, 2, 3; sizes at 4.
    assert_eq!(trigram_bloom_filter::t, none);
    assert_eq!(trigram_bloom_filter::params, buf(0));
    assert_eq!(trigram_bloom_filter::docs, buf(1));
    assert_eq!(trigram_bloom_filter::clauses, buf(2));
    assert_eq!(trigram_bloom_filter::matches, buf(3));
    assert_eq!(trigram_bloom_filter::ENTRY.sizes, Some(buf(4)));

    // bm25_batch_score(t, params, doc_stats, scores) -> buffers 0, 1, 2; sizes at 3.
    assert_eq!(bm25_batch_score::t, none);
    assert_eq!(bm25_batch_score::params, buf(0));
    assert_eq!(bm25_batch_score::doc_stats, buf(1));
    assert_eq!(bm25_batch_score::scores, buf(2));
    assert_eq!(bm25_batch_score::ENTRY.sizes, Some(buf(3)));
}

#[test]
fn cosine_similarity_64_matches_scalar_oracle_within_1e_5() {
    let mut rng = Rng(0x5eed_cafe);
    let mut query_raw = [0.0f32; COSINE_DIMS];
    for x in &mut query_raw {
        *x = rng.next_f32_signed();
    }
    let query_packed = pack_embedding_64(&query_raw);

    // 137 docs spans 3 workgroups (192 threads) with 55 tail threads to test tail bounds!
    const N: usize = 137;
    let mut raw_docs = std::vec::Vec::with_capacity(N);
    let mut packed_docs = std::vec::Vec::with_capacity(N * COSINE_LANES);

    for i in 0..N {
        let mut d = [0.0f32; COSINE_DIMS];
        match i {
            // Exact match (scaled by 3.5 -> cosine == 1.0).
            0 => {
                for k in 0..COSINE_DIMS {
                    d[k] = query_raw[k] * 3.5;
                }
            }
            // Exact opposite (scaled by -0.25 -> cosine == -1.0).
            1 => {
                for k in 0..COSINE_DIMS {
                    d[k] = -query_raw[k] * 0.25;
                }
            }
            // Zero vector -> guarded to 0.0 (no NaN/Inf).
            2 => {}
            // Tiny subnormal-scale vector below eps -> guarded to 0.0.
            3 => {
                d[0] = 1e-12;
            }
            // Orthogonal vector via Gram-Schmidt against query_raw.
            4 => {
                for k in 0..COSINE_DIMS {
                    d[k] = rng.next_f32_signed();
                }
                let mut dot_qd = 0.0f32;
                let mut nq = 0.0f32;
                for k in 0..COSINE_DIMS {
                    dot_qd += d[k] * query_raw[k];
                    nq += query_raw[k] * query_raw[k];
                }
                let proj = dot_qd / nq;
                for k in 0..COSINE_DIMS {
                    d[k] -= proj * query_raw[k];
                }
            }
            // Random multimodal embeddings (text, image, video keyframes).
            _ => {
                let scale = 0.05 + rng.next_f32_pos(20.0);
                for x in &mut d {
                    *x = rng.next_f32_signed() * scale;
                }
            }
        }
        raw_docs.push(d);
        packed_docs.extend_from_slice(&pack_embedding_64(&d));
    }

    let mut scores = std::vec![f32::NAN; N];
    let proof = must_ok(
        dispatch_cosine_batch(&query_packed, &packed_docs, &mut scores),
        "cosine batch dispatch succeeds",
    );
    assert_eq!(proof.grid(), Grid::cover(must_ok(u32::try_from(N), "N fits u32"), WORKGROUP_SIZE));

    assert!((scores[0] - 1.0).abs() < 1e-5, "identical scaled vector: {}", scores[0]);
    assert!((scores[1] + 1.0).abs() < 1e-5, "opposite scaled vector: {}", scores[1]);
    assert_eq!(scores[2], 0.0, "zero doc vector guarded");
    assert_eq!(scores[3], 0.0, "tiny norm doc vector guarded");
    assert!(scores[4].abs() < 1e-5, "orthogonal vector: {}", scores[4]);

    let mut max_err = 0.0f64;
    for i in 0..N {
        let want = scalar_cosine_64(&query_raw, &raw_docs[i]);
        let err = (f64::from(scores[i]) - want).abs();
        assert!(
            err < 1e-5,
            "doc {i}: gpu::cpu={} vs scalar={} (err={err})",
            scores[i],
            want
        );
        if err > max_err {
            max_err = err;
        }
    }
    assert!(max_err < 1e-5);

    // Zero query vector must return 0.0 for every document without NaN.
    let zero_query = [Vec4::splat(0.0); COSINE_LANES];
    let mut zero_scores = std::vec![99.0f32; N];
    must_ok(dispatch_cosine_batch(&zero_query, &packed_docs, &mut zero_scores), "zero query ok");
    for (i, &s) in zero_scores.iter().enumerate() {
        assert_eq!(s, 0.0, "zero query doc {i} got {s}");
    }

    // Explicit stack allocator (`blaze_own::Inline`) round-trip!
    let arena = Inline::<2048>::new();
    let storage = Erased::new(&arena);
    let owned_scores = must_ok(
        dispatch_cosine_batch_in(&query_packed, &packed_docs, storage.handle()),
        "inline allocator dispatch succeeds",
    );
    assert_eq!(owned_scores.as_slice(), scores.as_slice());

    // Error cases.
    assert_eq!(
        dispatch_cosine_batch(&query_packed, &packed_docs[..15], &mut scores),
        Err(DispatchError::MisalignedBuffer { buffer: "docs", len: 15, stride: 16 })
    );
    assert_eq!(
        dispatch_cosine_batch(&query_packed, &packed_docs, &mut scores[..10]),
        Err(DispatchError::OutputTooSmall { required: N, actual: 10 })
    );
}

#[test]
fn trigram_bloom_filter_matches_scalar_bitwise_and_has_zero_false_negatives() {
    let corpus: &[&[u8]] = &[
        b"fn cosine_similarity_64(query: &[Vec4; 16], docs: &[Vec4]) -> f32",
        b"Metal Shading Language 2.4 compute kernel with thread_position_in_grid",
        b"Okapi BM25F scoring combines exact term frequency and path prior",
        b"Subtitle 00:01:23.400 --> 00:01:26.100: Welcome to Blaze Compiler Architecture",
        b"PDF Page 14: Vector search with 256-bit trigram Bloom filters over 500k files",
        b"WGSL @compute @workgroup_size(64, 1, 1) var<storage, read_write> scores",
        b"SHORT",
        b"ab",
        b"",
    ];

    // Build 135 documents (spans 3 workgroups = 192 threads) by mixing corpus + synthetic entries.
    const N: usize = 135;
    let mut doc_sigs = std::vec::Vec::with_capacity(N);
    let mut docs_flat = std::vec::Vec::with_capacity(N * 2);
    for i in 0..N {
        let sig = if i < corpus.len() {
            pack_trigram_bloom_256(corpus[i])
        } else {
            let mut buf = std::vec::Vec::new();
            buf.extend_from_slice(corpus[i % corpus.len()]);
            buf.push(b' ');
            buf.push(b'0' + must_ok(u8::try_from(i % 10), "digit fits u8"));
            buf.push(b'a' + must_ok(u8::try_from((i / 10) % 26), "letter fits u8"));
            pack_trigram_bloom_256(&buf)
        };
        doc_sigs.push(sig);
        docs_flat.push(sig[0]);
        docs_flat.push(sig[1]);
    }

    // 8 clauses covering single-term, multi-term conjunctive, uppercase/case-folding,
    // short (<3 bytes) term, and absent term.
    let clause_defs: [&[&[u8]]; 8] = [
        &[b"cosine", b"vec4"],
        &[b"METAL", b"KERNEL"],
        &[b"bm25f", b"prior"],
        &[b"blaze", b"compiler"],
        &[b"trigram", b"bloom", b"500k"],
        &[b"workgroup_size", b"wgsl"],
        &[b"ab"], // < 3 bytes -> zero mask -> matches every doc (zero false negatives!)
        &[b"qwertyuiop_absent_token_xyz"],
    ];

    let mut clause_sigs = [[UVec4::splat(0); 2]; 8];
    let mut clauses_flat = std::vec::Vec::with_capacity(16);
    for (c, terms) in clause_defs.iter().enumerate() {
        let mask = clause_mask_256(terms);
        clause_sigs[c] = mask;
        clauses_flat.push(mask[0]);
        clauses_flat.push(mask[1]);
    }

    let mut matches = std::vec![u32::MAX; N];
    let proof = must_ok(
        dispatch_trigram_filter(&docs_flat, &clauses_flat, &mut matches),
        "bloom dispatch succeeds",
    );
    assert_eq!(proof.grid(), Grid::cover(must_ok(u32::try_from(N), "N fits u32"), WORKGROUP_SIZE));

    // Exact bitwise equality against scalar reference for every document!
    for i in 0..N {
        let mut expected = 0u32;
        for c in 0..8 {
            if bloom_contains_256(doc_sigs[i], clause_sigs[c]) {
                expected |= 1u32 << c;
            }
        }
        assert_eq!(matches[i], expected, "doc {i}: bitmask mismatch");
    }

    // Zero false negatives on ground-truth corpus docs 0..=5:
    for c in 0..6 {
        assert_ne!(
            matches[c] & (1u32 << c),
            0,
            "corpus doc {c} MUST match clause {c} (zero false negatives)"
        );
    }
    // Clause 6 ("ab", < 3 bytes) produces an empty mask and matches every doc.
    for (i, &m) in matches.iter().enumerate() {
        assert_ne!(m & (1u32 << 6), 0, "short-term clause 6 must match doc {i}");
    }
    // Clause 7 (absent token) must reject all corpus docs 0..9.
    for i in 0..corpus.len() {
        assert_eq!(matches[i] & (1u32 << 7), 0, "absent token should reject doc {i}");
    }
    // Cross-selectivity: doc 0 (cosine code) should NOT match clause 3 ("blaze" + "compiler").
    assert_eq!(matches[0] & (1u32 << 3), 0, "unrelated clause rejected");

    // NUL-separated segment packing prevents false cross-boundary trigrams ("fo" + "\0" + "obar").
    let nul_sig = pack_trigram_bloom_256_nul_separated(b"fo\0obar");
    let joined_sig = pack_trigram_bloom_256(b"foobar");
    assert_ne!(nul_sig, joined_sig, "NUL separator must prevent cross-boundary trigram `foo`");
    assert!(bloom_contains_256(nul_sig, clause_mask_256(&[b"oba", b"bar"])));

    // Explicit allocator variant (`blaze_own::testing::heap().alloc()`).
    let heap = blaze_own::testing::heap().alloc();
    let owned = must_ok(
        dispatch_trigram_filter_in(&docs_flat, &clauses_flat, heap),
        "heap allocator bloom dispatch succeeds",
    );
    assert_eq!(owned.as_slice(), matches.as_slice());

    // Error cases: > 8 clauses, misaligned slices.
    let too_many = [UVec4::splat(0); 18]; // 9 clauses
    assert_eq!(
        dispatch_trigram_filter(&docs_flat, &too_many, &mut matches),
        Err(DispatchError::TooManyClauses { got: 9, max: MAX_BLOOM_CLAUSES })
    );
    assert_eq!(
        dispatch_trigram_filter(&docs_flat[..3], &clauses_flat, &mut matches),
        Err(DispatchError::MisalignedBuffer { buffer: "docs", len: 3, stride: 2 })
    );
    assert_eq!(
        dispatch_trigram_filter(&docs_flat, &clauses_flat[..3], &mut matches),
        Err(DispatchError::MisalignedBuffer { buffer: "clauses", len: 3, stride: 2 })
    );
}

#[test]
fn bm25_batch_score_matches_scalar_oracle_within_1e_5() {
    let mut rng = Rng(0xdead_beef);
    let params = pack_bm25_query_params(2.75, 1.15, 1.2, 0.75);

    // 150 docs spans 3 workgroups (192 threads) with 42 tail threads.
    const N: usize = 150;
    let mut stats = std::vec::Vec::with_capacity(N);
    // Edge cases first:
    // 0: zero tf -> exact path_prior
    stats.push(pack_bm25_doc_stats(0.0, 0.0, 1.0, 0.42));
    // 1: tf_exact = 1, doc_len_norm = 1 -> exact BM25 fixed point == idf_exact + path_prior
    stats.push(pack_bm25_doc_stats(1.0, 0.0, 1.0, 0.5));
    // 2: short doc (len_norm = 0.4) vs 3: long doc (len_norm = 2.5) with identical tf
    stats.push(pack_bm25_doc_stats(3.0, 1.0, 0.4, 0.0));
    stats.push(pack_bm25_doc_stats(3.0, 1.0, 2.5, 0.0));
    // 4: degenerate len_norm = 0.0 (clamped to BM25_LEN_NORM_EPS, no NaN/Inf)
    stats.push(pack_bm25_doc_stats(2.0, 0.5, 0.0, 0.1));
    // 5: high tf saturation test
    stats.push(pack_bm25_doc_stats(10_000.0, 0.0, 1.0, 0.0));

    while stats.len() < N {
        let tf_e = if rng.next_u32() % 5 == 0 { 0.0 } else { rng.next_f32_pos(25.0) };
        let tf_p = if rng.next_u32() % 4 == 0 { 0.0 } else { rng.next_f32_pos(15.0) };
        let len_norm = 0.25 + rng.next_f32_pos(3.5);
        let prior = rng.next_f32_signed() * 2.0;
        stats.push(pack_bm25_doc_stats(tf_e, tf_p, len_norm, prior));
    }

    let mut scores = std::vec![f32::NAN; N];
    let proof = must_ok(
        dispatch_bm25_batch(&params, &stats, &mut scores),
        "bm25 dispatch succeeds",
    );
    assert_eq!(proof.grid(), Grid::cover(must_ok(u32::try_from(N), "N fits u32"), WORKGROUP_SIZE));

    assert!((scores[0] - 0.42).abs() < 1e-6, "zero tf keeps path_prior");
    assert!(
        (scores[1] - (2.75 + 0.5)).abs() < 1e-5,
        "BM25 fixed point at tf=1, len_norm=1: {}",
        scores[1]
    );
    assert!(scores[2] > scores[3], "shorter doc must outscore longer doc");
    assert!(scores[4].is_finite(), "clamped len_norm must remain finite");
    // Saturation limit: idf_exact * (k1 + 1) = 2.75 * 2.2 = 6.05
    assert!((scores[5] - 2.75 * 2.2).abs() < 1e-2, "BM25 saturation: {}", scores[5]);

    for i in 0..N {
        let want = scalar_bm25(params, stats[i]);
        let err = (f64::from(scores[i]) - want).abs();
        assert!(
            err < 1e-5,
            "doc {i}: gpu::cpu={} vs scalar={} (err={err})",
            scores[i],
            want
        );
    }

    // k1 = 0.0 with tf = 0.0 must not produce NaN.
    let zero_k1 = pack_bm25_query_params(2.0, 1.0, 0.0, 0.0);
    let mut k1_out = [0.0f32; 1];
    must_ok(
        dispatch_bm25_batch(&zero_k1, &[pack_bm25_doc_stats(0.0, 0.0, 0.0, 1.25)], &mut k1_out),
        "k1=0 ok",
    );
    assert_eq!(k1_out[0], 1.25);

    // Explicit stack allocator round-trip.
    let arena = Inline::<2048>::new();
    let storage = Erased::new(&arena);
    let owned = must_ok(
        dispatch_bm25_batch_in(&params, &stats, storage.handle()),
        "inline bm25 ok",
    );
    assert_eq!(owned.as_slice(), scores.as_slice());
    let used = arena.used();
    drop(owned);
    assert!(arena.used() < used, "dropping the guard releases the scores");
}

#[test]
fn emit_msl_and_wgsl_succeed_for_all_three_kernels() {
    // 1. Combined MSL 2.4 Metal library via zero-heap StackWriter AND explicit allocator.
    let mut all_msl_stack = StackWriter::<16384>::new();
    must_ok(emit_all_msl(&mut all_msl_stack), "combined MSL fits in StackWriter");
    let all_msl = all_msl_stack.as_str();
    assert!(all_msl.contains("#include <metal_stdlib>"));
    assert!(all_msl.contains("using namespace metal;"));
    assert!(all_msl.contains("kernel void cosine_similarity_64("));
    assert!(all_msl.contains("kernel void trigram_bloom_filter("));
    assert!(all_msl.contains("kernel void bm25_batch_score("));
    assert!(all_msl.contains("constant array<float4, 16>& query [[buffer(0)]]"));
    assert!(all_msl.contains("const device float4* docs [[buffer(1)]]"));
    assert!(all_msl.contains("device float* scores [[buffer(2)]]"));
    assert!(all_msl.contains("constant uint* _gpu_sizes [[buffer(3)]]"));
    assert!(all_msl.contains("rsqrt(norm_q_sq)"));
    assert!(all_msl.contains("constant uint4& params [[buffer(0)]]"));
    assert!(all_msl.contains("const device uint4* clauses [[buffer(2)]]"));
    assert!(all_msl.contains("device uint* matches [[buffer(3)]]"));
    assert!(all_msl.contains("constant uint* _gpu_sizes [[buffer(4)]]"));
    assert!(all_msl.contains("constant float4& params [[buffer(0)]]"));
    assert!(all_msl.contains("const device float4* doc_stats [[buffer(1)]]"));

    let heap = blaze_own::testing::heap().alloc();
    let all_msl_owned = must_ok(emit_all_msl_in(heap), "heap MSL emission succeeds");
    assert_eq!(all_msl_owned.as_str(), all_msl);

    // 2. Per-kernel MSL 2.4 and WGSL emission.
    for kernel in KernelId::ALL {
        let name = kernel.entry_desc().name;

        let mut msl_w = StackWriter::<8192>::new();
        must_ok(emit_kernel_msl(kernel, &mut msl_w), "kernel MSL fits");
        let msl = msl_w.as_str();
        assert!(!msl.is_empty());
        assert!(msl.contains("#include <metal_stdlib>"));
        assert!(msl.contains(name), "MSL missing entry name {name}");
        assert!(msl.contains("[[thread_position_in_grid]]"));
        assert!(msl.contains("[[buffer(0)]]"));

        let msl_owned = must_ok(emit_kernel_msl_in(kernel, heap), "heap kernel MSL ok");
        assert_eq!(msl_owned.as_str(), msl);

        let mut wgsl_w = StackWriter::<8192>::new();
        must_ok(emit_kernel_wgsl(kernel, &mut wgsl_w), "kernel WGSL fits");
        let wgsl = wgsl_w.as_str();
        assert!(!wgsl.is_empty());
        assert!(wgsl.contains("@compute @workgroup_size(64, 1, 1)"));
        assert!(wgsl.contains(name), "WGSL missing entry name {name}");
        assert!(wgsl.contains("@builtin(global_invocation_id)"));
        assert!(wgsl.contains("@group(0) @binding(0)"));
        assert!(wgsl.contains("arrayLength(&"));

        let wgsl_owned = must_ok(emit_kernel_wgsl_in(kernel, heap), "heap kernel WGSL ok");
        assert_eq!(wgsl_owned.as_str(), wgsl);
    }

    // Check kernel-specific WGSL details.
    let cos_wgsl = must_ok(emit_kernel_wgsl_in(KernelId::CosineSimilarity64, heap), "cos wgsl");
    assert!(cos_wgsl.as_str().contains("var<uniform> query: array<vec4<f32>, 16>;"));
    assert!(cos_wgsl.as_str().contains("var<storage, read> docs: array<vec4<f32>>;"));
    assert!(cos_wgsl.as_str().contains("var<storage, read_write> scores: array<f32>;"));
    assert!(cos_wgsl.as_str().contains("inverseSqrt(norm_q_sq)"));
    assert!(cos_wgsl.as_str().contains("dot(q, d)"));

    let bloom_wgsl = must_ok(emit_kernel_wgsl_in(KernelId::TrigramBloomFilter, heap), "bloom wgsl");
    assert!(bloom_wgsl.as_str().contains("var<uniform> params: vec4<u32>;"));
    assert!(bloom_wgsl.as_str().contains("var<storage, read> docs: array<vec4<u32>>;"));
    assert!(bloom_wgsl.as_str().contains("var<storage, read> clauses: array<vec4<u32>>;"));
    assert!(bloom_wgsl.as_str().contains("var<storage, read_write> matches: array<u32>;"));

    let bm25_wgsl = must_ok(emit_kernel_wgsl_in(KernelId::Bm25BatchScore, heap), "bm25 wgsl");
    assert!(bm25_wgsl.as_str().contains("var<uniform> params: vec4<f32>;"));
    assert!(bm25_wgsl.as_str().contains("var<storage, read> doc_stats: array<vec4<f32>>;"));
    assert!(bm25_wgsl.as_str().contains("var<storage, read_write> scores: array<f32>;"));
}

#[test]
fn check_launch_enforces_workgroup_and_padded_bounds() {
    let aligned_grid = Grid::cover(128, WORKGROUP_SIZE);
    let proof = must_ok(
        check_launch(&cosine_similarity_64::ENTRY, aligned_grid, 128),
        "workgroup-aligned launch passes check_launch",
    );
    assert_eq!(proof.output_len(), 128);

    // Wrong workgroup size is rejected.
    assert_eq!(
        check_launch(
            &bm25_batch_score::ENTRY,
            Grid::new(uvec3(1, 1, 1), uvec3(32, 1, 1)),
            64,
        ),
        Err(LaunchError::WorkgroupMismatch { expected: [64, 1, 1], got: [32, 1, 1] })
    );

    // Unpadded output buffer for Grid::cover(10, 64) triggers OutputTooSmall in raw check_launch
    // (64 threads launched > 10 elements). A covered launch uses the actual buffer length.
    let tail_grid = Grid::cover(10, WORKGROUP_SIZE);
    assert_eq!(
        check_launch(&trigram_bloom_filter::ENTRY, tail_grid, 10),
        Err(LaunchError::OutputTooSmall { required: 64, actual: 10 })
    );

    let mut scores = [9.0; 3];
    let params = pack_bm25_query_params(1.0, 1.0, -2.0, 0.0);
    let stats = [pack_bm25_doc_stats(2.0, 2.0, 1.0, 0.25)];
    let proof = must_ok(dispatch_bm25_batch(&params, &stats, &mut scores), "tail-guarded batch");
    assert!(proof.is_tail_guarded());
    assert_eq!(proof.item_count(), 1);
    assert_eq!(proof.output_len(), scores.len());
    assert_eq!(scores, [0.25, 9.0, 9.0]);

    // Empty batch (0 docs) dispatches 0 groups cleanly.
    let mut empty_scores: [f32; 0] = [];
    let empty_proof = must_ok(
        dispatch_bm25_batch(&vec4(1.0, 0.5, 1.2, 0.0), &[], &mut empty_scores),
        "empty batch succeeds",
    );
    assert_eq!(empty_proof.grid().groups.x, 0);
    let mut empty_matches: [u32; 0] = [];
    must_ok(
        dispatch_trigram_filter(&[], &[uvec4(0, 0, 0, 0), uvec4(0, 0, 0, 0)], &mut empty_matches),
        "empty bloom batch succeeds",
    );

    let tiny = Inline::<1>::new();
    let storage = Erased::new(&tiny);
    let empty = must_ok(dispatch_trigram_filter_in(&[], &[], storage.handle()), "empty output");
    assert!(empty.is_empty());
    assert!(matches!(
        dispatch_bm25_batch_in(&params, &stats, storage.handle()),
        Err(DispatchError::Alloc(_))
    ));
}

#[test]
fn shader_allocations_report_failure() {
    let tiny = Inline::<16>::new();
    assert!(emit_all_msl_in(&tiny).is_err());
    for kernel in KernelId::ALL {
        assert!(emit_kernel_msl_in(kernel, &tiny).is_err());
        assert!(emit_kernel_wgsl_in(kernel, &tiny).is_err());
    }
}
