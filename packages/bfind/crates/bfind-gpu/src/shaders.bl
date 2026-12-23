//! Structured [`gpu::emit`] Shader IR → **MSL 2.4** and **WGSL** emission for all three
//! `bfind-gpu` compute kernels.
//!
//! Every shader is driven directly by the macro-generated [`gpu::EntryDesc`] constants
//! (`cosine_similarity_64::ENTRY`, `trigram_bloom_filter::ENTRY`, `bm25_batch_score::ENTRY`) so
//! Metal `[[buffer(N)]]` and WGSL `@group(0) @binding(N)` slots are guaranteed to match the Rust
//! kernel signatures.

use core::alloc::Allocator;
use core::fmt::{self, Write};

use blaze_own::{AllocFailure, String};
use gpu::emit::{IrBinOp, IrEntry, IrExpr, IrStmt, IrTy, ShaderModule, emit_msl, emit_wgsl};

use crate::bloom::MAX_BLOOM_CLAUSES;
use crate::kernels::{
    BM25_LEN_NORM_EPS, COSINE_NORM_SQ_EPS, bm25_batch_score, cosine_similarity_64,
    trigram_bloom_filter,
};

/// Identifies one of the three `bfind-gpu` compute kernels for shader emission.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum KernelId {
    CosineSimilarity64,
    TrigramBloomFilter,
    Bm25BatchScore,
}

impl KernelId {
    /// All three kernels in registration order.
    pub const ALL: [Self; 3] = [
        Self::CosineSimilarity64,
        Self::TrigramBloomFilter,
        Self::Bm25BatchScore,
    ];

    /// The macro-generated [`gpu::EntryDesc`] for this kernel.
    #[inline]
    pub const fn entry_desc(self) -> &'static gpu::EntryDesc {
        match self {
            Self::CosineSimilarity64 => &cosine_similarity_64::ENTRY,
            Self::TrigramBloomFilter => &trigram_bloom_filter::ENTRY,
            Self::Bm25BatchScore => &bm25_batch_score::ENTRY,
        }
    }
}

#[derive(Copy, Clone)]
enum TargetLang {
    Msl,
    Wgsl,
}

static VEC4_TY: IrTy = IrTy::Vec4;

const COSINE_PARAM_TYPES: [IrTy; 4] = [
    IrTy::Void,                  // t: Thread
    IrTy::Array(&VEC4_TY, 16),   // query: &[Vec4; 16]
    IrTy::Vec4,                  // docs: &[Vec4]
    IrTy::F32,                   // scores: &RawOut<f32>
];

const BLOOM_PARAM_TYPES: [IrTy; 5] = [
    IrTy::Void,  // t: Thread
    IrTy::UVec4, // params: &UVec4
    IrTy::UVec4, // docs: &[UVec4]
    IrTy::UVec4, // clauses: &[UVec4]
    IrTy::U32,   // matches: &RawOut<u32>
];

const BM25_PARAM_TYPES: [IrTy; 4] = [
    IrTy::Void, // t: Thread
    IrTy::Vec4, // params: &Vec4
    IrTy::Vec4, // doc_stats: &[Vec4]
    IrTy::F32,  // scores: &RawOut<f32>
];

fn with_cosine_entry<R>(f: impl FnOnce(&IrEntry<'_>) -> R) -> R {
    let tid = IrExpr::ThreadGlobal("t");
    let doc_idx_init = IrExpr::Field(&tid, "x");
    let doc_idx = IrExpr::Var("doc_idx");
    let out_len = IrExpr::Var("out_len");
    let doc_count = IrExpr::Var("doc_count");

    let docs_len = IrExpr::BufferLen("docs");
    let doc_count_init = IrExpr::Binary(IrBinOp::Div, &docs_len, &IrExpr::LitU32(16));

    let oob_out = IrExpr::Binary(IrBinOp::Ge, &doc_idx, &out_len);
    let oob_docs = IrExpr::Binary(IrBinOp::Ge, &doc_idx, &doc_count);
    let oob_cond = IrExpr::Binary(IrBinOp::Or, &oob_out, &oob_docs);
    let early_ret = [IrStmt::Return(None)];

    let base_init = IrExpr::Binary(IrBinOp::Mul, &doc_idx, &IrExpr::LitU32(16));
    let base = IrExpr::Var("base");
    let lane = IrExpr::Var("lane");
    let query = IrExpr::Var("query");
    let docs = IrExpr::Var("docs");
    let scores = IrExpr::Var("scores");

    let doc_slot = IrExpr::Binary(IrBinOp::Add, &base, &lane);
    let q_init = IrExpr::Index(&query, &lane);
    let d_init = IrExpr::Index(&docs, &doc_slot);
    let q = IrExpr::Var("q");
    let d = IrExpr::Var("d");

    let dot_qd = IrExpr::Var("dot_qd");
    let norm_q_sq = IrExpr::Var("norm_q_sq");
    let norm_d_sq = IrExpr::Var("norm_d_sq");

    let qd = [q, d];
    let qq = [q, q];
    let dd = [d, d];
    let dot_qd_call = IrExpr::Call("dot", &qd);
    let dot_qq_call = IrExpr::Call("dot", &qq);
    let dot_dd_call = IrExpr::Call("dot", &dd);

    let loop_body = [
        IrStmt::Let { name: "q", ty: Some(IrTy::Vec4), mutable: false, init: q_init },
        IrStmt::Let { name: "d", ty: Some(IrTy::Vec4), mutable: false, init: d_init },
        IrStmt::Assign {
            target: dot_qd,
            value: IrExpr::Binary(IrBinOp::Add, &dot_qd, &dot_qd_call),
        },
        IrStmt::Assign {
            target: norm_q_sq,
            value: IrExpr::Binary(IrBinOp::Add, &norm_q_sq, &dot_qq_call),
        },
        IrStmt::Assign {
            target: norm_d_sq,
            value: IrExpr::Binary(IrBinOp::Add, &norm_d_sq, &dot_dd_call),
        },
    ];

    let eps = IrExpr::LitF32(COSINE_NORM_SQ_EPS);
    let q_ok = IrExpr::Binary(IrBinOp::Gt, &norm_q_sq, &eps);
    let d_ok = IrExpr::Binary(IrBinOp::Gt, &norm_d_sq, &eps);
    let both_ok = IrExpr::Binary(IrBinOp::And, &q_ok, &d_ok);

    let inv_q = IrExpr::Call("rsqrt", core::slice::from_ref(&norm_q_sq));
    let inv_d = IrExpr::Call("rsqrt", core::slice::from_ref(&norm_d_sq));
    let scaled_q = IrExpr::Binary(IrBinOp::Mul, &dot_qd, &inv_q);
    let cosine_val = IrExpr::Binary(IrBinOp::Mul, &scaled_q, &inv_d);

    let out_elem = IrExpr::Index(&scores, &doc_idx);
    let write_score = [IrStmt::Assign { target: out_elem, value: cosine_val }];
    let write_zero = [IrStmt::Assign { target: out_elem, value: IrExpr::LitF32(0.0) }];

    let body = [
        IrStmt::Let { name: "doc_idx", ty: Some(IrTy::U32), mutable: false, init: doc_idx_init },
        IrStmt::Let {
            name: "out_len",
            ty: Some(IrTy::U32),
            mutable: false,
            init: IrExpr::BufferLen("scores"),
        },
        IrStmt::Let {
            name: "doc_count",
            ty: Some(IrTy::U32),
            mutable: false,
            init: doc_count_init,
        },
        IrStmt::If { cond: oob_cond, then_body: &early_ret, else_body: &[] },
        IrStmt::Let { name: "base", ty: Some(IrTy::U32), mutable: false, init: base_init },
        IrStmt::Let { name: "dot_qd", ty: Some(IrTy::F32), mutable: true, init: IrExpr::LitF32(0.0) },
        IrStmt::Let {
            name: "norm_q_sq",
            ty: Some(IrTy::F32),
            mutable: true,
            init: IrExpr::LitF32(0.0),
        },
        IrStmt::Let {
            name: "norm_d_sq",
            ty: Some(IrTy::F32),
            mutable: true,
            init: IrExpr::LitF32(0.0),
        },
        IrStmt::ForRange {
            var: "lane",
            start: IrExpr::LitU32(0),
            end: IrExpr::LitU32(16),
            body: &loop_body,
        },
        IrStmt::If { cond: both_ok, then_body: &write_score, else_body: &write_zero },
    ];

    let entry = IrEntry {
        desc: &cosine_similarity_64::ENTRY,
        param_types: &COSINE_PARAM_TYPES,
        body: &body,
    };
    f(&entry)
}

fn with_bloom_entry<R>(f: impl FnOnce(&IrEntry<'_>) -> R) -> R {
    let tid = IrExpr::ThreadGlobal("t");
    let doc_idx_init = IrExpr::Field(&tid, "x");
    let doc_idx = IrExpr::Var("doc_idx");

    let params = IrExpr::Var("params");
    let docs = IrExpr::Var("docs");
    let clauses = IrExpr::Var("clauses");
    let matches = IrExpr::Var("matches");

    let out_len = IrExpr::Var("out_len");
    let doc_cap = IrExpr::Var("doc_cap");
    let doc_limit = IrExpr::Var("doc_limit");

    let docs_len = IrExpr::BufferLen("docs");
    let doc_cap_init = IrExpr::Binary(IrBinOp::Div, &docs_len, &IrExpr::LitU32(2));
    let doc_bounds = [out_len, doc_cap];
    let min_out_doc = IrExpr::Call("min", &doc_bounds);
    let param_docs = IrExpr::Field(&params, "y");
    let doc_limits = [param_docs, min_out_doc];
    let doc_limit_init = IrExpr::Call("min", &doc_limits);

    let oob_cond = IrExpr::Binary(IrBinOp::Ge, &doc_idx, &doc_limit);
    let early_ret = [IrStmt::Return(None)];

    let clauses_len = IrExpr::BufferLen("clauses");
    let clause_cap_init = IrExpr::Binary(IrBinOp::Div, &clauses_len, &IrExpr::LitU32(2));
    let clause_cap = IrExpr::Var("clause_cap");
    let clause_bounds = [IrExpr::LitU32(MAX_BLOOM_CLAUSES), clause_cap];
    let max_clauses = IrExpr::Call("min", &clause_bounds);
    let param_clauses = IrExpr::Field(&params, "x");
    let clause_limits = [param_clauses, max_clauses];
    let clause_count_init = IrExpr::Call("min", &clause_limits);
    let clause_count = IrExpr::Var("clause_count");

    let d_base_init = IrExpr::Binary(IrBinOp::Mul, &doc_idx, &IrExpr::LitU32(2));
    let d_base = IrExpr::Var("d_base");
    let d_base_p1 = IrExpr::Binary(IrBinOp::Add, &d_base, &IrExpr::LitU32(1));
    let d0_init = IrExpr::Index(&docs, &d_base);
    let d1_init = IrExpr::Index(&docs, &d_base_p1);
    let d0 = IrExpr::Var("d0");
    let d1 = IrExpr::Var("d1");

    let hit_mask = IrExpr::Var("hit_mask");
    let c = IrExpr::Var("c");
    let c_base_init = IrExpr::Binary(IrBinOp::Mul, &c, &IrExpr::LitU32(2));
    let c_base = IrExpr::Var("c_base");
    let c_base_p1 = IrExpr::Binary(IrBinOp::Add, &c_base, &IrExpr::LitU32(1));
    let m0_init = IrExpr::Index(&clauses, &c_base);
    let m1_init = IrExpr::Index(&clauses, &c_base_p1);
    let m0 = IrExpr::Var("m0");
    let m1 = IrExpr::Var("m1");

    let d0_and_m0 = IrExpr::Binary(IrBinOp::BitAnd, &d0, &m0);
    let d1_and_m1 = IrExpr::Binary(IrBinOp::BitAnd, &d1, &m1);
    let miss0_init = IrExpr::Binary(IrBinOp::BitXor, &m0, &d0_and_m0);
    let miss1_init = IrExpr::Binary(IrBinOp::BitXor, &m1, &d1_and_m1);
    let miss0 = IrExpr::Var("miss0");
    let miss1 = IrExpr::Var("miss1");
    let miss_init = IrExpr::Binary(IrBinOp::BitOr, &miss0, &miss1);
    let miss = IrExpr::Var("miss");

    let mx = IrExpr::Field(&miss, "x");
    let my = IrExpr::Field(&miss, "y");
    let mz = IrExpr::Field(&miss, "z");
    let mw = IrExpr::Field(&miss, "w");
    let mxy = IrExpr::Binary(IrBinOp::BitOr, &mx, &my);
    let mzw = IrExpr::Binary(IrBinOp::BitOr, &mz, &mw);
    let any_miss_init = IrExpr::Binary(IrBinOp::BitOr, &mxy, &mzw);
    let any_miss = IrExpr::Var("any_miss");

    let matched_cond = IrExpr::Binary(IrBinOp::Eq, &any_miss, &IrExpr::LitU32(0));
    let bit_for_c = IrExpr::Binary(IrBinOp::Shl, &IrExpr::LitU32(1), &c);
    let updated_mask = IrExpr::Binary(IrBinOp::BitOr, &hit_mask, &bit_for_c);
    let set_bit_stmt = [IrStmt::Assign { target: hit_mask, value: updated_mask }];

    let loop_body = [
        IrStmt::Let { name: "c_base", ty: Some(IrTy::U32), mutable: false, init: c_base_init },
        IrStmt::Let { name: "m0", ty: Some(IrTy::UVec4), mutable: false, init: m0_init },
        IrStmt::Let { name: "m1", ty: Some(IrTy::UVec4), mutable: false, init: m1_init },
        IrStmt::Let { name: "miss0", ty: Some(IrTy::UVec4), mutable: false, init: miss0_init },
        IrStmt::Let { name: "miss1", ty: Some(IrTy::UVec4), mutable: false, init: miss1_init },
        IrStmt::Let { name: "miss", ty: Some(IrTy::UVec4), mutable: false, init: miss_init },
        IrStmt::Let { name: "any_miss", ty: Some(IrTy::U32), mutable: false, init: any_miss_init },
        IrStmt::If { cond: matched_cond, then_body: &set_bit_stmt, else_body: &[] },
    ];

    let out_elem = IrExpr::Index(&matches, &doc_idx);
    let body = [
        IrStmt::Let { name: "doc_idx", ty: Some(IrTy::U32), mutable: false, init: doc_idx_init },
        IrStmt::Let {
            name: "out_len",
            ty: Some(IrTy::U32),
            mutable: false,
            init: IrExpr::BufferLen("matches"),
        },
        IrStmt::Let { name: "doc_cap", ty: Some(IrTy::U32), mutable: false, init: doc_cap_init },
        IrStmt::Let {
            name: "doc_limit",
            ty: Some(IrTy::U32),
            mutable: false,
            init: doc_limit_init,
        },
        IrStmt::If { cond: oob_cond, then_body: &early_ret, else_body: &[] },
        IrStmt::Let {
            name: "clause_cap",
            ty: Some(IrTy::U32),
            mutable: false,
            init: clause_cap_init,
        },
        IrStmt::Let {
            name: "clause_count",
            ty: Some(IrTy::U32),
            mutable: false,
            init: clause_count_init,
        },
        IrStmt::Let { name: "d_base", ty: Some(IrTy::U32), mutable: false, init: d_base_init },
        IrStmt::Let { name: "d0", ty: Some(IrTy::UVec4), mutable: false, init: d0_init },
        IrStmt::Let { name: "d1", ty: Some(IrTy::UVec4), mutable: false, init: d1_init },
        IrStmt::Let { name: "hit_mask", ty: Some(IrTy::U32), mutable: true, init: IrExpr::LitU32(0) },
        IrStmt::ForRange {
            var: "c",
            start: IrExpr::LitU32(0),
            end: clause_count,
            body: &loop_body,
        },
        IrStmt::Assign { target: out_elem, value: hit_mask },
    ];

    let entry = IrEntry {
        desc: &trigram_bloom_filter::ENTRY,
        param_types: &BLOOM_PARAM_TYPES,
        body: &body,
    };
    f(&entry)
}

fn with_bm25_entry<R>(f: impl FnOnce(&IrEntry<'_>) -> R) -> R {
    let tid = IrExpr::ThreadGlobal("t");
    let doc_idx_init = IrExpr::Field(&tid, "x");
    let doc_idx = IrExpr::Var("doc_idx");

    let params = IrExpr::Var("params");
    let doc_stats = IrExpr::Var("doc_stats");
    let scores = IrExpr::Var("scores");

    let scores_len = IrExpr::BufferLen("scores");
    let stats_len = IrExpr::BufferLen("doc_stats");
    let bounds = [scores_len, stats_len];
    let limit_init = IrExpr::Call("min", &bounds);
    let limit = IrExpr::Var("limit");
    let oob_cond = IrExpr::Binary(IrBinOp::Ge, &doc_idx, &limit);
    let early_ret = [IrStmt::Return(None)];

    let s_init = IrExpr::Index(&doc_stats, &doc_idx);
    let s = IrExpr::Var("s");
    let tf_exact_init = IrExpr::Field(&s, "x");
    let tf_prefix_init = IrExpr::Field(&s, "y");
    let s_z = IrExpr::Field(&s, "z");
    let norm_args = [s_z, IrExpr::LitF32(BM25_LEN_NORM_EPS)];
    let len_norm_init = IrExpr::Call("max", &norm_args);
    let path_prior_init = IrExpr::Field(&s, "w");

    let idf_exact_init = IrExpr::Field(&params, "x");
    let idf_prefix_init = IrExpr::Field(&params, "y");
    let k1_init = IrExpr::Field(&params, "z");

    let tf_exact = IrExpr::Var("tf_exact");
    let tf_prefix = IrExpr::Var("tf_prefix");
    let len_norm = IrExpr::Var("len_norm");
    let path_prior = IrExpr::Var("path_prior");
    let idf_exact = IrExpr::Var("idf_exact");
    let idf_prefix = IrExpr::Var("idf_prefix");
    let k1 = IrExpr::Var("k1");
    let k1_plus_1_init = IrExpr::Binary(IrBinOp::Add, &k1, &IrExpr::LitF32(1.0));
    let k1_plus_1 = IrExpr::Var("k1_plus_1");
    let k1_norm_init = IrExpr::Binary(IrBinOp::Mul, &k1, &len_norm);
    let k1_norm = IrExpr::Var("k1_norm");
    let score = IrExpr::Var("score");

    let exact_positive = IrExpr::Binary(IrBinOp::Gt, &tf_exact, &IrExpr::LitF32(0.0));
    let exact_tf_k = IrExpr::Binary(IrBinOp::Mul, &tf_exact, &k1_plus_1);
    let exact_num = IrExpr::Binary(IrBinOp::Mul, &idf_exact, &exact_tf_k);
    let exact_den = IrExpr::Binary(IrBinOp::Add, &tf_exact, &k1_norm);
    let exact_nonzero = IrExpr::Binary(IrBinOp::Ne, &exact_den, &IrExpr::LitF32(0.0));
    let exact_cond = IrExpr::Binary(IrBinOp::And, &exact_positive, &exact_nonzero);
    let exact_term = IrExpr::Binary(IrBinOp::Div, &exact_num, &exact_den);
    let add_exact = [IrStmt::Assign {
        target: score,
        value: IrExpr::Binary(IrBinOp::Add, &score, &exact_term),
    }];

    let prefix_positive = IrExpr::Binary(IrBinOp::Gt, &tf_prefix, &IrExpr::LitF32(0.0));
    let prefix_tf_k = IrExpr::Binary(IrBinOp::Mul, &tf_prefix, &k1_plus_1);
    let prefix_num = IrExpr::Binary(IrBinOp::Mul, &idf_prefix, &prefix_tf_k);
    let prefix_den = IrExpr::Binary(IrBinOp::Add, &tf_prefix, &k1_norm);
    let prefix_nonzero = IrExpr::Binary(IrBinOp::Ne, &prefix_den, &IrExpr::LitF32(0.0));
    let prefix_cond = IrExpr::Binary(IrBinOp::And, &prefix_positive, &prefix_nonzero);
    let prefix_term = IrExpr::Binary(IrBinOp::Div, &prefix_num, &prefix_den);
    let add_prefix = [IrStmt::Assign {
        target: score,
        value: IrExpr::Binary(IrBinOp::Add, &score, &prefix_term),
    }];

    let out_elem = IrExpr::Index(&scores, &doc_idx);

    let body = [
        IrStmt::Let { name: "doc_idx", ty: Some(IrTy::U32), mutable: false, init: doc_idx_init },
        IrStmt::Let { name: "limit", ty: Some(IrTy::U32), mutable: false, init: limit_init },
        IrStmt::If { cond: oob_cond, then_body: &early_ret, else_body: &[] },
        IrStmt::Let { name: "s", ty: Some(IrTy::Vec4), mutable: false, init: s_init },
        IrStmt::Let { name: "tf_exact", ty: Some(IrTy::F32), mutable: false, init: tf_exact_init },
        IrStmt::Let {
            name: "tf_prefix",
            ty: Some(IrTy::F32),
            mutable: false,
            init: tf_prefix_init,
        },
        IrStmt::Let { name: "len_norm", ty: Some(IrTy::F32), mutable: false, init: len_norm_init },
        IrStmt::Let {
            name: "path_prior",
            ty: Some(IrTy::F32),
            mutable: false,
            init: path_prior_init,
        },
        IrStmt::Let {
            name: "idf_exact",
            ty: Some(IrTy::F32),
            mutable: false,
            init: idf_exact_init,
        },
        IrStmt::Let {
            name: "idf_prefix",
            ty: Some(IrTy::F32),
            mutable: false,
            init: idf_prefix_init,
        },
        IrStmt::Let { name: "k1", ty: Some(IrTy::F32), mutable: false, init: k1_init },
        IrStmt::Let {
            name: "k1_plus_1",
            ty: Some(IrTy::F32),
            mutable: false,
            init: k1_plus_1_init,
        },
        IrStmt::Let { name: "k1_norm", ty: Some(IrTy::F32), mutable: false, init: k1_norm_init },
        IrStmt::Let { name: "score", ty: Some(IrTy::F32), mutable: true, init: path_prior },
        IrStmt::If { cond: exact_cond, then_body: &add_exact, else_body: &[] },
        IrStmt::If { cond: prefix_cond, then_body: &add_prefix, else_body: &[] },
        IrStmt::Assign { target: out_elem, value: score },
    ];

    let entry = IrEntry {
        desc: &bm25_batch_score::ENTRY,
        param_types: &BM25_PARAM_TYPES,
        body: &body,
    };
    f(&entry)
}

fn emit_single(kernel: KernelId, lang: TargetLang, out: &mut dyn Write) -> fmt::Result {
    let emit_entry = |entry: &IrEntry<'_>| {
        let entries = [*entry];
        let module = ShaderModule { structs: &[], helpers: &[], entries: &entries };
        match lang {
            TargetLang::Msl => emit_msl(&module, out),
            TargetLang::Wgsl => emit_wgsl(&module, out),
        }
    };
    match kernel {
        KernelId::CosineSimilarity64 => with_cosine_entry(emit_entry),
        KernelId::TrigramBloomFilter => with_bloom_entry(emit_entry),
        KernelId::Bm25BatchScore => with_bm25_entry(emit_entry),
    }
}

/// Emits **Metal Shading Language (MSL 2.4)** for `kernel` into `out` (zero heap allocations).
pub fn emit_kernel_msl(kernel: KernelId, out: &mut dyn Write) -> fmt::Result {
    emit_single(kernel, TargetLang::Msl, out)
}

/// Emits **WGSL** for `kernel` into `out` (zero heap allocations).
///
/// Note: each compute kernel is emitted as its own WGSL module so `@group(0) @binding(N)` and
/// global storage variable names (`docs`, `scores`, `_gpu_sizes`) never collide across kernels.
pub fn emit_kernel_wgsl(kernel: KernelId, out: &mut dyn Write) -> fmt::Result {
    emit_single(kernel, TargetLang::Wgsl, out)
}

/// Emits all three compute kernels into a single combined **MSL 2.4** Metal library source.
pub fn emit_all_msl(out: &mut dyn Write) -> fmt::Result {
    with_cosine_entry(|cos_e| {
        with_bloom_entry(|bloom_e| {
            with_bm25_entry(|bm25_e| {
                let entries = [*cos_e, *bloom_e, *bm25_e];
                let module = ShaderModule { structs: &[], helpers: &[], entries: &entries };
                emit_msl(&module, out)
            })
        })
    })
}

/// Failure while rendering an owned shader.
#[derive(Debug)]
pub enum ShaderError {
    Allocation(AllocFailure),
    Format(fmt::Error),
}

impl fmt::Display for ShaderError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Allocation(err) => write!(f, "allocating shader text: {err}"),
            Self::Format(err) => write!(f, "formatting shader text: {err}"),
        }
    }
}

struct ShaderText<A: Allocator> {
    source: String<A>,
    failure: Option<AllocFailure>,
}

impl<A: Allocator> Write for ShaderText<A> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        if self.failure.is_some() {
            return Err(fmt::Error);
        }
        self.source.try_push_str(text).map_err(|err| {
            self.failure = Some(err);
            fmt::Error
        })
    }
}

fn emit_owned<A: Allocator>(
    alloc: A,
    emit: impl FnOnce(&mut dyn Write) -> fmt::Result,
) -> Result<String<A>, ShaderError> {
    let mut out = ShaderText { source: String::new_in(alloc), failure: None };
    let result = emit(&mut out);
    match out.failure {
        Some(err) => Err(ShaderError::Allocation(err)),
        None => result.map(|()| out.source).map_err(ShaderError::Format),
    }
}

/// Emits **MSL 2.4** for `kernel` into an explicitly-allocated [`blaze_own::String`].
pub fn emit_kernel_msl_in<A: Allocator>(kernel: KernelId, alloc: A) -> Result<String<A>, ShaderError> {
    emit_owned(alloc, |out| emit_kernel_msl(kernel, out))
}

/// Emits **WGSL** for `kernel` into an explicitly-allocated [`blaze_own::String`].
pub fn emit_kernel_wgsl_in<A: Allocator>(kernel: KernelId, alloc: A) -> Result<String<A>, ShaderError> {
    emit_owned(alloc, |out| emit_kernel_wgsl(kernel, out))
}

/// Emits the combined 3-kernel **MSL 2.4** library into an explicitly-allocated [`blaze_own::String`].
pub fn emit_all_msl_in<A: Allocator>(alloc: A) -> Result<String<A>, ShaderError> {
    emit_owned(alloc, emit_all_msl)
}

#[test]
fn shader_emission_preserves_allocator_refusal() {
    let alloc = blaze_own::testing::FailAt::at(blaze_own::testing::heap().alloc(), 0);
    assert!(matches!(
        emit_all_msl_in(alloc),
        Err(ShaderError::Allocation(AllocFailure::Refused { .. }))
    ));
}
