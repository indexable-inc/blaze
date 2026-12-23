//! The effect graph shared by lowering, analysis and emission.

use alloc::{collections::{BTreeMap, BTreeSet}, string::String, vec::Vec};

use crate::catalog::EffectKind;

/// A basic block identifier in [`SmCfg`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BlockId(pub usize);

/// One pure statement executed synchronously before a block's terminator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PureStmt {
    pub code: String,
    pub defined_var: Option<String>,
    pub is_mut: bool,
    pub var_type: Option<String>,
}

/// How the original code handled the `Result` of an effectful expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnwrapMode {
    Raw,
    TryPropagate,
    UnwrapOrPanic,
    UnwrapOrDefault,
}

/// One external effect requested at a suspension point.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectCall {
    pub kind: EffectKind,
    pub args: Vec<String>,
    pub raw_expr: String,
    pub line: usize,
}

/// What a basic block ends with.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Terminator {
    /// Suspend execution, emit an [`EffectCall`], and resume in `resume` once the matching
    /// completion event arrives.
    Suspend {
        suspend_index: usize,
        effect: EffectCall,
        bind: Option<String>,
        bind_mut: bool,
        bind_type: Option<String>,
        unwrap_mode: UnwrapMode,
        resume: BlockId,
    },
    /// Branch synchronously on `cond` (including `let pat = expr`).
    Branch { cond: String, then_bb: BlockId, else_bb: BlockId },
    /// Multi-way match on `scrutinee`.
    Match { scrutinee: String, arms: Vec<(String, BlockId)> },
    /// Unconditional jump (loop back-edge or `if`/`match` join).
    Goto(BlockId),
    /// Return from the state machine (`State::Done`).
    Return(String),
    /// Open / unterminated block while building the CFG (never a sentinel `Return("()")`!).
    Open,
}

/// One basic block in the lowered effect CFG.
#[derive(Debug, Clone)]
pub struct BasicBlock {
    pub id: BlockId,
    pub stmts: Vec<PureStmt>,
    pub term: Terminator,
}

/// Lowered effect CFG for a single Rust function.
#[derive(Debug, Clone)]
pub struct SmCfg {
    pub fn_name: String,
    pub pascal_name: String,
    pub is_pub: bool,
    pub is_async: bool,
    pub params: Vec<(String, String)>,
    pub return_type: String,
    pub returns_result: bool,
    pub entry: BlockId,
    pub blocks: Vec<BasicBlock>,
    pub local_types: BTreeMap<String, String>,
    pub mut_vars: BTreeSet<String>,
    pub suspend_count: usize,
}
