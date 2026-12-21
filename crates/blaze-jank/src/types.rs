//! Boundaries between the short-lived parse, persistent index and feedback log.

use crate::features::{EMBED_DIM, MOTIF_DIM, SKETCH_DIM};
use std::collections::{BTreeMap, BTreeSet};

pub type Names = BTreeSet<String>;

#[derive(Default)]
pub struct Parsed {
    pub krate: String,
    pub path: String,
    pub functions: Vec<Function>,
    pub structs: BTreeMap<String, Fields>,
    pub enums: BTreeMap<String, Names>,
    pub traits: Names,
    pub magics: BTreeMap<String, String>,
}

#[derive(Default)]
pub struct Fields {
    pub bools: Names,
    pub locks: Names,
    pub allocs: Names,
}

pub struct Function {
    pub name: String,
    pub module: String,
    pub impl_target: Option<String>,
    pub trait_name: Option<String>,
    pub start: usize,
    pub end: usize,
    pub line_start: usize,
    pub line_end: usize,
    pub public: bool,
    pub is_unsafe: bool,
    pub is_async: bool,
    pub test: bool,
    pub code: String,
    pub params: Names,
    pub allocs: Names,
    pub locks: Names,
    pub reads: Names,
    pub writes: Names,
    pub resets: Names,
    pub unreset_exits: Names,
    pub bool_assignments: Names,
    pub matches: Names,
    pub calls: Names,
    pub identifiers: Names,
    pub subtrees: Vec<(u64, u64)>,
    pub counts: [u32; MOTIF_DIM],
    pub sketch: [f32; SKETCH_DIM],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SliceKind {
    Fn,
    CoupledBundle,
}

#[derive(Clone)]
pub struct Slice {
    pub id: String,
    pub kind: SliceKind,
    pub krate: String,
    pub path: String,
    pub module: String,
    pub name: String,
    pub line_start: usize,
    pub line_end: usize,
    /// Byte offset relative to the payload after the code.bin header.
    pub code_offset: u64,
    pub code_len: u32,
    pub code_lines: u32,
    pub members: Vec<String>,
    pub counts: [u32; MOTIF_DIM],
    pub vector: [f32; EMBED_DIM],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DirEdgeKind {
    Call,
    WritesToRead,
    OwnsField,
    MatchesEnum,
    NearClone,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct DirEdge {
    pub src: usize,
    pub dst: usize,
    pub kind: DirEdgeKind,
    pub weight: f32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvariantSig {
    pub writes_flag: bool,
    pub resets_on_err: bool,
    pub holds_lock: bool,
    pub exhaustive_enum_arms: bool,
}

impl InvariantSig {
    // Shared by the index format and the sheaf discrepancy masks.
    pub fn bits(self) -> u8 {
        u8::from(self.writes_flag)
            | (u8::from(self.resets_on_err) << 1)
            | (u8::from(self.holds_lock) << 2)
            | (u8::from(self.exhaustive_enum_arms) << 3)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum SheafDomainKind {
    Field,
    Enum,
    NearClone,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SheafMember {
    pub slice: usize,
    pub sig: InvariantSig,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SheafDomain {
    pub kind: SheafDomainKind,
    pub label: String,
    pub members: Vec<SheafMember>,
}

#[derive(Default)]
pub struct Index {
    pub code_digest: u64,
    pub code_bytes_len: u64,
    pub slices: Vec<Slice>,
    pub dir_edges: Vec<DirEdge>,
    pub sheaf_domains: Vec<SheafDomain>,
    pub edges: Vec<(usize, usize, String)>,
    pub seams: Vec<(usize, usize)>,
}

#[derive(Clone)]
pub struct Rating {
    pub id: String,
    pub bug: bool,
    pub class: String,
    pub note: String,
    pub source: String,
    pub time: String,
    pub vector: [f32; EMBED_DIM],
}
