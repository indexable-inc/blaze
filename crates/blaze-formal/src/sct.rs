//! Size-Change Termination (Lee-Jones-Ben-Amram, POPL 2001) analyzer and Rule-74
//! [`TerminatingLoopProof`] token.
//!
//! Decides termination of general recursive / mutually-recursive / multi-parameter loop call
//! graphs by closing size-change graphs under transitive relational composition (`G1 ; G2`) and
//! verifying that every idempotent self-cycle (`G ; G == G`) contains at least one strictly
//! decreasing parameter (`p --(<)--> p`).
//!
//! All graphs live in two flat branded vectors (`headers` + `cells`, zero per-graph allocations,
//! zero stored allocators).

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_blake3::Hasher;
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{BrandedAlloc, LinearGuard, UnmanagedVec};
use blaze_text::{Put, Show, Writes};

use crate::error::ProofDigest;
use crate::plant::FormalPlant;

const DOMAIN_SCT_PROOF: &str = "blaze-formal v1 sct-terminating-loop";

/// Default upper bound on transitive closure size (rule 18 bounded-progress).
pub const DEFAULT_MAX_CLOSURE_GRAPHS: u32 = 4096;

/// Function or loop-header identifier in a size-change call graph.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct FuncId(pub u16);

/// Parameter slot index inside a function or loop header.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct ParamIdx(pub u16);

/// Parameter size-change edge direction between caller parameter and callee parameter.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ParamEdge {
    /// Strict well-founded decrease (`callee_param < caller_param`).
    StrictDown,
    /// Weak non-increase (`callee_param <= caller_param`).
    WeakDown,
}

/// One labeled arc in a size-change call graph from `src_param` to `dst_param`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CallArc {
    pub src_param: ParamIdx,
    pub dst_param: ParamIdx,
    pub edge: ParamEdge,
}

/// One call site in the program: `from` invokes `to` with size-change relations `arcs`.
#[derive(Clone, Copy, Debug)]
pub struct CallSpec<'a> {
    pub from: FuncId,
    pub to: FuncId,
    pub arcs: &'a [CallArc],
}

/// Program description for Size-Change Termination analysis.
#[derive(Clone, Copy, Debug)]
pub struct SctProgram<'a> {
    /// Parameter arity for each function `FuncId(0)..FuncId(arities.len())`.
    pub arities: &'a [u16],
    /// Direct call-site size-change graphs.
    pub calls: &'a [CallSpec<'a>],
    /// Bounded-progress cap on transitive closure graphs (rule 18).
    pub max_closure_graphs: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
enum EdgeCell {
    None = 0,
    Weak = 1,
    Strict = 2,
}

impl EdgeCell {
    #[inline]
    const fn merge(self, other: EdgeCell) -> EdgeCell {
        match (self, other) {
            (EdgeCell::Strict, _) | (_, EdgeCell::Strict) => EdgeCell::Strict,
            (EdgeCell::Weak, _) | (_, EdgeCell::Weak) => EdgeCell::Weak,
            (EdgeCell::None, EdgeCell::None) => EdgeCell::None,
        }
    }

    #[inline]
    const fn compose(self, other: EdgeCell) -> EdgeCell {
        match (self, other) {
            (EdgeCell::None, _) | (_, EdgeCell::None) => EdgeCell::None,
            (EdgeCell::Strict, EdgeCell::Strict)
            | (EdgeCell::Strict, EdgeCell::Weak)
            | (EdgeCell::Weak, EdgeCell::Strict) => EdgeCell::Strict,
            (EdgeCell::Weak, EdgeCell::Weak) => EdgeCell::Weak,
        }
    }

    #[inline]
    const fn tag(self) -> u8 {
        match self {
            EdgeCell::None => 0,
            EdgeCell::Weak => 1,
            EdgeCell::Strict => 2,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct GraphHeader {
    from: FuncId,
    to: FuncId,
    from_arity: u16,
    to_arity: u16,
    offset: usize,
    len: usize,
}

/// Rule-74 proof token witnessing that every idempotent call-graph cycle has a strictly decreasing
/// well-founded parameter (Lee-Jones-Ben-Amram SCT), authorizing elimination of runtime fuel
/// counters in `blaze-gpu-emit` and `blaze-sfi-verify`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TerminatingLoopProof {
    func_count: u16,
    closure_size: u32,
    idempotent_cycles_checked: u32,
    digest: ProofDigest,
}

impl TerminatingLoopProof {
    /// Number of functions/loop headers verified.
    #[inline]
    pub const fn func_count(self) -> u16 {
        self.func_count
    }

    /// Number of distinct graphs in the transitive closure `S+`.
    #[inline]
    pub const fn closure_size(self) -> u32 {
        self.closure_size
    }

    /// Number of idempotent self-cycles verified to possess a strict diagonal decrease.
    #[inline]
    pub const fn idempotent_cycles_checked(self) -> u32 {
        self.idempotent_cycles_checked
    }

    /// Content-addressed BLAKE3 seal of the verified call graph.
    #[inline]
    pub const fn digest(self) -> ProofDigest {
        self.digest
    }
}

/// Failure modes of Size-Change Termination verification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SctFailure {
    /// An idempotent call cycle on `func` lacked any strictly decreasing parameter `p --(<)--> p`.
    NonTerminatingCycle { func: FuncId },
    /// A call referenced an out-of-range function id.
    InvalidFunc { func: FuncId },
    /// An arc referenced an out-of-range parameter index.
    InvalidParam { func: FuncId, param: ParamIdx, arity: u16 },
    /// The transitive closure exceeded `max_closure_graphs` (rule 18).
    ClosureLimitExceeded { limit: u32 },
    /// Matrix dimension overflow.
    SizeOverflow,
    /// Allocator refused memory.
    AllocFailure,
}

impl Show for SctFailure {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            SctFailure::NonTerminatingCycle { func } => {
                out.str("non-terminating idempotent cycle at f").int(func.0);
            }
            SctFailure::InvalidFunc { func } => {
                out.str("invalid function id f").int(func.0);
            }
            SctFailure::InvalidParam { func, param, arity } => {
                out.str("invalid param p")
                    .int(param.0)
                    .str(" on f")
                    .int(func.0)
                    .str(" (arity=")
                    .int(arity)
                    .byte(b')');
            }
            SctFailure::ClosureLimitExceeded { limit } => {
                out.str("SCT closure exceeded limit ").int(limit);
            }
            SctFailure::SizeOverflow => {
                out.str("SCT matrix size overflow");
            }
            SctFailure::AllocFailure => {
                out.str("allocator refused memory");
            }
        }
    }
}

/// Decides Lee-Jones-Ben-Amram Size-Change Termination and emits a Rule-74
/// [`TerminatingLoopProof`] on success.
#[inline]
pub fn verify_termination<'id, A: Allocator>(
    program: &SctProgram<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<TerminatingLoopProof, SctFailure> {
    verify_termination_planted(program, alloc, NoPlant)
}

/// Size-Change Termination verifier with planted-bug seam for `blaze-sim` controls.
pub fn verify_termination_planted<'id, A: Allocator>(
    program: &SctProgram<'_>,
    alloc: &BrandedAlloc<'id, A>,
    plant: impl Planted<FormalPlant>,
) -> Result<TerminatingLoopProof, SctFailure> {
    let func_count = u16::try_from(program.arities.len()).map_err(|_| SctFailure::SizeOverflow)?;
    let max_graphs = if program.max_closure_graphs == 0 {
        DEFAULT_MAX_CLOSURE_GRAPHS
    } else {
        program.max_closure_graphs
    };

    let mut headers = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, GraphHeader>| v.free(alloc),
    );
    let mut cells = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, EdgeCell>| v.free(alloc),
    );
    let mut scratch = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, EdgeCell>| v.free(alloc),
    );

    // 1. Insert deduplicated direct call graphs at the prefix `0..direct_count`.
    for spec in program.calls {
        let &from_arity = program
            .arities
            .get(usize::from(spec.from.0))
            .ok_or(SctFailure::InvalidFunc { func: spec.from })?;
        let &to_arity = program
            .arities
            .get(usize::from(spec.to.0))
            .ok_or(SctFailure::InvalidFunc { func: spec.to })?;
        let total = usize::from(from_arity)
            .checked_mul(usize::from(to_arity))
            .ok_or(SctFailure::SizeOverflow)?;

        scratch.clear();
        let mut i = 0usize;
        while i < total {
            scratch.try_push(alloc, EdgeCell::None).map_err(|_| SctFailure::AllocFailure)?;
            i += 1;
        }
        let cols = usize::from(to_arity);
        for arc in spec.arcs {
            if arc.src_param.0 >= from_arity {
                return Err(SctFailure::InvalidParam {
                    func: spec.from,
                    param: arc.src_param,
                    arity: from_arity,
                });
            }
            if arc.dst_param.0 >= to_arity {
                return Err(SctFailure::InvalidParam {
                    func: spec.to,
                    param: arc.dst_param,
                    arity: to_arity,
                });
            }
            let idx = usize::from(arc.src_param.0) * cols + usize::from(arc.dst_param.0);
            let incoming = match arc.edge {
                ParamEdge::StrictDown => EdgeCell::Strict,
                ParamEdge::WeakDown => EdgeCell::Weak,
            };
            if let Some(slot) = scratch.as_mut_slice().get_mut(idx) {
                *slot = slot.merge(incoming);
            }
        }

        if !contains_graph(
            headers.as_slice(),
            cells.as_slice(),
            spec.from,
            spec.to,
            scratch.as_slice(),
        ) {
            if u32::try_from(headers.len()).unwrap_or(u32::MAX) >= max_graphs {
                return Err(SctFailure::ClosureLimitExceeded { limit: max_graphs });
            }
            let offset = cells.len();
            cells
                .try_extend_from_slice(alloc, scratch.as_slice())
                .map_err(|_| SctFailure::AllocFailure)?;
            headers
                .try_push(
                    alloc,
                    GraphHeader {
                        from: spec.from,
                        to: spec.to,
                        from_arity,
                        to_arity,
                        offset,
                        len: total,
                    },
                )
                .map_err(|_| SctFailure::AllocFailure)?;
        }
    }

    let direct_count = headers.len();

    // Planted bug: skip transitive closure and only check direct 1-step idempotent self-loops!
    // Misses non-terminating mutual recursion (`f -> g -> f`) and swap loops (`f(x, y) -> f(y, x)`).
    if plant.has(FormalPlant::SkipSctIdempotentCheck) {
        let mut checked = 0u32;
        let mut idx = 0usize;
        while idx < direct_count {
            if let Some(&hdr) = headers.as_slice().get(idx)
                && hdr.from == hdr.to
            {
                let g_slice = slice_of(cells.as_slice(), hdr);
                compose_into(
                    g_slice,
                    hdr.from_arity,
                    hdr.to_arity,
                    g_slice,
                    hdr.to_arity,
                    &mut scratch,
                    alloc,
                )?;
                if scratch.as_slice() == g_slice {
                    checked = checked.saturating_add(1);
                    if !has_strict_diagonal(g_slice, hdr.from_arity) {
                        return Err(SctFailure::NonTerminatingCycle { func: hdr.from });
                    }
                }
            }
            idx += 1;
        }
        let direct_hdrs = headers.as_slice().get(..direct_count).unwrap_or(&[]);
        let digest = seal_sct_proof(program, direct_hdrs, cells.as_slice());
        return Ok(TerminatingLoopProof {
            func_count,
            closure_size: u32::try_from(direct_count).unwrap_or(u32::MAX),
            idempotent_cycles_checked: checked,
            digest,
        });
    }

    // 2. Transitive relational closure S+ via frontier expansion (`closure ; direct`).
    let mut cursor = 0usize;
    while cursor < headers.len() {
        let mut d_idx = 0usize;
        while d_idx < direct_count {
            let pair = match (headers.as_slice().get(cursor), headers.as_slice().get(d_idx)) {
                (Some(&lhs), Some(&rhs)) if lhs.to == rhs.from => Some((lhs, rhs)),
                _ => None,
            };
            if let Some((lhs, rhs)) = pair {
                let lhs_cells = slice_of(cells.as_slice(), lhs);
                let rhs_cells = slice_of(cells.as_slice(), rhs);
                compose_into(
                    lhs_cells,
                    lhs.from_arity,
                    lhs.to_arity,
                    rhs_cells,
                    rhs.to_arity,
                    &mut scratch,
                    alloc,
                )?;
                if !contains_graph(
                    headers.as_slice(),
                    cells.as_slice(),
                    lhs.from,
                    rhs.to,
                    scratch.as_slice(),
                ) {
                    if u32::try_from(headers.len()).unwrap_or(u32::MAX) >= max_graphs {
                        return Err(SctFailure::ClosureLimitExceeded { limit: max_graphs });
                    }
                    let offset = cells.len();
                    let len = scratch.len();
                    cells
                        .try_extend_from_slice(alloc, scratch.as_slice())
                        .map_err(|_| SctFailure::AllocFailure)?;
                    headers
                        .try_push(
                            alloc,
                            GraphHeader {
                                from: lhs.from,
                                to: rhs.to,
                                from_arity: lhs.from_arity,
                                to_arity: rhs.to_arity,
                                offset,
                                len,
                            },
                        )
                        .map_err(|_| SctFailure::AllocFailure)?;
                }
            }
            d_idx += 1;
        }
        cursor += 1;
    }

    // 3. Lee-Jones-Ben-Amram Theorem: every idempotent cycle `G ; G == G` must have some
    // parameter `p` with `G[p, p] == StrictDown`.
    let mut idempotent_cycles_checked = 0u32;
    for &hdr in headers.as_slice() {
        if hdr.from == hdr.to {
            let g_slice = slice_of(cells.as_slice(), hdr);
            compose_into(
                g_slice,
                hdr.from_arity,
                hdr.to_arity,
                g_slice,
                hdr.to_arity,
                &mut scratch,
                alloc,
            )?;
            if scratch.as_slice() == g_slice {
                idempotent_cycles_checked = idempotent_cycles_checked.saturating_add(1);
                if !has_strict_diagonal(g_slice, hdr.from_arity) {
                    return Err(SctFailure::NonTerminatingCycle { func: hdr.from });
                }
            }
        }
    }

    let direct_hdrs = headers.as_slice().get(..direct_count).unwrap_or(&[]);
    let digest = seal_sct_proof(program, direct_hdrs, cells.as_slice());
    Ok(TerminatingLoopProof {
        func_count,
        closure_size: u32::try_from(headers.len()).unwrap_or(u32::MAX),
        idempotent_cycles_checked,
        digest,
    })
}

#[inline]
fn slice_of(cells: &[EdgeCell], hdr: GraphHeader) -> &[EdgeCell] {
    let end = hdr.offset.saturating_add(hdr.len);
    match cells.get(hdr.offset..end) {
        Some(s) => s,
        None => &[],
    }
}

fn contains_graph(
    headers: &[GraphHeader],
    cells: &[EdgeCell],
    from: FuncId,
    to: FuncId,
    candidate: &[EdgeCell],
) -> bool {
    for &hdr in headers {
        if hdr.from == from && hdr.to == to && slice_of(cells, hdr) == candidate {
            return true;
        }
    }
    false
}

fn compose_into<'id, A: Allocator>(
    lhs: &[EdgeCell],
    rows: u16,
    mid: u16,
    rhs: &[EdgeCell],
    cols: u16,
    out: &mut UnmanagedVec<'id, EdgeCell>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), SctFailure> {
    let r_len = usize::from(rows);
    let m_len = usize::from(mid);
    let c_len = usize::from(cols);
    let total = r_len.checked_mul(c_len).ok_or(SctFailure::SizeOverflow)?;
    out.clear();
    out.try_reserve(alloc, total).map_err(|_| SctFailure::AllocFailure)?;
    let mut r = 0usize;
    while r < r_len {
        let mut c = 0usize;
        while c < c_len {
            let mut acc = EdgeCell::None;
            let mut m = 0usize;
            while m < m_len {
                let a = match lhs.get(r * m_len + m) {
                    Some(&v) => v,
                    None => EdgeCell::None,
                };
                let b = match rhs.get(m * c_len + c) {
                    Some(&v) => v,
                    None => EdgeCell::None,
                };
                acc = acc.merge(a.compose(b));
                if acc == EdgeCell::Strict {
                    break;
                }
                m += 1;
            }
            out.try_push(alloc, acc).map_err(|_| SctFailure::AllocFailure)?;
            c += 1;
        }
        r += 1;
    }
    Ok(())
}

fn has_strict_diagonal(cells: &[EdgeCell], arity: u16) -> bool {
    let n = usize::from(arity);
    let mut p = 0usize;
    while p < n {
        if cells.get(p * n + p) == Some(&EdgeCell::Strict) {
            return true;
        }
        p += 1;
    }
    false
}

fn seal_sct_proof(
    program: &SctProgram<'_>,
    direct: &[GraphHeader],
    cells: &[EdgeCell],
) -> ProofDigest {
    let mut h = Hasher::new_derive_key(DOMAIN_SCT_PROOF);
    h.update(&(u32::try_from(program.arities.len()).unwrap_or(u32::MAX)).to_le_bytes());
    for &a in program.arities {
        h.update(&a.to_le_bytes());
    }
    h.update(&(u32::try_from(direct.len()).unwrap_or(u32::MAX)).to_le_bytes());
    for &hdr in direct {
        h.update(&hdr.from.0.to_le_bytes());
        h.update(&hdr.to.0.to_le_bytes());
        h.update(&hdr.from_arity.to_le_bytes());
        h.update(&hdr.to_arity.to_le_bytes());
        for &c in slice_of(cells, hdr) {
            h.update(&[c.tag()]);
        }
    }
    ProofDigest(h.finalize())
}
