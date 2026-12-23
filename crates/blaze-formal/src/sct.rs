//! Size-Change Termination (Lee-Jones-Ben-Amram, POPL 2001) analyzer and Rule-74
//! [`TerminatingLoopProof`] token.
//!
//! Decides termination of general recursive / mutually-recursive / multi-parameter loop call
//! graphs by closing size-change graphs under transitive relational composition (`G1 ; G2`) and
//! verifying that every idempotent self-cycle (`G ; G == G`) contains at least one strictly
//! decreasing parameter (`p --(<)--> p`).
//!
//! All graphs live in two flat compact vectors (`headers` + `cells`, zero per-graph allocations,
//! zero stored allocators).

#![blaze::sans_io]

use blaze_blake3::Hasher;
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::CompactVec};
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
    /// At least one function must be present.
    /// Parameter arity for each function `FuncId(0)..FuncId(arities.len())`.
    pub arities: &'a [u16],
    /// Direct call-site size-change graphs.
    pub calls: &'a [CallSpec<'a>],
    /// Inclusive cap on distinct closure graphs. Zero permits only an empty call set.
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
            (EdgeCell::Strict, EdgeCell::None | EdgeCell::Weak | EdgeCell::Strict)
            | (EdgeCell::None | EdgeCell::Weak, EdgeCell::Strict) => EdgeCell::Strict,
            (EdgeCell::Weak, EdgeCell::None | EdgeCell::Weak)
            | (EdgeCell::None, EdgeCell::Weak) => EdgeCell::Weak,
            (EdgeCell::None, EdgeCell::None) => EdgeCell::None,
        }
    }

    #[inline]
    const fn compose(self, other: EdgeCell) -> EdgeCell {
        match (self, other) {
            (EdgeCell::None, EdgeCell::None | EdgeCell::Weak | EdgeCell::Strict)
            | (EdgeCell::Weak | EdgeCell::Strict, EdgeCell::None) => EdgeCell::None,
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
    offset: u32,
    from: FuncId,
    to: FuncId,
    from_arity: u16,
    to_arity: u16,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<GraphHeader>() == 12);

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
    /// Matrix dimension overflow or exhaustion of the dense solver work budget.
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
                out.str("SCT matrix size or work budget exceeded");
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
pub fn verify_termination(
    program: &SctProgram<'_>,
) -> Result<TerminatingLoopProof, SctFailure> using alloc: Alloc<'_> {
    verify_termination_planted(program, NoPlant)
}

/// Size-Change Termination verifier with planted-bug seam for `blaze-sim` controls.
pub fn verify_termination_planted(
    program: &SctProgram<'_>,
    plant: impl Planted<FormalPlant>,
) -> Result<TerminatingLoopProof, SctFailure> using alloc: Alloc<'_> {
    let func_count = u16::try_from(program.arities.len()).map_err(|_| SctFailure::SizeOverflow)?;
    if func_count == 0 {
        return Err(SctFailure::InvalidFunc { func: FuncId(0) });
    }
    let max_graphs = program.max_closure_graphs;
    // A graph-count limit alone admits a four-GiB matrix and 2^48 inner iterations.
    // Bound dense work independently of allocator behaviour, including zero-arity calls.
    let mut work = 1usize << 26;
    let mut order = LinearGuard::new(
        CompactVec::new(),
        move |v: CompactVec<u32>| v.drop_with(alloc),
    );

    let mut headers = LinearGuard::new(
        CompactVec::new(),
        move |v: CompactVec<GraphHeader>| v.drop_with(alloc),
    );
    let mut cells = LinearGuard::new(
        CompactVec::new(),
        move |v: CompactVec<EdgeCell>| v.drop_with(alloc),
    );
    let mut scratch = LinearGuard::new(
        CompactVec::new(),
        move |v: CompactVec<EdgeCell>| v.drop_with(alloc),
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

        charge(&mut work, 1)?;
        charge(&mut work, total)?;
        charge(&mut work, spec.arcs.len())?;
        scratch.clear();
        scratch.try_resize(total, EdgeCell::None).map_err(|_| SctFailure::AllocFailure)?;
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
            let idx = cell_index(usize::from(arc.src_param.0), cols, usize::from(arc.dst_param.0))?;
            let incoming = match arc.edge {
                ParamEdge::StrictDown => EdgeCell::Strict,
                ParamEdge::WeakDown => EdgeCell::Weak,
            };
            let slot = scratch.as_mut_slice().get_mut(idx).ok_or(SctFailure::SizeOverflow)?;
            *slot = slot.merge(incoming);
        }

        let offset = u32::try_from(cells.len()).map_err(|_| SctFailure::SizeOverflow)?;
        insert_graph(
            &mut headers, &mut cells, &mut order, scratch.as_slice(),
            GraphHeader {
                offset, from: spec.from, to: spec.to, from_arity, to_arity,
            },
            max_graphs, &mut work,
        )?;
    }

    let direct_count = headers.len();

    // Planted bug: skip transitive closure and only check direct 1-step idempotent self-loops!
    // Misses non-terminating mutual recursion (`f -> g -> f`) and swap loops (`f(x, y) -> f(y, x)`).
    let skip = cfg!(test) && plant.has(FormalPlant::SkipSctIdempotentCheck);

    // 2. Every nonempty path is direct or a shorter path extended by a direct call.
    // Processing each distinct prefix once therefore exhausts S+.
    let mut cursor = 0usize;
    while !skip && cursor < headers.len() {
        let &lhs = headers.as_slice().get(cursor).ok_or(SctFailure::SizeOverflow)?;
        charge(&mut work, direct_count)?;
        for d_idx in 0..direct_count {
            let &rhs = headers.as_slice().get(d_idx).ok_or(SctFailure::SizeOverflow)?;
            if lhs.to == rhs.from {
                compose_into(
                    slice_of(cells.as_slice(), lhs)?,
                    lhs.from_arity,
                    lhs.to_arity,
                    slice_of(cells.as_slice(), rhs)?,
                    rhs.to_arity,
                    &mut scratch,
                    &mut work,
                )?;
                let hdr = GraphHeader {
                    offset: u32::try_from(cells.len()).map_err(|_| SctFailure::SizeOverflow)?,
                    from: lhs.from, to: rhs.to,
                    from_arity: lhs.from_arity, to_arity: rhs.to_arity,
                };
                insert_graph(
                    &mut headers, &mut cells, &mut order, scratch.as_slice(),
                    hdr, max_graphs, &mut work,
                )?;
            }
        }
        cursor = cursor.strict_add(1);
    }

    // 3. Lee-Jones-Ben-Amram Theorem: every idempotent cycle `G ; G == G` must have some
    // parameter `p` with `G[p, p] == StrictDown`.
    let mut idempotent_cycles_checked = 0u32;
    for &hdr in headers.as_slice() {
        if hdr.from == hdr.to {
            let g_slice = slice_of(cells.as_slice(), hdr)?;
            compose_into(
                g_slice,
                hdr.from_arity,
                hdr.to_arity,
                g_slice,
                hdr.to_arity,
                &mut scratch,
                &mut work,
            )?;
            if scratch.as_slice() == g_slice {
                idempotent_cycles_checked = idempotent_cycles_checked.strict_add(1); // At most max_graphs distinct cycles.
                if !has_strict_diagonal(g_slice, hdr.from_arity) {
                    return Err(SctFailure::NonTerminatingCycle { func: hdr.from });
                }
            }
        }
    }

    let direct_hdrs = headers.as_slice().get(..direct_count).ok_or(SctFailure::SizeOverflow)?;
    let digest = seal_sct_proof(program, direct_hdrs, cells.as_slice())?;
    Ok(TerminatingLoopProof {
        func_count,
        closure_size: u32::try_from(headers.len()).map_err(|_| SctFailure::SizeOverflow)?,
        idempotent_cycles_checked,
        digest,
    })
}

#[inline]
fn slice_of(cells: &[EdgeCell], hdr: GraphHeader) -> Result<&[EdgeCell], SctFailure> {
    // Headers are published only after the whole matrix has been appended.
    let start = usize::try_from(hdr.offset).map_err(|_| SctFailure::SizeOverflow)?;
    let len = usize::from(hdr.from_arity)
        .checked_mul(usize::from(hdr.to_arity))
        .ok_or(SctFailure::SizeOverflow)?;
    let end = start.checked_add(len).ok_or(SctFailure::SizeOverflow)?;
    cells.get(start..end).ok_or(SctFailure::SizeOverflow)
}

fn charge(work: &mut usize, amount: usize) -> Result<(), SctFailure> {
    *work = work.checked_sub(amount).ok_or(SctFailure::SizeOverflow)?;
    Ok(())
}

// Keep discovery order for the frontier and seal. Search a separate sorted index
// so repeated compositions need logarithmic comparisons and no hash assumptions.
fn insert_graph(
    headers: &mut CompactVec<GraphHeader>,
    cells: &mut CompactVec<EdgeCell>,
    order: &mut CompactVec<u32>,
    candidate: &[EdgeCell],
    hdr: GraphHeader,
    limit: u32,
    work: &mut usize,
) -> Result<(), SctFailure> using alloc: Alloc<'_> {
    let mut lo = 0usize;
    let mut hi = order.len();
    while lo < hi {
        let mid = lo.midpoint(hi);
        let &index = order.as_slice().get(mid).ok_or(SctFailure::SizeOverflow)?;
        let index = usize::try_from(index).map_err(|_| SctFailure::SizeOverflow)?;
        let &prev = headers.as_slice().get(index).ok_or(SctFailure::SizeOverflow)?;
        charge(work, 1)?;
        let mut cmp = (prev.from, prev.to).cmp(&(hdr.from, hdr.to));
        if cmp == core::cmp::Ordering::Equal {
            charge(work, candidate.len())?;
            cmp = slice_of(cells.as_slice(), prev)?.cmp(candidate);
        }
        match cmp {
            core::cmp::Ordering::Less => lo = mid.strict_add(1),
            core::cmp::Ordering::Equal => return Ok(()),
            core::cmp::Ordering::Greater => hi = mid,
        }
    }
    let index = headers.len();
    let graph_id = u32::try_from(index).map_err(|_| SctFailure::SizeOverflow)?;
    if graph_id >= limit {
        return Err(SctFailure::ClosureLimitExceeded { limit });
    }
    charge(work, index.checked_sub(lo).ok_or(SctFailure::SizeOverflow)?)?;
    cells.try_extend_from_slice(candidate).map_err(|_| SctFailure::AllocFailure)?;
    headers.try_push(hdr).map_err(|_| SctFailure::AllocFailure)?;
    order.try_push(graph_id).map_err(|_| SctFailure::AllocFailure)?;
    order.as_mut_slice().get_mut(lo..).ok_or(SctFailure::SizeOverflow)?.rotate_right(1);
    Ok(())
}

fn compose_into(
    lhs: &[EdgeCell],
    rows: u16,
    mid: u16,
    rhs: &[EdgeCell],
    cols: u16,
    out: &mut CompactVec<EdgeCell>,
    work: &mut usize,
) -> Result<(), SctFailure> using alloc: Alloc<'_> {
    let r_len = usize::from(rows);
    let m_len = usize::from(mid);
    let c_len = usize::from(cols);
    let total = r_len.checked_mul(c_len).ok_or(SctFailure::SizeOverflow)?;
    charge(work, total)?;
    charge(work, total.checked_mul(m_len).ok_or(SctFailure::SizeOverflow)?)?;
    out.clear();
    if total == 0 {
        return Ok(());
    }
    out.try_reserve(total).map_err(|_| SctFailure::AllocFailure)?;
    for r in 0..r_len {
        for c in 0..c_len {
            let mut acc = EdgeCell::None;
            for m in 0..m_len {
                let &a = lhs.get(cell_index(r, m_len, m)?).ok_or(SctFailure::SizeOverflow)?;
                let &b = rhs.get(cell_index(m, c_len, c)?).ok_or(SctFailure::SizeOverflow)?;
                acc = acc.merge(a.compose(b));
                if acc == EdgeCell::Strict {
                    break;
                }
            }
            out.try_push(acc).map_err(|_| SctFailure::AllocFailure)?;
        }
    }
    Ok(())
}

fn cell_index(row: usize, width: usize, col: usize) -> Result<usize, SctFailure> {
    row.checked_mul(width)
        .and_then(|start| start.checked_add(col))
        .ok_or(SctFailure::SizeOverflow)
}

fn has_strict_diagonal(cells: &[EdgeCell], arity: u16) -> bool {
    let n = usize::from(arity);
    n != 0 && cells.chunks_exact(n).enumerate().any(|(p, row)| row.get(p) == Some(&EdgeCell::Strict))
}

fn seal_sct_proof(
    program: &SctProgram<'_>,
    direct: &[GraphHeader],
    cells: &[EdgeCell],
) -> Result<ProofDigest, SctFailure> {
    let mut h = Hasher::new_derive_key(DOMAIN_SCT_PROOF);
    let functions = u32::try_from(program.arities.len()).map_err(|_| SctFailure::SizeOverflow)?;
    h.update(&functions.to_le_bytes());
    for &a in program.arities {
        h.update(&a.to_le_bytes());
    }
    let count = u32::try_from(direct.len()).map_err(|_| SctFailure::SizeOverflow)?;
    h.update(&count.to_le_bytes());
    for &hdr in direct {
        h.update(&hdr.from.0.to_le_bytes());
        h.update(&hdr.to.0.to_le_bytes());
        h.update(&hdr.from_arity.to_le_bytes());
        h.update(&hdr.to_arity.to_le_bytes());
        for &c in slice_of(cells, hdr)? {
            h.update(&[c.tag()]);
        }
    }
    Ok(ProofDigest(h.finalize()))
}
