//! The fingerprint prefilter over an impl bucket (solve.md (d)): the reference's
//! `DeepRejectCtxt::args_may_unify` (rustc_type_ir fast_reject.rs), done for a whole bucket at
//! once in `core::simd`.
//!
//! A fingerprint has 16 shallow bytes for the heads of the first 4 trait arguments and
//! their first 3 children, then 4 deep bytes for Self. A byte is 0 for a *wildcard* (a term that
//! may unify with anything: on the goal side an inference variable, a non-rigid alias, an
//! error, a bound variable or a region; on the impl side also the impl's own parameters), else
//! `1 + mix(head) % 255` of the head's kind and definition. A rigid term (a param of the
//! goal's scope, a placeholder, a rigid alias) has a byte of its own, so an impl that names a
//! concrete type there cannot match it (fast_reject.rs `types_may_unify_inner`: `Param` and
//! `Alias(IsRigid::Yes)` against a concrete type are rejected).
//!
//! An impl survives when, at every position where the goal's byte is not 0, its byte equals
//! the goal's or is 0. Equal bytes may still fail to unify (a collision, or a deeper
//! difference): the prefilter only drops impls that cannot apply, never one that can.
//!
//! Columns are position-major (`bytes[p * stride + i]` is impl `i`'s byte at position `p`),
//! `stride` a multiple of 32 with zero padding, so 16 or 32 impls are compared per position in
//! one vector compare (`Simd<u8, N>::simd_eq`), ANDed across the goal's set positions, and the
//! survivors read off the bitmask.

#![blaze::host_glue]

use core::simd::cmp::SimdPartialEq;
use core::simd::Simd;

use blaze_hash::{Fnv1a64, cap::Set};
use blaze_own::{Alloc, Vec, cap};

use crate::error::{Limit, Malformed, SolveError};
use crate::facts::Portable;
use crate::term::{Children, Def, List, Rigid, Ty, TyKind, children};
use crate::tys::Tys;

/// Bytes per fingerprint: 4 arguments of 4 shallow bytes (`0..16`) plus 4 deep ground-type hash
/// bytes for argument 0 (`Self`, `16..20`).
pub const WIDTH: usize = 20;

/// Maximum nodes walked when computing the deep ground-type hash of `Self`.
pub const MAX_DEEP_NODES: u32 = 64;

/// Maximum tree depth walked when computing the deep ground-type hash of `Self`.
pub const MAX_DEEP_DEPTH: u32 = 32;

/// A fingerprint.
pub type Fingerprint = [u8; WIDTH];

/// An impl bucket's fingerprint columns.
#[derive(Clone, Copy, Debug)]
pub struct Columns<'w> {
    /// `WIDTH * stride` bytes, position-major.
    pub bytes: &'w [u8],
    /// Row length: a multiple of 32, at least `len`.
    pub stride: u32,
    /// How many impls.
    pub len: u32,
}

impl Columns<'_> {
    pub const EMPTY: Columns<'static> = Columns { bytes: &[], stride: 0, len: 0 };

    /// Whether every row, including SIMD padding, fits the backing buffer.
    pub fn valid_layout(self) -> bool {
        self.stride >= self.len
            && self.stride % 32 == 0
            && WIDTH.checked_mul(crate::index(self.stride)) == Some(self.bytes.len())
    }

    // Standalone filters have no error return. Without usable columns no
    // candidate can be rejected. The solver rejects malformed facts at Ask.
    fn needs_filter(self, g: &Fingerprint) -> bool {
        self.len != 0 && self.valid_layout() && g.iter().any(|&b| b != 0)
    }
}

/// The column stride for `len` impls. Zero denotes an empty or unrepresentable
/// buffer. For nonempty buckets this fails layout validation at the facts boundary.
pub fn stride_for(len: u32) -> u32 {
    let Some(padded) = len.checked_add(31) else { return 0 };
    let stride = padded & !31;
    if crate::index(stride) > isize::MAX.cast_unsigned() / WIDTH { 0 } else { stride }
}

/// Writes the columns of `fps` into `out` (cleared), `stride_for(fps.len())` wide.
pub fn columns_of(fps: &[Fingerprint], out: &mut Vec<u8, Alloc<'_>>) -> u32 {
    build_columns(fps, move |size| {
        out.clear();
        out.resize(size, 0);
        out.as_mut_slice()
    })
}

#[cfg(any(test, feature = "testing"))]
pub(crate) fn columns_into(fps: &[Fingerprint], out: &mut cap::Vec<u8>) -> u32 using alloc: Alloc<'_> {
    build_columns(fps, move |size| {
        out.clear();
        out.resize(size, 0);
        out.as_mut_slice()
    })
}

fn build_columns<'a>(fps: &[Fingerprint], prepare: impl FnOnce(usize) -> &'a mut [u8]) -> u32 {
    let stride = u32::try_from(fps.len()).map_or(0, stride_for);
    write_columns(fps, stride, prepare(WIDTH * crate::index(stride)));
    stride
}

/// Transpose fingerprints into the active rows of a zero-filled column buffer.
pub(crate) fn write_columns<'a>(fps: impl IntoIterator<Item = &'a Fingerprint>, stride: u32, out: &mut [u8]) {
    if stride == 0 {
        return;
    }
    let stride = crate::index(stride);
    for (i, fp) in fps.into_iter().take(stride).enumerate() {
        for (column, &byte) in out.chunks_exact_mut(stride).zip(fp) {
            let Some(slot) = column.get_mut(i) else { return };
            *slot = byte;
        }
    }
}

/// Hash the ordered candidates and the inputs that determine their prefilter columns.
/// Zero is the read digest for an empty bucket.
pub(crate) fn bucket_digest<'a>(rows: impl IntoIterator<Item = (Def, u64, &'a Fingerprint)>) -> u64 {
    let mut rows = rows.into_iter().peekable();
    if rows.peek().is_none() {
        return 0;
    }
    rows.fold(Fnv1a64::new(), |hash, (def, header, fp)| hash.u128_le(def.0).u64_le(header).bytes(fp)).get().max(1)
}

/// A byte of `k`'s head: `None` for a wildcard.
fn head(k: TyKind, impl_side: bool) -> Option<u64> {
    let wide = |tag: u64, value: u128| {
        let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = value.to_le_bytes();
        (tag, u64::from_le_bytes([a, b, c, d, e, f, g, h]), u64::from_le_bytes([i, j, k, l, m, n, o, p]))
    };
    let (tag, a, b): (u64, u64, u64) = match k {
        TyKind::Bool => (1, 0, 0),
        TyKind::Char => (2, 0, 0),
        TyKind::Int(i) => (3, u64::from(i.code()), 0),
        TyKind::Uint(u) => (4, u64::from(u.code()), 0),
        TyKind::Float(f) => (5, u64::from(f.code()), 0),
        TyKind::Str => (6, 0, 0),
        TyKind::Never => (7, 0, 0),
        TyKind::Tuple(l) => (8, u64::from(l.len), 0),
        TyKind::Record(s, _, l) => (35, s, u64::from(l.len)),
        TyKind::Union(l) => (36, u64::from(l.len), 0),
        TyKind::Ref(_, _, m) => (9, u64::from(m == crate::term::Mutbl::Mut), 0),
        TyKind::OutRef(..) => (39, 0, 0),
        TyKind::RawPtr(_, m) => (10, u64::from(m == crate::term::Mutbl::Mut), 0),
        TyKind::Array(..) => (11, 0, 0),
        TyKind::Slice(_) => (12, 0, 0),
        TyKind::Pat(_, l) => (34, u64::from(l.len), 0),
        TyKind::Adt(d, _) => wide(13, d.0),
        TyKind::Foreign(d) => wide(14, d.0),
        TyKind::FnDef(d, _) => wide(15, d.0),
        TyKind::FnPtr(l, h) => (16, u64::from(l.len), u64::from(h.bits())),
        TyKind::Closure(d, _) => wide(17, d.0),
        TyKind::Coroutine(d, _) => wide(23, d.0),
        TyKind::Dynamic(..) => (18, 0, 0),
        // Bits and type folded: a collision only lets a candidate through to unification.
        TyKind::ConstValue(t, v) => {
            let (tag, lo, hi) = wide(19, v);
            (tag, lo, hi ^ u64::from(t.code()))
        }
        // A rigid alias is rigid on the goal side; in an impl header every alias may normalize.
        TyKind::Alias(Rigid::Yes, _, d, _) if !impl_side => wide(20, d.0),
        TyKind::Param(i) | TyKind::ConstParam(i) if !impl_side => (21, u64::from(i), 0),
        TyKind::Placeholder(u, i) => (22, u64::from(u), u64::from(i)),
        TyKind::Infer(_) | TyKind::Alias(..) | TyKind::Param(_) | TyKind::ConstParam(_)
        | TyKind::Bound(..) | TyKind::Canonical(_) | TyKind::Error | TyKind::ReStatic
        | TyKind::ReParam(_) | TyKind::ReErased | TyKind::ReBound(..) | TyKind::RePlaceholder(..)
        | TyKind::ExTrait(..) | TyKind::ExProj(..) | TyKind::ExAuto(_) => return None,
    };
    let mut h = tag.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ a;
    h = h.wrapping_mul(0xff51_afd7_ed55_8ccd) ^ b;
    h = (h ^ (h >> 33)).wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    h ^= h >> 29;
    Some(h)
}

/// Initial accumulator seed for deep ground-type hashing.
pub const DEEP_SEED: u64 = 0x517c_c1b7_2722_0a95;

/// Fixed-capacity explicit stack for iterative deep ground-type hashing (zero recursion, zero heap).
pub const DEEP_STACK_CAP: usize = 128;

const DEEP_MIX_A: u64 = 0x9e37_79b9_7f4a_7c15;
const DEEP_MIX_B: u64 = 0xc4ce_b9fe_1a85_ec53;
const BYTE_MOD: u64 = 255;
const LANE_MASK: u64 = 0xffff;

/// Maps an optional 64-bit head hash to a fingerprint byte (`0` wildcard, else `1..=255`).
#[inline]
pub fn byte(h: Option<u64>) -> u8 {
    match h {
        None => 0,
        Some(h) => u8::try_from(1 + (h % BYTE_MOD)).unwrap_or(1),
    }
}

/// A single impl-side head hash (`None` for a wildcard), allowing callers over portable type
/// tables to compute exact [`Fingerprint`]s (both shallow bytes and deep ground-type hashes)
/// without allocating a [`Portable`] node/list table.
#[inline]
pub fn impl_head_hash(k: TyKind) -> Option<u64> {
    head(k, true)
}

/// A single impl-side fingerprint byte (`0` for a wildcard, else `1 + mix(head) % 255`),
/// allowing callers over portable type tables to compute exact [`Fingerprint`]s without
/// allocating a [`Portable`] node/list table.
#[inline]
pub fn impl_head_byte(k: TyKind) -> u8 {
    byte(head(k, true))
}

/// Mixes a child value into an accumulating deep ground-type hash.
#[inline]
pub fn mix_deep(acc: u64, v: u64) -> u64 {
    let mut h = acc.wrapping_mul(DEEP_MIX_A) ^ v;
    h = (h ^ (h >> 33)).wrapping_mul(DEEP_MIX_B);
    h ^ (h >> 29)
}

#[inline]
fn deep_lane(h: u64, shift: u32) -> u8 {
    u8::try_from(1 + (((h >> shift) & LANE_MASK) % BYTE_MOD)).unwrap_or(1)
}

/// Writes the 4 deep ground-type hash bytes for argument 0 (`Self`) into `fp[16..20]`.
/// When `deep` is `None` (the type contains any wildcard or exceeds the walk cap), the bytes
/// become `0` (wildcard) so the prefilter never drops a matching impl.
#[inline]
pub fn write_deep_bytes(fp: &mut Fingerprint, deep: Option<u64>) {
    for (slot, shift) in fp.iter_mut().skip(16).zip([0, 16, 32, 48]) {
        *slot = deep.map_or(0, |h| deep_lane(h, shift));
    }
}

fn deep_hash(
    root: Ty,
    impl_side: bool,
    kind: impl Fn(Ty) -> Option<TyKind>,
    get: impl Fn(List, u32) -> Option<Ty>,
) -> Option<u64> {
    let mut stack = [(Ty::NONE, 0u32); DEEP_STACK_CAP];
    let mut sp = 1usize;
    *stack.first_mut()? = (root, 0);
    let mut acc = DEEP_SEED;
    let mut nodes = 0u32;
    while sp > 0 {
        sp -= 1;
        let (t, depth) = *stack.get(sp)?;
        if nodes >= MAX_DEEP_NODES || depth > MAX_DEEP_DEPTH {
            return None;
        }
        nodes += 1;
        let k = kind(t)?;
        let h0 = head(k, impl_side)?;
        acc = mix_deep(acc, h0);
        let next_depth = depth + 1;
        match k {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::Str
            | TyKind::Never
            | TyKind::Foreign(_)
            | TyKind::ConstValue(..)
            | TyKind::Param(_)
            | TyKind::ConstParam(_)
            | TyKind::Placeholder(..) => {}
            TyKind::Ref(_, pointee, _) | TyKind::OutRef(_, pointee) | TyKind::RawPtr(pointee, _) | TyKind::Slice(pointee) => {
                *stack.get_mut(sp)? = (pointee, next_depth);
                sp += 1;
            }
            TyKind::Array(elem, len) => {
                *stack.get_mut(sp)? = (len, next_depth);
                *stack.get_mut(sp + 1)? = (elem, next_depth);
                sp += 2;
            }
            TyKind::Tuple(l) | TyKind::Record(_, _, l) | TyKind::Union(l) | TyKind::Adt(_, l) | TyKind::FnDef(_, l) => {
                acc = mix_deep(acc, u64::from(l.len));
                let Ok(len) = usize::try_from(l.len) else { return None };
                if len > DEEP_STACK_CAP - sp {
                    return None;
                }
                for i in (0..l.len).rev() {
                    *stack.get_mut(sp)? = (get(l, i)?, next_depth);
                    sp += 1;
                }
            }
            TyKind::Pat(base, ranges) => {
                acc = mix_deep(acc, u64::from(ranges.len));
                let Ok(len) = usize::try_from(ranges.len) else { return None };
                if len >= DEEP_STACK_CAP - sp {
                    return None;
                }
                *stack.get_mut(sp)? = (base, next_depth);
                sp += 1;
                for i in (0..ranges.len).rev() {
                    *stack.get_mut(sp)? = (get(ranges, i)?, next_depth);
                    sp += 1;
                }
            }
            TyKind::FnPtr(..) | TyKind::Dynamic(..) | TyKind::Closure(..) | TyKind::Coroutine(..)
            | TyKind::Alias(..) | TyKind::Infer(_) | TyKind::Bound(..) | TyKind::Canonical(_)
            | TyKind::Error | TyKind::ReStatic | TyKind::ReParam(_) | TyKind::ReErased
            | TyKind::ReBound(..) | TyKind::RePlaceholder(..) | TyKind::ExTrait(..)
            | TyKind::ExProj(..) | TyKind::ExAuto(_) => return None,
        }
    }
    Some(acc)
}

/// The first 3 children of `k`, in `children` order, read with `get`.
fn first_children(k: TyKind, get: impl Fn(List, u32) -> Ty) -> [Ty; 3] {
    let (list, tail) = match children(k) {
        Children::None => return [Ty::NONE; 3],
        Children::One(a) => return [a, Ty::NONE, Ty::NONE],
        Children::Two(a, b) => return [a, b, Ty::NONE],
        Children::List(l) => (l, Ty::NONE),
        Children::ListThen(l, t) => (l, t),
    };
    let mut out = [Ty::NONE; 3];
    let terms = (0..list.len).map(|i| get(list, i)).chain(core::iter::once(tail));
    for (slot, ty) in out.iter_mut().zip(terms) {
        *slot = ty;
    }
    out
}

/// A goal's fingerprint over its trait arguments `args`, resolving variables.
pub fn fingerprint_goal<T: Tys>(tys: &T, args: List) -> Fingerprint {
    let mut fp = [0u8; WIDTH];
    for (a, row) in (0..args.len.min(4)).zip(fp.chunks_exact_mut(4)) {
        let Some((first, rest)) = row.split_first_mut() else { break };
        let t = tys.shallow_resolve(tys.list_get(args, a));
        let k = tys.kind(t);
        let h = head(k, false);
        *first = byte(h);
        if h.is_none() {
            continue;
        }
        let kids = first_children(k, |l, i| tys.list_get(l, i));
        for (slot, &c) in rest.iter_mut().zip(&kids) {
            if c != Ty::NONE {
                let ck = tys.kind(tys.shallow_resolve(c));
                *slot = byte(head(ck, false));
            }
        }
    }
    if args.len > 0 {
        let deep = deep_hash(
            tys.list_get(args, 0),
            false,
            |t| Some(tys.kind(tys.shallow_resolve(t))),
            |l, i| Some(tys.list_get(l, i)),
        );
        write_deep_bytes(&mut fp, deep);
    }
    fp
}

/// An impl's fingerprint over its header's arguments `args` (portable, over the impl's
/// generics, which are wildcards).
pub fn fingerprint_impl(p: Portable<'_>, args: List) -> Fingerprint {
    let slot = |l: List, i: u32| -> Option<Ty> { p.lists.get(crate::index(l.start.checked_add(i)?)).copied() };
    let get = |l, i| slot(l, i).unwrap_or(Ty::NONE);
    let kind = |t: Ty| -> Option<TyKind> { p.nodes.get(crate::index(t.0)).copied() };
    let mut fp = [0u8; WIDTH];
    for (a, row) in (0..args.len.min(4)).zip(fp.chunks_exact_mut(4)) {
        let Some((first, rest)) = row.split_first_mut() else { break };
        let Some(k) = kind(get(args, a)) else { continue };
        let h = head(k, true);
        *first = byte(h);
        if h.is_none() {
            continue;
        }
        let kids = first_children(k, get);
        for (slot, &c) in rest.iter_mut().zip(&kids) {
            if let Some(ck) = kind(c) {
                *slot = byte(head(ck, true));
            }
        }
    }
    if args.len > 0 {
        write_deep_bytes(&mut fp, deep_hash(get(args, 0), true, kind, slot));
    }
    fp
}

/// Whether the goal's trait arguments `goal` (in the arena) may unify with the impl header's
/// `header` (portable, its parameters wildcards), compared head by head at every depth
/// (fast_reject.rs `types_may_unify_inner`, the deep form of the fingerprint): `false` only
/// where two rigid heads differ, so the header need not be imported and related. A head is
/// [`head`]'s 64-bit hash, a function of the head alone: unequal hashes are unequal heads, and
/// an equal hash of two heads that differ only lets the header through to the relation (no
/// byte folding as in the fingerprint). A wildcard on either side (an inference variable, a
/// non-rigid alias, a region, an impl parameter) matches any subtree, and a repeated impl
/// parameter is not checked for agreement (the relation does that). `work` is scratch.
pub fn header_may_match<T: Tys>(
    tys: &T,
    goal: List,
    p: Portable<'_>,
    header: List,
    work: &mut cap::Vec<(Ty, Ty)>,
) -> Result<bool, SolveError> using alloc: Alloc<'_> {
    if goal.len != header.len {
        return Ok(false);
    }
    let pget = |l: List, i: u32| -> Result<Ty, SolveError> {
        let len = u32::try_from(p.lists.len()).unwrap_or(u32::MAX);
        let at = l.start.checked_add(i).ok_or(SolveError::Malformed(Malformed::PortableIndex {
            node: l.start, len,
        }))?;
        p.lists.get(crate::index(at)).copied().ok_or(SolveError::Malformed(Malformed::PortableIndex {
            node: at, len,
        }))
    };
    work.clear();
    if crate::index(goal.len) > crate::fold::MAX_WALK {
        return Err(SolveError::Limit(Limit::Walk));
    }
    for i in 0..goal.len {
        work.try_push((tys.list_get(goal, i), pget(header, i)?)).map_err(|e| SolveError::Allocation(e.why))?;
    }
    // A shared tuple DAG can have exponentially many paths. The result of
    // comparing a resolved pair is independent of the path to that pair.
    // Keep the usual tiny header allocation-free.
    let mut seen = crate::guarded::guard(Set::<(Ty, Ty)>::new(), alloc);
    let mut visited = 0usize;
    while let Some((g, h)) = work.pop() {
        visited += 1;
        let g = tys.shallow_resolve(g);
        if visited > 16 && !seen.0.try_insert((g, h)).map_err(|e| SolveError::Allocation(e.why))? {
            continue;
        }
        let hk = *p.nodes.get(crate::index(h.0)).ok_or(SolveError::Malformed(Malformed::PortableIndex {
            node: h.0, len: u32::try_from(p.nodes.len()).unwrap_or(u32::MAX),
        }))?;
        let Some(hh) = head(hk, true) else { continue };
        let gk = tys.kind(g);
        let Some(gh) = head(gk, false) else { continue };
        if gh != hh {
            return Ok(false);
        }
        // Charge pending work before enqueuing a wide layer, not just on pop.
        let remaining = crate::fold::MAX_WALK - visited - work.len();
        match children(hk) {
            Children::None => {}
            Children::One(b) => {
                let Children::One(a) = children(gk) else { return Ok(false) };
                if remaining == 0 {
                    return Err(SolveError::Limit(Limit::Walk));
                }
                work.try_push((a, b)).map_err(|e| SolveError::Allocation(e.why))?;
            }
            Children::Two(b, y) => {
                let Children::Two(a, x) = children(gk) else { return Ok(false) };
                if remaining < 2 {
                    return Err(SolveError::Limit(Limit::Walk));
                }
                work.try_push((a, b)).map_err(|e| SolveError::Allocation(e.why))?;
                work.try_push((x, y)).map_err(|e| SolveError::Allocation(e.why))?;
            }
            Children::List(b) => {
                let Children::List(a) = children(gk) else { return Ok(false) };
                let len = a.len.min(b.len);
                if crate::index(len) > remaining {
                    return Err(SolveError::Limit(Limit::Walk));
                }
                for i in 0..len {
                    work.try_push((tys.list_get(a, i), pget(b, i)?)).map_err(|e| SolveError::Allocation(e.why))?;
                }
            }
            Children::ListThen(b, y) => {
                let Children::ListThen(a, x) = children(gk) else { return Ok(false) };
                let len = a.len.min(b.len);
                if crate::index(len) >= remaining {
                    return Err(SolveError::Limit(Limit::Walk));
                }
                for i in 0..len {
                    work.try_push((tys.list_get(a, i), pget(b, i)?)).map_err(|e| SolveError::Allocation(e.why))?;
                }
                work.try_push((x, y)).map_err(|e| SolveError::Allocation(e.why))?;
            }
        }
    }
    Ok(true)
}

/// The planted bug of the prefilter's control: a wildcard impl byte is treated as a mismatch.
#[cfg(test)]
fn drops_wildcard() -> bool {
    crate::tests::plant::on(crate::tests::plant::Plant::PrefilterDropsWildcard)
}

#[cfg(not(test))]
fn drops_wildcard() -> bool {
    false
}

/// The survivors of `cols` for the goal fingerprint `g`, appended to `out` in order: the scalar
/// twin of [`filter`], kept as the reference the vector form is tested against.
pub fn filter_scalar(g: &Fingerprint, cols: Columns<'_>, out: &mut Vec<u32, Alloc<'_>>) {
    if !cols.needs_filter(g) {
        for i in 0..cols.len {
            out.push(i);
        }
        return;
    }
    let drop_wild = drops_wildcard();
    'impls: for i in 0..cols.len {
        for (p, &gb) in g.iter().enumerate() {
            if gb == 0 {
                continue;
            }
            // A missing comparison cannot rule out an impl.
            let Some(&b) = cols.bytes.get(p * crate::index(cols.stride) + crate::index(i)) else { continue };
            if b != gb && (b != 0 || drop_wild) {
                continue 'impls;
            }
        }
        out.push(i);
    }
}

pub(crate) const LANES: usize = if cfg!(target_feature = "avx2") { 32 } else { 16 };

/// Stream matches to the candidate builder without staging their ordinals.
pub(crate) fn filter_n<const N: usize, E>(
    g: &Fingerprint,
    cols: Columns<'_>,
    mut emit: impl FnMut(u32) -> Result<(), E>,
) -> Result<(), E> {
    if !cols.needs_filter(g) {
        for i in 0..cols.len {
            emit(i)?;
        }
        return Ok(());
    }
    let drop_wild = drops_wildcard();
    let stride = crate::index(cols.stride);
    let zero = Simd::<u8, N>::splat(0);
    let full: u64 = if N == 64 { u64::MAX } else { (1u64 << N) - 1 };
    for base in (0..cols.len).step_by(N) {
        let mut mask = full;
        for (p, &gb) in g.iter().enumerate() {
            if gb == 0 {
                continue;
            }
            let at = p * stride + crate::index(base);
            // As in the scalar filter, reject only on a known mismatch.
            let Some(lanes) = cols.bytes.get(at..at + N) else { continue };
            let v = Simd::<u8, N>::from_slice(lanes);
            let eq = v.simd_eq(Simd::splat(gb));
            let m = if drop_wild { eq } else { eq | v.simd_eq(zero) };
            mask &= m.to_bitmask();
            if mask == 0 {
                break;
            }
        }
        let rest = crate::index(cols.len - base);
        if rest < N {
            mask &= (1u64 << rest) - 1;
        }
        while mask != 0 {
            let bit = mask.trailing_zeros();
            emit(base + bit)?;
            mask &= mask - 1;
        }
    }
    Ok(())
}

/// The survivors of `cols` for the goal fingerprint `g`, appended to `out` in order: 32 impls
/// per compare where the target has 256-bit vectors (AVX2), else 16 (NEON, SSE2). The compiler
/// picks the instructions from `core::simd`; the width is fixed at compile time from the
/// target's features (std.md, "SIMD", rule 3: a run-time choice would take a `Cpu` value).
pub fn filter(g: &Fingerprint, cols: Columns<'_>, out: &mut Vec<u32, Alloc<'_>>) {
    match filter_n::<LANES, core::convert::Infallible>(g, cols, |i| {
        out.push(i);
        Ok(())
    }) {
        Ok(()) => (),
        Err(never) => match never {},
    }
}

#[cfg(test)]
mod head_byte_tests {
    use super::{Portable, fingerprint_impl, impl_head_byte};
    use crate::term::{AliasKind, Def, FnPtrHeader, IntTy, List, Mutbl, Rigid, Ty, TyKind, UintTy, ValTy};

    #[test]
    fn padded_stride_cannot_wrap() {
        assert_eq!(super::stride_for(0), 0);
        assert_eq!(super::stride_for(32), 32);
        assert_eq!(super::stride_for(33), 64);
        assert_eq!(super::stride_for(u32::MAX - 30), 0);
        assert_eq!(super::stride_for(u32::MAX), 0);
    }

    #[test]
    fn wildcard_replaces_stale_deep_bytes() {
        let mut fp = [7; super::WIDTH];
        super::write_deep_bytes(&mut fp, None);
        assert_eq!(&fp[..16], &[7; 16]);
        assert_eq!(&fp[16..], &[0; 4]);
    }

    #[test]
    fn prematch_shared_tuple_dag_and_invalid_offsets() -> Result<(), crate::error::SolveError> {
        use crate::error::{Limit, Malformed, SolveError};
        use crate::testing::tys::TestTys;
        use crate::tys::Tys;

        let mut arena = TestTys::new();
        let mut g = arena.mk(TyKind::Bool)?;
        let mut nodes = [TyKind::Bool; 33];
        let mut lists = [Ty(0); 65];
        for i in 0..32u32 {
            let pair = arena.mk_list(&[g, g])?;
            g = arena.mk(TyKind::Tuple(pair))?;
            lists[crate::index(2 * i)] = Ty(i);
            lists[crate::index(2 * i + 1)] = Ty(i);
            nodes[crate::index(i + 1)] = TyKind::Tuple(List { start: 2 * i, len: 2 });
        }
        lists[64] = Ty(32);
        let p = Portable { nodes: &nodes, lists: &lists };
        let goal = arena.mk_list(&[g])?;
        let args = List { start: 64, len: 1 };
        let owner = blaze_own::Erased::new(blaze_own::testing::FailAt::at(blaze_own::testing::heap().alloc(), 0));
        let alloc = owner.handle();
        let mut work = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
        let mut check = |goal, args| with alloc = alloc {
            super::header_may_match(&arena, goal, p, args, &mut work.0)
        };
        assert!(matches!(check(goal, args), Err(SolveError::Allocation(_))));
        assert_eq!(check(goal, args), Ok(true));
        let bad = List { start: u32::MAX, len: 1 };
        assert!(matches!(
            check(goal, bad),
            Err(SolveError::Malformed(Malformed::PortableIndex { .. }))
        ));
        let huge = List { start: 0, len: u32::MAX };
        assert_eq!(
            check(huge, huge),
            Err(SolveError::Limit(Limit::Walk))
        );
        Ok(())
    }

    #[test]
    fn impl_head_byte_matches_fingerprint_impl() {
        let nodes = [
            TyKind::Bool,
            TyKind::Int(IntTy::I32),
            TyKind::Uint(UintTy::U64),
            TyKind::Str,
            TyKind::Adt(Def(42), List::EMPTY),
            TyKind::Foreign(Def(99)),
            TyKind::Ref(Ty(0), Ty(1), Mutbl::Not),
            TyKind::RawPtr(Ty(2), Mutbl::Mut),
            TyKind::Param(0),
            TyKind::Alias(Rigid::Yes, AliasKind::Projection, Def(7), List::EMPTY),
            TyKind::ConstValue(ValTy::Uint(UintTy::Usize), 16),
            TyKind::FnPtr(List::EMPTY, FnPtrHeader::RUST),
        ];
        for (i, &k) in nodes.iter().enumerate() {
            let lists = [Ty(u32::try_from(i).unwrap_or(0))];
            let fp = fingerprint_impl(Portable { nodes: &nodes, lists: &lists }, List { start: 0, len: 1 });
            assert_eq!(fp[0], impl_head_byte(k), "mismatch for node {k:?}");
        }
    }

    #[test]
    fn deep_ground_hash_separates_typenum_uint_bucket() -> Result<(), crate::error::SolveError> {
        use super::{Columns, Fingerprint, LANES, cap, columns_into, filter_n, fingerprint_goal};
        use crate::error::{SolveError, row};
        use crate::guarded::guard;
        use crate::testing::tys::TestTys;
        use crate::tys::Tys;

        // Build `UInt<..., B0/B1>` binary trees for 0..650 (matching `hybrid-array::ArraySize`'s
        // 650+ impls on `typenum::UInt`), plus one generic `impl<U, B> Trait for UInt<U, B>`.
        const UINT: Def = Def(100);
        const UTERM: Def = Def(101);
        const B0: Def = Def(102);
        const B1: Def = Def(103);

        let mut nodes = alloc::vec::Vec::new();
        let mut lists = alloc::vec::Vec::new();
        let uterm_idx = Ty(0);
        nodes.push(TyKind::Adt(UTERM, List::EMPTY));
        let b0_idx = Ty(1);
        nodes.push(TyKind::Adt(B0, List::EMPTY));
        let b1_idx = Ty(2);
        nodes.push(TyKind::Adt(B1, List::EMPTY));

        let build_portable_uint = |
            mut n: u32,
            nodes: &mut alloc::vec::Vec<TyKind>,
            lists: &mut alloc::vec::Vec<Ty>
        | -> Result<Ty, SolveError> {
            if n == 0 {
                return Ok(uterm_idx);
            }
            let mut bits = alloc::vec::Vec::new();
            while n > 0 {
                bits.push(n & 1);
                n >>= 1;
            }
            let mut cur = uterm_idx;
            for &bit in bits.iter().rev() {
                let start = row(lists.len())?;
                lists.push(cur);
                lists.push(if bit == 0 { b0_idx } else { b1_idx });
                let ty = Ty(row(nodes.len())?);
                nodes.push(TyKind::Adt(UINT, List { start, len: 2 }));
                cur = ty;
            }
            Ok(cur)
        };

        let mut impl_args = alloc::vec::Vec::new();
        for n in 0..650u32 {
            let self_ty = build_portable_uint(n, &mut nodes, &mut lists)?;
            let start = row(lists.len())?;
            lists.push(self_ty);
            impl_args.push(List { start, len: 1 });
        }
        // Generic wildcard impl `impl<U, B> Trait for UInt<U, B>` at index 650.
        let p0 = Ty(row(nodes.len())?);
        nodes.push(TyKind::Param(0));
        let p1 = Ty(row(nodes.len())?);
        nodes.push(TyKind::Param(1));
        let gstart = row(lists.len())?;
        lists.push(p0);
        lists.push(p1);
        let generic_self = Ty(row(nodes.len())?);
        nodes.push(TyKind::Adt(UINT, List { start: gstart, len: 2 }));
        let ga_start = row(lists.len())?;
        lists.push(generic_self);
        impl_args.push(List { start: ga_start, len: 1 });

        let portable = Portable { nodes: &nodes, lists: &lists };
        let fps: alloc::vec::Vec<Fingerprint> = impl_args.iter().map(|&l| fingerprint_impl(portable, l)).collect();
        let alloc = blaze_own::testing::heap().alloc();
        let mut cols = guard(cap::Vec::new(), alloc);
        let stride = with alloc = alloc { columns_into(&fps, &mut cols.0) };
        let columns = Columns { bytes: &cols.0, stride, len: row(fps.len())? };

        // Construct goal `U512` in a solver TestTys arena.
        let mut arena = TestTys::new();
        let uterm = arena.mk(TyKind::Adt(UTERM, List::EMPTY))?;
        let b0 = arena.mk(TyKind::Adt(B0, List::EMPTY))?;
        let b1 = arena.mk(TyKind::Adt(B1, List::EMPTY))?;
        let mut cur = uterm;
        for &bit in &[1u32, 0, 0, 0, 0, 0, 0, 0, 0, 0] {
            let l = arena.mk_list(&[cur, if bit == 0 { b0 } else { b1 }])?;
            cur = arena.mk(TyKind::Adt(UINT, l))?;
        }
        let goal_list = arena.mk_list(&[cur])?;
        let gfp = fingerprint_goal(&arena, goal_list);

        let mut keep = guard(cap::Vec::new(), alloc);
        with alloc = alloc {
            filter_n::<LANES, _>(&gfp, columns, |i| keep.0.try_push(i).map_err(|e| SolveError::Allocation(e.why)))?;
        }
        assert_eq!(keep.0.as_slice(), &[512, 650], "deep ground hash must keep only U512 and wildcard UInt<U, B>");

        // Causal control (Rule 23): without the deep ground bytes `16..20`, all 324 even UInts >= 2 collide.
        let mut shallow_gfp = gfp;
        shallow_gfp[16..20].fill(0);
        let mut count = 0;
        filter_n::<LANES, SolveError>(&shallow_gfp, columns, |_| {
            count += 1;
            Ok(())
        })?;
        assert!(count > 300, "control must prove shallow bytes alone pass >300 colliding even UInts, got {count}");
        Ok(())
    }
}
