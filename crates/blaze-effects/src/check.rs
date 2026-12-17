//! A summary judged at its root, then checked against what is declared, and a value passed to a
//! bounded parameter checked against the bound; each refusal names the word and its chain.
//!
//! **The root's judgement.** `state` through parameter `j` by hops `m` is the caller's business
//! only when `m` joined with the parameter's own first hop is `Shared`: memory reached only by
//! `&mut`, `Box` or by value is the caller's to hand over exclusively, and the signature says so
//! (`fn bump(x: &mut u32)` is pure). A `&RefCell` parameter's interior is shared: mutating it is
//! `state`. A closure's environment is its parameter 0 (`&Self` for `Fn`, by value for
//! `FnOnce`): what it captures by shared reference and mutates is `state` the same way.
#![blaze::sans_io]

use blaze_own::cap::{BTreeMap, BTreeSet, Vec};
use blaze_own::{Alloc, LinearGuard};
use blaze_ty::effect_ty::{EFFECT_BITS, EffectError, EffectSet, check_exact_effects};

use crate::guard;
use crate::facts::{Mode, Target};
use crate::scan::{BoundArg, Cause, Via, Witness};
use crate::solve::Summary;

/// A summary as its root sees it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Judged<I> {
    pub row: EffectSet,
    /// The first site of each word (`state` through the parameter that made it count).
    pub witness: [Option<Witness<I>>; EFFECT_BITS],
}

/// Judges `summary` at its root.
pub fn judge<I: Copy + Ord>(summary: &Summary<I>) -> Judged<I> {
    let mut row = summary.row;
    let mut witness = summary.witness;
    if !row.contains(EffectSet::STATE) {
        let shared = summary.via.iter().filter(|v| {
            let first = match summary.hops.get(crate_usize(v.param)) {
                // A pointer parameter: its type's hop.
                Some(Some(h)) => *h,
                // Passed by value: the caller handed it over.
                Some(None) => Mode::Excl,
                // A parameter the summary does not know: held as shared, never assumed owned.
                None => Mode::Shared,
            };
            v.mode.join(first) == Mode::Shared
        });
        if let Some(v) = shared.min_by_key(|v| via_key(**v)) {
            row = row.union(EffectSet::STATE);
            if let Some(slot) = EffectSet::STATE.first().and_then(|i| witness.get_mut(i)) {
                *slot = Some(v.witness);
            }
        }
    }
    Judged { row, witness }
}

// External summaries can repeat a parameter. Follow its strongest path, breaking
// ties by site and cause so the root and the chain agree on the same witness.
pub(crate) fn via_key<I: Copy + Ord>(v: Via<I>) -> impl Ord {
    (v.param, core::cmp::Reverse(v.mode), v.witness.at.lo, v.witness.at.hi, v.witness.cause)
}

fn crate_usize(n: u32) -> usize {
    blaze_int::Cast::<u32, usize>::widen(n)
}

/// What an item declares.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Declared {
    /// `#[blaze::expect(..)]`: exactly these words (a stale word is an error too).
    Exact(EffectSet),
    /// The absences (`pure`, `noalloc`, `nopanic`, `nonblocking`), intersected: at most these.
    Bound(EffectSet),
}

impl Declared {
    /// The legacy absences as one bound, `None` when none is written. `pure` is
    /// [`EffectSet::PURE_BOUND`] (no `state`, no `block`; D227); `noalloc`, `nopanic` and
    /// `nonblocking` each take one word away.
    pub fn from_marks(pure: bool, noalloc: bool, nopanic: bool, nonblocking: bool) -> Option<Declared> {
        if !(pure || noalloc || nopanic || nonblocking) {
            return None;
        }
        let mut drop = EffectSet::PURE;
        if noalloc {
            drop = drop.union(EffectSet::ALLOC);
        }
        if nopanic {
            drop = drop.union(EffectSet::PANIC);
        }
        if nonblocking {
            drop = drop.union(EffectSet::BLOCK);
        }
        let base = if pure { EffectSet::PURE_BOUND } else { EffectSet::HOST_ALL };
        Some(Declared::Bound(base.difference(drop)))
    }
}

/// A declaration the body does not keep.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Violation<I> {
    pub error: EffectError,
    /// The first word in error, and its witness (`None` for a stale `expect` word: no site has it).
    pub word: EffectSet,
    pub witness: Option<Witness<I>>,
}

/// Checks `judged` against `declared`.
pub fn check_declared<I: Copy>(judged: &Judged<I>, declared: Declared) -> Result<(), Violation<I>> {
    // `DEVICE` execution forbids host-only effects (`alloc`, `block`, `suspend`).
    let device_viol = match declared {
        Declared::Exact(row) => row.union(judged.row).device_violations(),
        Declared::Bound(_) => judged.row.device_violations(),
    };
    if !device_viol.is_pure() {
        let error = EffectError::UndeclaredEffects { missing: device_viol };
        let (word, witness) = match device_viol.first().and_then(|i| EffectSet::bit(i).map(|b| (i, b))) {
            Some((i, b)) if judged.row.contains(b) => (b, judged.witness.get(i).copied().flatten()),
            Some((_, b)) => (b, None),
            None => (EffectSet::PURE, None),
        };
        return Err(Violation { error, word, witness });
    }
    let error = match declared {
        Declared::Exact(row) => match check_exact_effects(row, judged.row) {
            Ok(()) => return Ok(()),
            Err(e) => e,
        },
        Declared::Bound(bound) => {
            let missing = judged.row.difference(bound);
            if missing.is_pure() {
                return Ok(());
            }
            EffectError::UndeclaredEffects { missing }
        }
    };
    let set = match error {
        EffectError::UndeclaredEffects { missing } => missing,
        EffectError::UnfulfilledEffects { extra } => extra,
        EffectError::FnPtrEffectMismatch { found, .. } => found,
        EffectError::FnHeaderIncompatible => EffectSet::PURE,
    };
    // The first word in error; a word the body has carries its site, a stale one none.
    let (word, witness) = match set.first().and_then(|i| EffectSet::bit(i).map(|b| (i, b))) {
        Some((i, b)) if judged.row.contains(b) => (b, judged.witness.get(i).copied().flatten()),
        Some((_, b)) => (b, None),
        None => (EffectSet::PURE, None),
    };
    Err(Violation { error, word, witness })
}

/// One step of a refusal's chain: the body it is in, and the site.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Step<I> {
    pub body: I,
    pub witness: Witness<I>,
}

/// The chain of `word` from `root`'s witness down to the primitive, through each callee's
/// summary (`summary` looks one up); ends at a site the body has itself, at a row, at an unseen
/// call, at recursion, or at a body met twice.
pub fn chain<'s, I: Copy + Ord + 's>(
    root: I,
    first: Witness<I>,
    word: usize,
    summary: impl Fn(I) -> Option<&'s Summary<I>>,
) -> Vec<Step<I>> using alloc: Alloc<'_> {
    let mut steps = guard(Vec::<Step<I>>::new(), alloc);
    let mut seen = guard(BTreeSet::new(), alloc);
    let mut body = root;
    let mut at = first;
    while seen.insert(body) {
        steps.push(Step { body, witness: at });
        let Cause::Call { callee, via } = at.cause else { break };
        let Some(s) = summary(callee) else { break };
        let next = match via {
            None => s.witness.get(word).copied().flatten(),
            Some(p) => s.via.iter().filter(|v| v.param == p)
                .min_by_key(|v| via_key(**v)).map(|v| v.witness),
        };
        let Some(next) = next else { break };
        body = callee;
        at = next;
    }
    LinearGuard::dismiss(steps)
}

/// A value passed to a bounded parameter that does more than the bound allows.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ArgViolation<I> {
    pub arg: BoundArg<I>,
    /// The words the value has beyond the bound, and the first one's witness inside the value's
    /// body (`None` for a row or an unseen value: the call site is the witness).
    pub extra: EffectSet,
    pub witness: Option<Witness<I>>,
}

/// Checks each value passed to a bounded parameter (`#[blaze::pure] F`): its body's judged
/// summary, its row, or every word when it is unseen, against the bound. `summary` looks up a
/// settled summary; a body with none yet is an error of the driver's order (it solves the
/// values first), returned as `Err(inst)`.
pub fn check_bound_args<'s, I: Copy + Ord + 's>(
    args: &[BoundArg<I>],
    summary: impl Fn(I) -> Option<&'s Summary<I>>,
) -> Result<Vec<ArgViolation<I>>, I> using alloc: Alloc<'_> {
    let mut out = guard(Vec::new(), alloc);
    let mut judged = guard(BTreeMap::<I, Judged<I>>::new(), alloc);
    // Canonicalize before lookup so even the first missing summary is deterministic.
    let mut ordered = guard(Vec::<BoundArg<I>>::new(), alloc);
    ordered.extend_from_slice(args);
    ordered.sort_unstable_by_key(|a| (a.at.lo, a.at.hi, a.arg, a.bound, a.value));
    for a in ordered.iter() {
        let (row, witness) = match a.value {
            Target::Body(i) | Target::Allocator(i) => {
                let j = match judged.get(&i) {
                    Some(j) => *j,
                    None => {
                        let Some(s) = summary(i) else { return Err(i) };
                        let j = judge(s);
                        let _previous = judged.insert(i, j);
                        j
                    }
                };
                (j.row, Some(j.witness))
            }
            Target::Row { row, .. } => (row, None),
            Target::Unseen(_) => (EffectSet::HOST_ALL, None),
        };
        // A broad bound cannot legalize host operations in device code.
        let extra = row.difference(a.bound).union(row.device_violations());
        if extra.is_pure() {
            continue;
        }
        let w = match (witness, extra.first()) {
            (Some(ws), Some(i)) => ws.get(i).copied().flatten(),
            (None, _) | (Some(_), None) => None,
        };
        out.push(ArgViolation { arg: *a, extra, witness: w });
    }
    Ok(LinearGuard::dismiss(out))
}
