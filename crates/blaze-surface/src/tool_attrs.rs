//! Tool attributes: the namespaces whose attributes are inert ([`TOOLS`]), and the one table of
//! the `blaze::` attributes this build knows ([`KNOWN`]), each with the stage that reads it.
//!
//! Rust's rules, which this follows (the Reference, "Attributes", "Tool attributes"): an
//! attribute whose path starts with a tool's name (`rustfmt`, `clippy`, `diagnostic`, a
//! `#![register_tool(..)]`'s) is inert, is never looked up as a macro, and the compiler checks
//! none of it: an unknown `#[clippy::x]` is not an error. A plain attribute nobody defines is
//! (`cannot find attribute `x` in this scope`), and so is a path attribute whose first segment
//! is neither a tool nor a crate or module (`#[foo::bar]`: the path does not resolve).
//!
//! blaze is a tool that is always registered, as `rustfmt` and `clippy` are: `#[blaze::x]` is
//! inert, kept on its item's record as written (the lowered form's attribute rows: an
//! item-relative path range and token range), never a macro and never a refusal. Unlike
//! rustc for its tools, blaze knows its own namespace: a name that is not in [`KNOWN`] is one
//! advice-level finding naming it, with the nearest known name ([`classify`]). A known name is
//! in one [`State`]: unchecked (recorded, and the commands say so with one counted note, never
//! as if it were checked), checked by a stage, or removed (an error whose fix deletes it).

use blaze_own::Int;

/// The tool namespaces, sorted: an attribute path of two or more segments whose first segment
/// is one of these is inert.
pub const TOOLS: [&str; 7] = ["blaze", "clippy", "diagnostic", "miri", "rust_analyzer", "rustdoc", "rustfmt"];

/// blaze's own tool namespace.
pub const BLAZE: &str = "blaze";

/// A stage of blaze that reads attributes: the lanes of the extensions ledger
/// (docs/plan/design/extensions.md, section 5).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Stage {
    /// The effect summary and its row (`noalloc`, `pure`, `sans_io`, ..).
    Effects,
    /// Linear values, early drop, handles.
    Ownership,
    /// Comptime and reflection: marks, `memo`, `cache`.
    Comptime,
    /// A crate's syntax bits, read by the outline and the checker.
    Syntax,
    /// The solver's facts on traits and impls: `sealed`, specialization.
    Traits,
    /// Theorems, contracts, invariants.
    Proofs,
    /// Code generation: multiversioning, SIMD, autodiff.
    Codegen,
}

/// What this build does with a known `blaze::` attribute.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    /// Known, unchecked: recorded on its item, read by no stage. The commands count it in their
    /// one note, so it never reads as checked.
    Unchecked,
    /// Checked by this stage.
    Checked(Stage),
    /// Removed from the language: each use is an error whose fix deletes it; `why` says what
    /// enforces it now (a bstd capability in the signature, ..).
    Removed { why: &'static str },
}

/// One `blaze::` attribute this build knows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KnownAttr {
    /// The name after `blaze::`.
    pub name: &'static str,
    pub state: State,
    /// The stage meant to read it (the ledger's lane).
    pub planned: Stage,
}

const fn known(name: &'static str, planned: Stage) -> KnownAttr {
    KnownAttr { name, state: State::Unchecked, planned }
}

/// Every `blaze::` attribute this build knows, sorted by name. When a stage starts
/// checking an attribute or removes it, update its `state` here.
pub const KNOWN: [KnownAttr; 76] = {
    use Stage::{Codegen, Comptime, Effects, Ownership, Proofs, Syntax, Traits};
    [
        known("answers_request", Effects),
        known("arbitrary_ints", Syntax),
        // An options struct (AGENTS.md rule 83, D126): checked by the body check's `args-inline`
        // (blaze-typeck rules/args_inline.rs), read from the ADT's head (front2 heads.rs).
        KnownAttr { name: "args", state: State::Checked(Syntax), planned: Syntax },
        known("attr", Comptime),
        // Marks a `bstd` comptime-reflection implementation of an automatic structural trait
        // (`Debug`, `PartialEq`, `Eq`, `Hash`, `Clone`, `Copy`) for Blaze-edition all-`pub` structs.
        KnownAttr { name: "auto_pub_struct", state: State::Checked(Traits), planned: Traits },
        known("bits", Syntax),
        // `#![blaze::bound_root = "<why>"]`: a file that makes root allocators by design (the
        // scheduler's task frames); blaze-lint `freestanding-bound` reads it (rules.rs FILE_MARKS).
        known("bound_root", Effects),
        known("bounded_turn", Effects),
        known("cache", Comptime),
        known("canonical_cbor", Comptime),
        known("capabilities", Effects),
        // Sans-IO capability firewall (`#[blaze::capability]` on ADTs): checked by
        // `capability-in-sans-io` (blaze-typeck rules/capability.rs), read from `AdtRow::capability`.
        KnownAttr { name: "capability", state: State::Checked(Ownership), planned: Ownership },
        known("checkfree", Proofs),
        // Coarse/graph-level key type (`#[blaze::coarse_key]` on structs/enums/type aliases):
        // forbidden directly or transitively in `#[blaze::item_query]` parameters
        // (`blaze-typeck` rules/capability.rs, `TypeAttrs::COARSE_KEY`).
        KnownAttr { name: "coarse_key", state: State::Checked(Ownership), planned: Ownership },
        // Globally coherent trait (`#[blaze::coherent]` on traits): never overridable via `with`
        // scoped trait instances or `#[blaze::scoped_impl]` (Rule 1).
        KnownAttr { name: "coherent", state: State::Checked(Traits), planned: Traits },
        // `linear`, `consumes`, `holds` and `must_handle` (linear.md, errors-must-be-handled.md
        // phase 2): checked by the borrow check's linearity pass (front2 borrow_linear.rs over
        // borrow lowering linear.rs), read from `AdtRow::linear` and `FnQualifiers::consumes`.
        // Not checked yet, by name in linear.md "Status": rule 4's generic instantiation (a
        // marked value moved into a call is consumed, whatever the callee does), rule 6's
        // abandonment, rule 7's impl exemption, closure and `async` bodies (refused).
        KnownAttr { name: "consumes", state: State::Checked(Ownership), planned: Ownership },
        known("contract_test", Proofs),
        // Opt-in checked complexity contract (`#[blaze::cost(...)]` on fns and loops): checked by
        // the body check's `cost-contract` (blaze-typeck rules/cost.rs), read from `FnHead::cost`.
        KnownAttr { name: "cost", state: State::Checked(Proofs), planned: Proofs },
        known("differentiable", Codegen),
        // `#![blaze::driver]`: the thin driver over a sans-IO core, which holds the handles and
        // does the IO the core asks for (D170 C5; blaze-lint `RootMarks`, `sans-io-core`).
        known("driver", Effects),
        known("drop", Ownership),
        // TraitFlags::DROP_WITH identifies the trait for contextual teardown.
        KnownAttr { name: "drop_with", state: State::Checked(Ownership), planned: Ownership },
        known("early_drop", Ownership),
        known("edition", Syntax),
        known("effects", Effects),
        known("error_unions", Syntax),
        // MarksReader reads exact rows and bounds on functions and type parameters.
        KnownAttr { name: "expect", state: State::Checked(Effects), planned: Effects },
        // Inert generational handle token (`#[blaze::handle]` on ADTs): allowed inside
        // `#![blaze::sans_io]` ADTs and checked by `capability-in-sans-io` to store no
        // `#[blaze::capability]` fields (blaze-typeck rules/capability.rs, `AdtRow::handle`).
        KnownAttr { name: "handle", state: State::Checked(Ownership), planned: Ownership },
        known("handles", Ownership),
        KnownAttr { name: "holds", state: State::Checked(Ownership), planned: Ownership },
        // `#![blaze::host_glue]`: a file that selects the host's own system calls; blaze-lint
        // `host-target-fact` reads it (rules.rs FILE_MARKS).
        known("host_glue", Effects),
        // Hot-reloadable state root struct (`#[blaze::hot_state]`): lowered into a deterministic
        // `HotTypeSchema` record (`blaze-build::hot_schema`) agreeing bit-for-bit with comptime
        // reflection (`bstd::reflect::type_schema_hash_u128::<T>()`).
        KnownAttr { name: "hot_state", state: State::Checked(Comptime), planned: Comptime },
        // `#[blaze::immovable]` on ADTs: address-stable immovable value that may be constructed
        // in place (`let x = ...` or via `&out T`) and borrowed (`&T`/`&mut T`), never moved
        // after initialization (`blaze-typeck` rules/immovable.rs, `AdtFlags::IMMOVABLE`).
        KnownAttr { name: "immovable", state: State::Checked(Ownership), planned: Ownership },
        known("invariant", Proofs),
        // Item-grained query function (`#[blaze::item_query]` on fns): checked by
        // `coarse-key-in-item-query` (`blaze-typeck` rules/capability.rs, `TypeAttrs::ITEM_QUERY`)
        // to reject any `#[blaze::coarse_key]` parameter directly or transitively.
        KnownAttr { name: "item_query", state: State::Checked(Effects), planned: Effects },
        KnownAttr { name: "linear", state: State::Checked(Ownership), planned: Ownership },
        known("lock_checked", Effects),
        // `#[blaze::lock_exception(tried = "published"|"gathered"|"claimed", why = "..")]` on
        // the statement, field, static, const or item that constructs a lock: which D179 shape
        // it was tried as and why that failed (blaze-lint `lock-without-reason` reads it).
        known("lock_exception", Effects),
        known("mark", Comptime),
        // Compile-time suspended state size ceiling (`#[blaze::max_state_bytes(N)]` on `.do`
        // workflows): enforced by `blaze_lir::coroutine_machine::split_machine_bounded`.
        KnownAttr { name: "max_state_bytes", state: State::Checked(Effects), planned: Effects },
        known("may", Effects),
        known("may_suspend", Effects),
        known("memo", Comptime),
        known("multiversion", Codegen),
        KnownAttr { name: "must_handle", state: State::Checked(Ownership), planned: Ownership },
        // Suppresses automatic structural trait impls (`Debug`, `PartialEq`, `Eq`, `Hash`, `Clone`,
        // `Copy`) on Blaze-edition all-`pub` structs (`#[blaze::no_auto(Copy, Hash)]`).
        KnownAttr { name: "no_auto", state: State::Checked(Traits), planned: Traits },
        KnownAttr { name: "noalloc", state: State::Checked(Effects), planned: Effects },
        KnownAttr { name: "nonblocking", state: State::Checked(Effects), planned: Effects },
        KnownAttr { name: "nopanic", state: State::Checked(Effects), planned: Effects },
        known("norefcount", Ownership),
        known("pairs_with", Effects),
        known("pattern_types", Syntax),
        // Compiler-verified plain-old-data invariant (`#[blaze::pod]` on structs): requires
        // `#[repr(C)]` or `#[repr(transparent)]`, zero padding bytes, all bit patterns valid,
        // no pointers/references, no `Drop`, and no interior mutability (`blaze-typeck` rules/pod_check.rs).
        KnownAttr { name: "pod", state: State::Checked(Proofs), planned: Proofs },
        known("policy", Effects),
        known("program_lifetime", Effects),
        // `#[blaze::proof(<pred>)]`: canonical machine-checked proof obligation discharging an
        // `unsafe` block or `unsafe impl` (verified by `blaze prove`, checked by `blaze-lint`
        // `unproven-unsafe`).
        known("proof", Proofs),
        // `#[blaze::provide]` on `Provide<C>`: capability coercion trait supplying `using` params.
        KnownAttr { name: "provide", state: State::Checked(Ownership), planned: Ownership },
        // Pure function (`#[blaze::pure]` on fns): checked by effect analysis (`TypeAttrs::PURE`).
        KnownAttr { name: "pure", state: State::Checked(Effects), planned: Effects },
        known("query", Proofs),
        known("records", Syntax),
        // Comptime field reflection (`#[blaze::reflect]` on structs/records): emits deterministic
        // field metadata (`name`, `index`, `offset`, `size`, `align`, `ty_name`, `type_tag`) for
        // `inline for`, `bstd::ecs::reflect`, and zero-copy schema derivation (`TypeAttrs::REFLECT`).
        KnownAttr { name: "reflect", state: State::Checked(Comptime), planned: Comptime },
        known("renders_positions", Effects),
        known("sans_io", Effects),
        // Scoped behavioral trait impl (`#[blaze::scoped_impl]` on impls): bypasses global orphan
        // rules for non-intrinsic/non-coherent traits and is never selected globally (only via `with`).
        KnownAttr { name: "scoped_impl", state: State::Checked(Traits), planned: Traits },
        known("sealed", Traits),
        known("simd", Codegen),
        // Structure-of-Arrays layout (`#[blaze::soa]` on structs): backed directly by
        // `blaze_ty::soa_ty::SoaLayoutPlan` (arbitrary arity + `bool` bit-packing) and
        // `blaze_typeck::rules::soa_bounds::SoaLenEnv` bounds-check elision (`TypeAttrs::SOA`).
        KnownAttr { name: "soa", state: State::Checked(Comptime), planned: Comptime },
        known("specialization", Traits),
        known("specialization_trait", Traits),
        // `#![blaze::spelling_table = "<why>"]`: a file of spellings the language itself defines;
        // blaze-lint `path-by-spelling` reads it (rules.rs FILE_MARKS).
        known("spelling_table", Syntax),
        // Declared syscall set (`#[blaze::syscalls(...)]` on driver/capability items): checked
        // against inferred syscall effects (`blaze-typeck` capability/syscall policy).
        KnownAttr { name: "syscalls", state: State::Checked(Effects), planned: Effects },
        known("theorem", Proofs),
        // `#[blaze::trust(unsafe, reason = "..")]`: canonical irreducible FFI or hardware trust
        // boundary discharging `blaze::unproven_unsafe` and audited by `blaze prove --tcb-audit`.
        known("trust", Effects),
        known("uniq", Syntax),
        known("views", Syntax),
        // Compiler-verified all-zeroes bit-pattern validity (`#[blaze::zeroable]` on ADTs):
        // every field must permit the all-zero bit pattern (`blaze-typeck` rules/pod_check.rs).
        KnownAttr { name: "zeroable", state: State::Checked(Proofs), planned: Proofs },
    ]
};

// Both indices in BlazeAttr come from KNOWN. Every index must fit without clipping.
const _: () = assert!(KNOWN.len() <= 65_536);

/// What the name after `blaze::` is to this build.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlazeAttr {
    /// `KNOWN[index]`.
    Known(u16),
    /// No attribute this build knows; `nearest`: the index in [`KNOWN`] of the known name within
    /// edit distance 2 of it, the closest (the first in the table on a tie), when there is one.
    Unknown { nearest: Option<u16> },
}

/// The largest edit distance [`classify`] suggests a known name at.
pub const NEAREST_DISTANCE: usize = 2;

/// Reads `name`, the segment after `blaze::` (one segment: `blaze::a::b` passes `a::b`, which no
/// known name equals).
pub fn classify(name: &str) -> BlazeAttr {
    if let Ok(i) = KNOWN.binary_search_by(|k| k.name.cmp(name)) {
        return BlazeAttr::Known(i.saturate::<u16>());
    }
    let mut nearest: Option<(usize, u16)> = None;
    for (i, k) in (0u16..=u16::MAX).zip(KNOWN.iter()) {
        let Some(d) = distance_within(name.as_bytes(), k.name.as_bytes(), NEAREST_DISTANCE) else {
            continue;
        };
        if nearest.map_or(true, |(best, _)| d < best) {
            nearest = Some((d, i));
        }
    }
    BlazeAttr::Unknown { nearest: nearest.map(|(_, i)| i) }
}

/// The longest name [`distance_within`] compares; a longer one has no nearest name.
const LONGEST: usize = 40;

/// The Levenshtein distance of `a` and `b` (bytes) when it is at most `bound`; `None` past it,
/// or when either is longer than [`LONGEST`]. Two rows on the stack, no allocation.
fn distance_within(a: &[u8], b: &[u8], bound: usize) -> Option<usize> {
    if a.len() > LONGEST || b.len() > LONGEST || a.len().abs_diff(b.len()) > bound {
        return None;
    }
    let mut prev = [0usize; LONGEST + 1];
    let mut cur = [0usize; LONGEST + 1];
    for (j, slot) in prev.iter_mut().enumerate().take(b.len() + 1) {
        *slot = j;
    }
    for (i, &ca) in a.iter().enumerate() {
        cur[0] = i + 1;
        for (j, &cb) in b.iter().enumerate() {
            let swap = usize::from(ca != cb);
            cur[j + 1] = (prev[j] + swap).min(prev[j + 1] + 1).min(cur[j] + 1);
        }
        core::mem::swap(&mut prev, &mut cur);
    }
    let d = prev[b.len()];
    (d <= bound).then_some(d)
}

#[cfg(test)]
mod tests {
    use super::{BlazeAttr, KNOWN, KnownAttr, Stage, State, classify};

    #[test]
    fn known_table_is_sorted_and_unique() {
        assert!(KNOWN.windows(2).all(|w| w[0].name < w[1].name), "KNOWN must stay sorted and unique");
    }

    #[test]
    fn max_state_bytes_and_syscalls_are_checked_effects_attrs() {
        for name in ["max_state_bytes", "syscalls"] {
            let BlazeAttr::Known(idx) = classify(name) else {
                panic!("expected `blaze::{name}` to classify as Known");
            };
            assert_eq!(
                KNOWN[usize::from(idx)],
                KnownAttr { name, state: State::Checked(Stage::Effects), planned: Stage::Effects },
            );
        }
    }

    #[test]
    fn ownership_effect_and_proof_marks_report_their_checking_stage() {
        let cases = [
            ("coarse_key", Stage::Ownership),
            ("consumes", Stage::Ownership),
            ("drop_with", Stage::Ownership),
            ("expect", Stage::Effects),
            ("item_query", Stage::Effects),
            ("linear", Stage::Ownership),
            ("noalloc", Stage::Effects),
            ("nonblocking", Stage::Effects),
            ("nopanic", Stage::Effects),
            ("pod", Stage::Proofs),
            ("pure", Stage::Effects),
            ("zeroable", Stage::Proofs),
        ];
        for (name, stage) in cases {
            let BlazeAttr::Known(idx) = classify(name) else {
                panic!("expected `blaze::{name}` to classify as Known");
            };
            assert_eq!(
                KNOWN[usize::from(idx)],
                KnownAttr { name, state: State::Checked(stage), planned: stage },
            );
        }
    }

    #[test]
    fn hot_state_reflect_and_soa_are_checked_comptime_attrs() {
        for name in ["hot_state", "reflect", "soa"] {
            let BlazeAttr::Known(idx) = classify(name) else {
                panic!("expected `blaze::{name}` to classify as Known");
            };
            assert_eq!(
                KNOWN[usize::from(idx)],
                KnownAttr { name, state: State::Checked(Stage::Comptime), planned: Stage::Comptime },
            );
        }
    }

    #[test]
    fn canonical_proof_and_trust_attrs_are_registered_without_legacy_drift() {
        let BlazeAttr::Known(proof_idx) = classify("proof") else {
            panic!("expected `blaze::proof` to classify as Known");
        };
        assert_eq!(
            KNOWN[usize::from(proof_idx)],
            KnownAttr { name: "proof", state: State::Unchecked, planned: Stage::Proofs },
        );
        let BlazeAttr::Known(trust_idx) = classify("trust") else {
            panic!("expected `blaze::trust` to classify as Known");
        };
        assert_eq!(
            KNOWN[usize::from(trust_idx)],
            KnownAttr { name: "trust", state: State::Unchecked, planned: Stage::Effects },
        );
        for stale in ["proved", "trusted_axiom", "unsafe_proved"] {
            assert!(
                matches!(classify(stale), BlazeAttr::Unknown { .. }),
                "stale legacy attribute `blaze::{stale}` must not remain in KNOWN",
            );
        }
    }

    #[test]
    fn auto_pub_struct_and_no_auto_are_checked_traits_attrs() {
        for name in ["auto_pub_struct", "no_auto"] {
            let BlazeAttr::Known(idx) = classify(name) else {
                panic!("expected `blaze::{name}` to classify as Known");
            };
            assert_eq!(
                KNOWN[usize::from(idx)],
                KnownAttr { name, state: State::Checked(Stage::Traits), planned: Stage::Traits },
            );
        }
    }
}
