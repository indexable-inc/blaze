//! Moves out of a `match` by tests' scrutinee (walk/matches.rs): `match w { W(P(s), _) => s, .. }`
//! where `s` needs drop. Rules from the Reference:
//! - "Patterns", "Identifier patterns": "By default, identifier patterns bind a variable to a
//!   copy of or move from the matched value depending on whether the matched value implements
//!   `Copy`." A by-value binding of a part that needs drop (never `Copy`) moves that part.
//! - "Destructors": "When an initialized variable or temporary goes out of scope, its
//!   destructor is run"; "If a variable has been partially initialized, only its initialized
//!   fields are dropped"; drop glue: "The fields of a struct are dropped in declaration order.
//!   The fields of the active enum variant are dropped in declaration order. The fields of a
//!   tuple are dropped in order. The elements of an array ... are dropped from the first
//!   element to the last."
//! - "Destructors", "Temporary scopes": the temporary scope of an expression is "the smallest
//!   scope that contains the expression and is one of" a list that does not name a `match`
//!   scrutinee, so a temporary scrutinee lives to the end of its statement
//!   (walk/temps.rs `hold_temp` and `Task::TempEnd`), dropped then, minus what an arm moved.
//!
//! Built: each moved part is a path of steps from the scrutinee (a struct or tuple field, an
//! enum variant's field, an array element) with a bit in a 64-bit word of the scrutinee's
//! owner, set while the part is held. A local's word is its field flags (walk.rs `Owned::rest`,
//! set at its `let` and on every assignment over it; its own switch's `field_bit`s come first),
//! and it drops at its scope's end; a temporary's word is a slot set at the match's start, and
//! it drops at its statement's end (`Held::Moved`), or with the scope on a `return` or `break`.
//! An arm clears its parts' bits; the drop walks the value's type and drops every part that
//! needs drop and holds no moved part whole, tests the bit of each moved part, and descends
//! only into parts holding a moved one (an enum by its discriminant, read again: the value does
//! not change between the arm's test and its drop). Refused by name: a move out of a type that
//! implements `Drop` (E0509), from behind a reference or inside a slice, a zero-sized part,
//! and more than 64 parts of one value. A guarded arm's moves are held until its guard passed
//! (`Pending`). An or-pattern's alternative moves on its own pass (its bit cleared there); the
//! name's first binding, which every alternative stores into, owns the part at the arm's pass.
//!
//! The same bits serve a move by a place expression (`let a = t.0;`, `move_field`: the local
//! gets its word in `scan_field_moves`) and an assignment over a local's part (`assign_over`:
//! [expr.assign.drop-target]: "It then has the effect of first dropping the value at the
//! assigned place, unless the place is an uninitialized local variable or an uninitialized
//! field of a local variable": the old
//! value drops by its bits, then every bit at or under the place is set again). An assignment
//! is walked once, so a part first moved later inside the same loop is refused (`part_bit`).

use core::alloc::Allocator;

use blaze_lir::builder::MemAttrs;
use blaze_lir::func::{SlotId, SlotKind};
use blaze_lir::{Block, Flags, IntCond, Op, Ty, Value};
use blaze_own::Vec;
use blaze_typeck::{AdjustKind, Expr, ExprId, PNode, PTy, Pat, PatId, UnOp};

use super::{Held, NO_EXPR, Owner, Repr, Shape, V, Walk, malformed, unsupported};
use crate::BuildError;
use crate::coroutine_state::{REST_BITS, REST_BYTES, REST_WORDS};

/// Multi-word partial-move field-flags bitset (`REST_WORDS` × 64 = `REST_BITS` bits).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct FieldBits([u64; REST_WORDS]);

impl FieldBits {
    pub(super) const EMPTY: Self = FieldBits([0; REST_WORDS]);

    pub(super) fn single(bit: u32) -> Self {
        let mut out = Self::EMPTY;
        out.set(bit);
        out
    }

    pub(super) fn is_empty(self) -> bool {
        self.0.iter().all(|&w| w == 0)
    }

    pub(super) fn set(&mut self, bit: u32) {
        let w = (bit / 64) as usize;
        if let Some(word) = self.0.get_mut(w) {
            *word |= 1u64 << (bit % 64);
        }
    }

    pub(super) fn contains(self, bit: u32) -> bool {
        let w = (bit / 64) as usize;
        self.0.get(w).is_some_and(|&word| word & (1u64 << (bit % 64)) != 0)
    }
}

mod boxes;
pub(super) mod env_places;
mod field_scrutinee;
mod struct_update;

/// One step down a value: a struct's or tuple's field (its row of `layout_fields`), a field of
/// an enum's variant `v` (its row), an array's element `k`, a `Box`'s contents (at its data
/// pointer: walk/moves/boxes.rs).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Step {
    Field(u32),
    Variant { v: u32, row: u32 },
    Elem(u32),
    Deref,
}

/// A part moved out of the value whose word is slot `mask`: bit `bit`, its path
/// `steps[start..start + len]`.
#[derive(Clone, Copy)]
pub(super) struct Part {
    mask: SlotId,
    bit: u32,
    start: u32,
    len: u32,
}

/// A match by tests whose scrutinee needs drop and is owned: by a local (its field flags) or
/// as a temporary (`mask`, the match's own word).
#[derive(Clone, Copy)]
pub(super) struct Root {
    m: u32,
    expr: ExprId,
    owner: Owner,
    mask: Option<SlotId>,
    g: PTy,
    /// A scrutinee that is a field of its owning local (`Owner::Local`; `match self.failed`) or
    /// reached through `Box` dereferences from a held temporary (`Owner::Temp`; `if let Pat(x)
    /// = *make_box()`): the steps to it start every moved part's path (field_scrutinee.rs).
    field: Option<ExprId>,
}

/// An effect of a guarded arm's bindings held until its guard passed. The Reference, "Match
/// guards": a by-value binding is moved only after the guard is true; while the guard runs it
/// is a shared reference to its part. So the bindings are stored (the guard reads those
/// bytes), but nothing is owned or taken from the scrutinee yet: a false guard leaves the
/// scrutinee whole for the next arm, and its copies are dropped by no one.
#[derive(Clone, Copy)]
pub(super) enum Pending {
    /// Binding `p` owns its part (`own`).
    Own(PatId),
    /// Every binding of pattern `p` owns its part (`own_pat`, the switch's).
    OwnPat(PatId),
    /// Bits `bits` of bitset `mask` cleared: their parts moved out.
    Clear { mask: SlotId, bits: FieldBits },
    /// Local `x` moved whole by `expr` (`moved`).
    Moved { expr: ExprId, x: PatId },
    /// Local `x`'s runtime drop flag cleared (`set_flag(x, false)`): whole-local move inside
    /// an or-pattern alternative of a guarded arm.
    ClearFlag(PatId),
}

/// Per-expansion pending move slices for a guarded arm whose pattern holds or-patterns.
#[derive(Clone, Copy)]
pub(super) struct AltMoves {
    pub(super) word: SlotId,
    pub(super) ranges_start: u32,
    pub(super) n: u32,
    pub(super) common_from: u32,
}

/// The arm being bound: its pattern, its match's root, and whether it has a guard (its moves
/// are held: `Pending`).
#[derive(Clone, Copy)]
pub(super) struct Cx {
    pat: PatId,
    root: Root,
    guarded: bool,
}

/// An assignment over a local's part (path `steps[start..start + len]`, `len` 0: the whole
/// local) of word `mask`, made by expression `by`: walked before any part moved under it later.
#[derive(Clone, Copy)]
struct Assigned {
    mask: SlotId,
    start: u32,
    len: u32,
    by: ExprId,
}

/// What the moves of a body's matches by tests and field moves keep (one `Walk` field).
pub(super) struct Moves<'x> {
    steps: crate::guarded::Guarded<'x, blaze_own::cap::Vec<Step>>,
    parts: crate::guarded::Guarded<'x, blaze_own::cap::Vec<Part>>,
    roots: crate::guarded::Guarded<'x, blaze_own::cap::Vec<Root>>,
    assigned: crate::guarded::Guarded<'x, blaze_own::cap::Vec<Assigned>>,
    /// For each local field-flags `mask` allocated inside a loop, the innermost `Expr::Loop`
    /// containing its declaration. Any loop at or outside that loop re-declares the local fresh
    /// on each turn, so its back-edge cannot carry a moved-out bit back to an earlier assignment.
    mask_decl_loop: crate::guarded::Guarded<'x, blaze_own::cap::Vec<(SlotId, ExprId)>>,
    cx: Option<Cx>,
    /// The effects guarded arms hold until their guards pass, innermost last.
    pending: crate::guarded::Guarded<'x, blaze_own::cap::Vec<Pending>>,
    /// Per-expansion `(start, end)` slices into `pending` for guarded arms with or-patterns.
    alt_ranges: crate::guarded::Guarded<'x, blaze_own::cap::Vec<(u32, u32)>>,
    /// The first bindings an or-pattern's alternatives moved a part into (each alternative
    /// cleared its own bits on its pass), owned once at the arm's pass (walk/matches.rs
    /// `bind_with`).
    alt_owned: crate::guarded::Guarded<'x, blaze_own::cap::Vec<PatId>>,
    /// The last `Box` whose first adjustment `box_deref_builtin` built: its expression and the
    /// pointer to it. A move out of a temporary unsized box's contents (walk/moves/boxes.rs
    /// `move_temp_unsized_box_contents`) finds the box's held entry by this pointer.
    box_self: Option<(ExprId, Value)>,
    /// Temporary expressions spilled by `Task::Spill` whose types need drop: `(expr, at)`,
    /// used by `move_temp_part` to locate the temporary's `Held` entry across `Box` derefs.
    temp_spills: crate::guarded::Guarded<'x, blaze_own::cap::Vec<(ExprId, (Value, i32))>>,
}

impl<'x> Moves<'x> {
    pub(super) fn new_in(alloc: blaze_own::Alloc<'x>) -> Self {
        Moves {
            steps: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            parts: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            roots: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            assigned: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            mask_decl_loop: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            cx: None,
            pending: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            alt_ranges: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            alt_owned: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            box_self: None,
            temp_spills: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
        }
    }

    fn forget_root(&mut self, m: u32) {
        let mut kept = 0;
        for read in 0..self.roots.0.len() {
            let root = self.roots.0[read];
            if root.m != m {
                self.roots.0[kept] = root;
                kept += 1;
            }
        }
        self.roots.0.truncate(kept);
    }

    /// Reports every slot still referenced by open move roots or a pending temporary box deref.
    pub(super) fn for_each_live_slot(&self, mut f: impl FnMut(SlotId), value_slot: impl Fn(Value) -> Option<SlotId>) {
        for r in self.roots.0.iter() {
            if let Some(s) = r.mask {
                f(s);
            }
        }
        if let Some((_, v)) = self.box_self
            && let Some(s) = value_slot(v)
        {
            f(s);
        }
    }
}

/// A node of a value being dropped: its type, its offset from the value, the length of its
/// path, a part whose path starts with its path (`None`: no part under it), and the switch's
/// field flag that holds it (a local enum's direct field).
#[derive(Clone, Copy)]
struct Node {
    g: PTy,
    off: i32,
    /// The pointer `off` is from, under a `Box`'s contents (`None`: the dropped value's own
    /// place, `at`).
    base: Option<Value>,
    depth: u32,
    rep: Option<u32>,
    field_bit: Option<u32>,
}

#[derive(Clone, Copy)]
enum Do {
    Visit(Node),
    VisitVariant { node: Node, l: u32, row: u32, place: (Value, i32) },
    Begin(Block),
    Jump(Block),
    /// The `dyn` contents of a `Box` of type `g` at `place` (wide pointer at `off`), dropped via
    /// `dyn_glue` only if `bit` of `mask` is still set (otherwise moved out, e.g. `Box<dyn
    /// FnOnce>::call_once`), with `BoxFree` owed on unwind when `free` is true.
    BoxDyn { g: PTy, place: (Value, i32), off: i32, bit: u32, free: bool },
    /// The `Box` of type `g` at `place`, its contents visited: its allocation freed alone.
    BoxFree { g: PTy, place: (Value, i32) },
}

/// A pattern reached while finding a binding's path: the pattern, its type, its parent's
/// index (`u32::MAX` for the root), the step from the parent, and whether its type implements
/// `Drop`.
type Seen = (PatId, PTy, u32, Option<Step>, bool);

const MOVE_OUT: &str = "a binding by value of a part that needs drop, in a match by tests (a move out)";

impl<A: Allocator + Copy> Walk<'_, '_, '_, '_, A> {
    /// Before match `m` by tests (`e`, on `scrutinee`, its value `s` held as `srepr`) tests its
    /// arms: a scrutinee that needs drop is owned. A local (walk/matches.rs `tested_place`
    /// takes its place) moves by its field flags; a temporary joins its statement's
    /// temporaries (`hold_temp`) as `Held::Moved` with a word of its own, all held, and its
    /// place is returned for the arms to test.
    pub(super) fn own_scrutinee(&mut self, m: u32, e: ExprId, scrutinee: ExprId, s: V, srepr: Repr) -> Result<Option<(Value, i32, PTy)>, BuildError> {
        self.moves.forget_root(m);
        let t = self.adjusted_ty(scrutinee)?;
        let g = self.ground_ty(t).map_err(|error| Self::ty_err(scrutinee, error))?;
        if !self.needs_drop(g).map_err(|error| Self::ty_err(scrutinee, error))? {
            return Ok(None);
        }
        if self.adjust_rows(scrutinee).is_empty()
            && let Some(x) = self.local_of(scrutinee)?
            && self.local_is_owned(x)
        {
            with alloc = self.cap_alloc {
                self.moves.roots.0.push(Root { m, expr: e, owner: Owner::Local(x), mask: None, g, field: None });
            }
            return Ok(None);
        }
        // A part of an owned local by fields and `Box` contents (`match self.failed`, `self:
        // Held`; `if let Type::Path(mut ty) = *group.elem`): matched in place, its parts moved
        // by the local's field flags (field_scrutinee.rs). Asked before `scrutinee_in_place`,
        // which takes every dereference as behind a pointer: a box's contents are the box
        // owner's ([expr.move.movable-place]).
        if let Some(x) = self.owned_field_scrutinee(scrutinee)? {
            with alloc = self.cap_alloc {
                self.moves.roots.0.push(Root { m, expr: e, owner: Owner::Local(x), mask: None, g, field: Some(scrutinee) });
            }
            return Ok(None);
        }
        // A place behind a pointer, matched in place: either a temporary's `Box` contents (or a
        // field of them, e.g. `if let Pat(x) = *make_box()`, `match (*make_box()).f { .. }`),
        // which the spilled temporary owns ([expr.move.movable-place]), or a place behind a
        // non-`Box` pointer no one here owns (a by-value binding of a part that needs drop is
        // refused by `move_out`).
        if self.scrutinee_in_place(scrutinee)? {
            if let Some(mask) = self.owned_temp_box_scrutinee(scrutinee)? {
                with alloc = self.cap_alloc {
                    self.moves.roots.0.push(Root { m, expr: e, owner: Owner::Temp, mask, g, field: Some(scrutinee) });
                }
            }
            return Ok(None);
        }
        let (V::Place(p, off), Repr::Agg(_)) = (s, srepr) else {
            return Err(unsupported(scrutinee, "a temporary scrutinee that needs drop held as other than an aggregate (a `Box`), in a match by tests"));
        };
        self.hold_temp(scrutinee, (p, off), srepr)?;
        let slot = self.new_temp_mask((p, off), scrutinee);
        // `hold_temp`'s entry for it (a whole `Held::Rest` at its place) takes the word.
        let held = self.scope_pats.0.iter().rposition(|h| matches!(*h, Held::Rest { at, variant: None, .. } if at == (p, off)));
        let held = held.ok_or(malformed("a held temporary scrutinee missing from its scope"))?;
        self.scope_pats.0[held] = Held::Moved { at: (p, off), g, mask: slot };
        with alloc = self.cap_alloc {
            self.moves.roots.0.push(Root { m, expr: e, owner: Owner::Temp, mask: Some(slot), g, field: None });
        }
        Ok(Some((p, off, g)))
    }

    /// `own_scrutinee`, for an in-place scrutinee reached through `Box` dereferences (and
    /// fields) from a temporary (`*make_box()`, `(*make_box()).f`, `**make_nested()`,
    /// `*(make_struct().bx)`): locates the temporary's `Held` entry via `temp_spills`,
    /// upgrades `Held::Rest` to `Held::Moved` with a partial-move word, and returns
    /// `Ok(Some(Some(mask)))`. Returns `Ok(Some(None))` when a container on the prefix
    /// implements `Drop` (deferred to `move_out` so ref-only arms succeed and by-value moves
    /// report E0509) or when unreachable / the temporary needs no drop. Returns `Ok(None)` when
    /// `scrutinee` is not a temporary `Box` path (behind `&T`, a raw pointer, or a non-`Box`
    /// `Deref`).
    fn owned_temp_box_scrutinee(&mut self, scrutinee: ExprId) -> Result<Option<Option<SlotId>>, BuildError> {
        if !self.adjust_rows(scrutinee).is_empty() {
            return Ok(None);
        }
        let mark = self.moves.steps.0.len();
        let Some((base, _, _, drops, _, has_box)) = self.temp_path_steps(scrutinee, 0)? else {
            return Ok(None);
        };
        self.moves.steps.0.truncate(mark);
        if !has_box {
            return Ok(None);
        }
        if drops {
            return Ok(Some(None));
        }
        let held_at = self.moves.temp_spills.0.iter().rev().find(|&&(b, _)| b == base).map(|&(_, spilled)| spilled);
        let found = held_at.and_then(|held_at| {
            self.scope_pats.0
                .iter()
                .rposition(|h| matches!(*h, Held::Rest { at: a, variant: None, .. } | Held::Moved { at: a, .. } if a == held_at))
                .map(|i| (i, held_at))
        });
        let Some((i, held_at)) = found else {
            let t = self.expr_ty(base)?;
            let g = self.ground_ty(t).map_err(|error| Self::ty_err(base, error))?;
            if !self.live || !self.needs_drop(g).map_err(|error| Self::ty_err(base, error))? {
                return Ok(Some(None));
            }
            return Ok(None);
        };
        let existing = *self.scope_pats.0.get(i).ok_or(malformed("temporary `Box` scrutinee scope entry past scope_pats"))?;
        let mask = match existing {
            Held::Moved { mask, .. } => mask,
            _ => {
                let t = self.expr_ty(base)?;
                let g = self.ground_ty(t).map_err(|error| Self::ty_err(base, error))?;
                let slot = self.new_temp_mask(held_at, base);
                let entry = self.scope_pats.0.get_mut(i).ok_or(malformed("temporary `Box` scrutinee scope entry past scope_pats"))?;
                *entry = Held::Moved { at: held_at, g, mask: slot };
                slot
            }
        };
        Ok(Some(Some(mask)))
    }

    /// `move_out`, for a match whose scrutinee `scrutinee` is reached through `Box` dereferences
    /// (and fields) from a temporary (`Owner::Temp`, `Root::field = Some(scrutinee)`): appends
    /// the steps from the temporary to `scrutinee` root first (`temp_path_steps`), so the
    /// pattern's path (`move_path`, appended next) continues it into one part's path.
    fn temp_scrutinee_prefix(&mut self, scrutinee: ExprId, mask: Option<SlotId>, p: PatId) -> Result<(Option<SlotId>, u32, u32), BuildError> {
        let Some((_, start, len, drops, _, true)) = self.temp_path_steps(scrutinee, 0)? else {
            return Err(malformed("a temporary `Box` scrutinee without its path steps"));
        };
        if drops {
            let keep = usize::try_from(start).map_err(|_| malformed("move step offset past usize"))?;
            self.moves.steps.0.truncate(keep);
            return Err(BuildError::UnsupportedPat {
                pat: p,
                what: "a move out of a field of a type that implements `Drop` (E0509)",
            });
        }
        Ok((mask, start, len))
    }

    /// A parameter whose pattern leaves a part that needs drop unbound (walk/matches/irrefutable.rs
    /// `bind_param`): the argument at `at` (the callee's own copy), of ground type `g`, is owned
    /// as a temporary scrutinee is, the root of `m` (the next match's number, as `bind_let_owned`
    /// takes it): a word of its own, all held, and `Held::Moved` in the innermost drop scope (the
    /// parameters'), pushed before the parameter's bindings so it drops after them. No expression
    /// moves it: its root names the body's root, which no assignment is under before the
    /// parameters are bound (`part_bit`'s loop check never applies).
    /// Allocates a `REST_BYTES`-byte partial-move field-flags bitset slot (align 8).
    pub(super) fn alloc_mask_slot(&mut self) -> SlotId {
        self.b.slot(REST_BYTES, 3, SlotKind::Named)
    }

    /// Writes `fill` to every 64-bit word of field-flags bitset `slot`.
    pub(super) fn store_mask_words(&mut self, slot: SlotId, fill: u64) {
        let fa = self.b.slot_addr(slot);
        let val = self.b.iconst(Ty::I64, u128::from(fill));
        for w in 0..REST_WORDS {
            self.b.store(Flags::NONE, val, fa, (w * 8) as i32, MemAttrs::aligned(3));
        }
    }

    /// Number of direct field bits reserved for enum layout `l` (the maximum field count of any
    /// variant, since an enum holds at most one active variant at runtime).
    pub(super) fn enum_field_base(&self, l: u32) -> u32 {
        self.layouts.0[l as usize].shape.enum_rows().map_or(0, |(first, len)| {
            (0..len).map(|v| self.layout_variants.0[(first + v) as usize].1).max().unwrap_or(0)
        })
    }

    /// Records a temporary aggregate spilled by `Task::Spill` whose type needs drop, so
    /// `move_temp_part` can locate its `Held` entry across `Box` dereferences.
    pub(super) fn note_temp_spill(&mut self, e: ExprId, at: (Value, i32)) {
        with alloc = self.cap_alloc {
            self.moves.temp_spills.0.push((e, at));
        }
    }

    pub(super) fn own_param(&mut self, m: u32, at: (Value, i32), g: PTy) {
        self.moves.forget_root(m);
        let slot = self.alloc_mask_slot();
        self.store_mask_words(slot, u64::MAX);
        with alloc = self.cap_alloc {
            self.scope_pats.0.push(Held::Moved { at, g, mask: slot });
        }
        with alloc = self.cap_alloc {
            self.moves.roots.0.push(Root { m, expr: self.body.root, owner: Owner::Temp, mask: Some(slot), g, field: None });
        }
    }

    /// Allocates and initializes a partial-move field-flags bitset (`Held::Moved::mask`)
    /// for a temporary at `at` (from expression `expr`), naming it as that temporary's `rest`
    /// sub-slot in a laid coroutine state when the flow saves it.
    pub(super) fn new_temp_mask(&mut self, at: (Value, i32), expr: ExprId) -> SlotId {
        let slot = self.alloc_mask_slot();
        if let Some(id) = self.whole_slot(at).and_then(|s| self.slot_identity(s)) {
            self.name_rest(slot, id);
        } else {
            let mut cur = expr;
            while let Ok(Expr::Paren(inner)) = self.expr(cur) {
                cur = inner;
            }
            let role = if matches!(self.expr(cur), Ok(Expr::Await(_))) {
                blaze_typeck::borrow_air::identity::Role::Result
            } else {
                blaze_typeck::borrow_air::identity::Role::Value
            };
            self.name_rest(slot, blaze_typeck::borrow_air::identity::Identity::Temp(cur, role));
        }
        self.store_mask_words(slot, u64::MAX);
        slot
    }

    /// Arm `pat` of match `m` is about to bind (`guarded`: it has a guard): its moves are of
    /// its match's root, if the match owns its scrutinee.
    pub(super) fn move_arm(&mut self, m: u32, pat: PatId, guarded: bool) {
        let root = self.moves.roots.0.iter().rev().find(|r| r.m == m).copied();
        self.moves.cx = root.map(|root| Cx { pat, root, guarded });
    }

    /// The arm's bindings are bound.
    pub(super) fn move_arm_end(&mut self) {
        self.moves.cx = None;
    }

    /// Or-alternative binding `first` (a name's first binding) took a part by value: owned at
    /// the arm's pass (`take_alt_moved`).
    pub(super) fn alt_moved(&mut self, first: PatId) {
        if !self.moves.alt_owned.0.contains(&first) {
            with alloc = self.cap_alloc {
                self.moves.alt_owned.0.push(first);
            }
        }
    }

    /// Whether an alternative moved a part into `first`; forgets it.
    pub(super) fn take_alt_moved(&mut self, first: PatId) -> bool {
        match self.moves.alt_owned.0.iter().position(|&q| q == first) {
            Some(i) => {
                self.moves.alt_owned.0.remove_swap(i);
                true
            }
            None => false,
        }
    }

    /// Binding `p` (of type `g`, needing drop) binds its part by value: the part moves out of
    /// the scrutinee, its bit cleared. Outside a match that owns its scrutinee, refused by name.
    /// `alt`: `p` is an or-alternative's, bound on that alternative's own pass, so its effect is
    /// a store on that path (a field bit cleared, or the whole local's runtime drop flag cleared
    /// via `set_flag`), never a path-blind walk state mutation (`self.init` / `self.definitely_uninit`).
    pub(super) fn move_out(&mut self, p: PatId, g: PTy, alt: bool) -> Result<(), BuildError> {
        let Some(cx) = self.moves.cx else { return Err(BuildError::UnsupportedPat { pat: p, what: MOVE_OUT }) };
        // A guarded arm's move is held until its guard passed (`Pending`).
        if self.repr(g).map_err(|error| Self::pat_ty_err(p, error))? == Repr::None {
            return Err(BuildError::UnsupportedPat { pat: p, what: "a move out of a zero-sized part that needs drop" });
        }
        // A field scrutinee of its owning local (`match self.failed`) or a temporary `Box` path
        // (`if let Pat(x) = *make_box()`): the steps from the owner to it first, the pattern's
        // path after them, one part's path in the owner's word.
        let prefix = match (cx.root.owner, cx.root.field) {
            (Owner::Local(_), Some(s)) => {
                let (mask, start, len) = self.field_scrutinee_prefix(s, p)?;
                Some((Some(mask), start, len))
            }
            (Owner::Temp, Some(s)) => Some(self.temp_scrutinee_prefix(s, cx.root.mask, p)?),
            _ => None,
        };
        let (start, len) = match self.move_path(cx.pat, cx.root.g, p) {
            Ok(path) => path,
            Err(error) => {
                if let Some((_, pstart, _)) = prefix {
                    self.moves.steps.0.truncate(pstart as usize);
                }
                return Err(error);
            }
        };
        let (start, len) = match prefix {
            Some((_, pstart, plen)) => (pstart, plen + len),
            None => (start, len),
        };
        let mask = match (cx.root.owner, prefix) {
            // The local's or temporary's word (`field_path` or `owned_temp_box_scrutinee` found it).
            (_, Some((Some(mask), _, _))) => mask,
            // Dead code or a non-dropping temporary (`ManuallyDrop`): nothing is held to drop.
            (Owner::Temp, Some((None, pstart, _))) => {
                let keep = usize::try_from(pstart).map_err(|_| malformed("move step offset past usize"))?;
                self.moves.steps.0.truncate(keep);
                return Ok(());
            }
            (Owner::Local(x), None) if len == 0 => {
                // The whole local moves (its flag, set by `scan_flags`).
                self.moves.steps.0.truncate(start as usize);
                if alt {
                    if !self.has_drop_flag(x) {
                        return Err(malformed("a whole local moved inside an or-pattern without a drop flag (`scan_flags`)"));
                    }
                    if cx.guarded {
                        return self.arm_effect(Pending::ClearFlag(x), true);
                    }
                    self.set_flag(x, false);
                    return Ok(());
                }
                return self.arm_effect(Pending::Moved { expr: cx.root.expr, x }, cx.guarded);
            }
            (Owner::Local(x), None) => self
                .field_mask(x)
                .ok_or(malformed("a match by tests moving out of a local without field flags (`scan_flags`)"))?,
            (Owner::Temp, None) => cx.root.mask.ok_or(malformed("a temporary scrutinee without its word"))?,
            (Owner::None, None) | (_, Some((None, _, _))) => return Err(malformed("a part moved out of a scrutinee no one owns")),
        };
        // A direct variant field `(v, j)` of a local enum already has its bit in `0..base`
        // (`field_bit`), which both `drop_owned` (on earlier whole-local assignments in a loop)
        // and `drop_tree` (`root_switch`) already test. Clearing that bit directly avoids
        // allocating a new `part_bit` past `base` and lets loops like `output = Some(v); if let
        // Some(v) = output { break v; }` build cleanly without double-drop. A whole local's own
        // layout is asked once: its refusal is the error, never "not an enum" nor a base of 0
        // (its parts' bits would land on its variants').
        let own_l = match (cx.root.owner, prefix) {
            (Owner::Local(_), None) => Some(self.layout(cx.root.g).map_err(|error| Self::pat_ty_err(p, error))?),
            _ => None,
        };
        if len == 1
            && let Some(l) = own_l
            && let Some(Step::Variant { v, row }) = self.moves.steps.0.get(start as usize).copied()
            && let Some((first, _)) = self.layouts.0[l as usize].shape.enum_rows()
            && let (ff, fl) = self.layout_variants.0[(first + v) as usize]
            && row >= ff
            && row < ff + fl
            && let Some(bit) = self.field_bit(l, v, row - ff)?
        {
            self.moves.steps.0.truncate(start as usize);
            return self.arm_effect(Pending::Clear { mask, bits: FieldBits::single(bit) }, cx.guarded);
        }
        // A local enum's switch owns its first `field_bit`s (a whole local's only: a local with
        // a field scrutinee is a struct or tuple, `field_path`'s `Shape::Fields`).
        // Another owner, or a part below a prefix, has no switch bits: its base is 0.
        let base = match own_l {
            Some(l) => self.enum_field_base(l),
            None => 0u32,
        };
        let Some(bit) = self.part_bit(mask, start, len, base, Some(cx.root.expr))? else {
            return Err(BuildError::UnsupportedPat { pat: p, what: "a match moving out more than 256 parts of one value (its bitset)" });
        };
        self.arm_effect(Pending::Clear { mask, bits: FieldBits::single(bit) }, cx.guarded)
    }

    /// Whether the arm being bound holds its moves until its guard passed (`Pending`).
    pub(super) fn holding_moves(&self) -> bool {
        self.moves.cx.is_some_and(|cx| cx.guarded)
    }

    /// Where the effects held for the next guarded arm start: its `Task::ArmMoves`.
    pub(super) fn pending_mark(&self) -> u32 {
        self.moves.pending.0.len() as u32
    }

    /// Where the per-expansion pending slices for the next guarded or-pattern arm start.
    pub(super) fn alt_ranges_mark(&self) -> u32 {
        u32::try_from(self.moves.alt_ranges.0.len()).unwrap_or(u32::MAX)
    }

    /// Records the `(start, end)` pending move slice for one expansion of a guarded or-pattern.
    pub(super) fn push_alt_range(&mut self, start: u32, end: u32) {
        with alloc = self.cap_alloc {
            self.moves.alt_ranges.0.push((start, end));
        }
    }

    /// Applies effect `e` of an arm's bindings now, or with `hold` after its guard passed.
    pub(super) fn arm_effect(&mut self, e: Pending, hold: bool) -> Result<(), BuildError> {
        if hold {
            with alloc = self.cap_alloc {
                self.moves.pending.0.push(e);
            }
            return Ok(());
        }
        match e {
            Pending::Own(p) => self.own(p, true),
            Pending::OwnPat(p) => self.own_pat(p),
            Pending::Clear { mask, bits } => {
                self.clear_bits(mask, bits);
                Ok(())
            }
            Pending::Moved { expr, x } => self.moved(expr, x),
            Pending::ClearFlag(x) => {
                self.set_flag(x, false);
                Ok(())
            }
        }
    }

    /// An arm's guard passed (`Task::ArmMoves`): the effects its bindings held from `from` on
    /// are applied in the order they were bound, at the start of its body. For a guarded arm
    /// whose pattern held or-patterns (`alts`), each expansion's moves are dispatched by
    /// switching on `alts.word` (the expansion index stored by `test_alts`), then the arm's
    /// common effects (outer moves and `Own` for every bound name) are applied once. A guard's
    /// own guarded arms held theirs after `from` and applied them first (the work list is a stack).
    pub(super) fn arm_moves(&mut self, from: u32, alts: Option<AltMoves>) -> Result<(), BuildError> {
        let from = from as usize;
        if from > self.moves.pending.0.len() {
            return Err(malformed("an arm's held moves past the list"));
        }
        let common_from = if let Some(AltMoves { word, ranges_start, n, common_from }) = alts {
            let rs = usize::try_from(ranges_start).map_err(|_| malformed("alt move ranges start past `usize`"))?;
            let n_usize = usize::try_from(n).map_err(|_| malformed("alt move range count past `usize`"))?;
            let re = rs.checked_add(n_usize).ok_or(malformed("alt move ranges overflow"))?;
            let cf = usize::try_from(common_from).map_err(|_| malformed("alt move common_from past `usize`"))?;
            let Some(ranges) = self.moves.alt_ranges.0.get(rs..re) else {
                return Err(malformed("an arm's alt move ranges past the list"));
            };
            if cf > self.moves.pending.0.len() {
                return Err(malformed("an arm's alt move ranges past the list"));
            }
            let any_alt_move = ranges.iter().any(|&(s, e)| s < e);
            if any_alt_move && n_usize > 0 {
                let live = self.live;
                let a = self.b.slot_addr(word);
                let attrs = self.mem(Repr::Int { ty: Ty::I32, signed: false });
                let k = self.b.load(Ty::I32, Flags::NONE, a, 0, attrs);
                let join = self.create();
                let mut blocks = with alloc = self.cap_alloc {
                    crate::guarded::guard(blaze_own::cap::Vec::with_capacity(n_usize), self.cap_alloc)
                };
                for _ in 0..n_usize {
                    with alloc = self.cap_alloc {
                        blocks.0.push(self.create());
                    }
                }
                let mut cases = with alloc = self.cap_alloc {
                    crate::guarded::guard(blaze_own::cap::Vec::with_capacity(n_usize - 1), self.cap_alloc)
                };
                if let Some((&default_blk, rest)) = blocks.0.split_last() {
                    for (j, &blk) in rest.iter().enumerate() {
                        let key = u128::try_from(j).map_err(|_| malformed("alt move case key overflow"))?;
                        with alloc = self.cap_alloc {
                            cases.0.push((key, blk));
                        }
                    }
                    self.switch(k, default_blk, &cases.0);
                }
                for (j, &blk) in blocks.0.iter().enumerate() {
                    let &(s, e) = self.moves.alt_ranges.0.get(rs + j).ok_or(malformed("alt move range missing"))?;
                    self.begin(blk);
                    self.live = live;
                    let s_usize = usize::try_from(s).map_err(|_| malformed("alt move start past `usize`"))?;
                    let e_usize = usize::try_from(e).map_err(|_| malformed("alt move end past `usize`"))?;
                    for i in s_usize..e_usize {
                        let eff = *self.moves.pending.0.get(i).ok_or(malformed("alt move pending missing"))?;
                        self.arm_effect(eff, false)?;
                    }
                    self.jump(join, &[]);
                }
                self.begin(join);
                self.live = live;
            }
            self.moves.alt_ranges.0.truncate(rs);
            cf
        } else {
            from
        };
        for i in common_from..self.moves.pending.0.len() {
            let e = self.moves.pending.0[i];
            self.arm_effect(e, false)?;
        }
        self.moves.pending.0.truncate(from);
        Ok(())
    }

    /// The bit of the part at path `steps[start..start + len]` of the value whose word is
    /// `mask` (`base`: the bits before the parts, a local enum's switch's): the bit of an equal
    /// part already known (the path's steps given back), else a new one; `None` past 64.
    /// `moved_by`: the expression that moves the part out (`None`: an assignment names it). A
    /// NEW part moved under a path an earlier assignment wrote (`assigned`), both inside one
    /// loop, is refused: that assignment, walked first, did not test this part's bit, yet in
    /// the loop's next turn it runs after this move.
    fn part_bit(&mut self, mask: SlotId, start: u32, len: u32, base: u32, moved_by: Option<ExprId>) -> Result<Option<u32>, BuildError> {
        if let Some(q) = self.moves.parts.0.iter().find(|q| q.mask == mask && self.same_path(q.start, q.len, start, len)).copied() {
            self.moves.steps.0.truncate(start as usize);
            return Ok(Some(q.bit));
        }
        let Some(by) = moved_by else { return self.new_part(mask, start, len, base) };
        let decl_loop = self.moves.mask_decl_loop.0.iter().find(|&&(m, _)| m == mask).map(|&(_, l)| l);
        for i in 0..self.moves.assigned.0.len() {
            let a = self.moves.assigned.0[i];
            let under = a.mask == mask
                && a.len <= len
                && self.moves.steps.0[a.start as usize..(a.start + a.len) as usize] == self.moves.steps.0[start as usize..(start + a.len) as usize];
            if under && self.in_one_loop(a.by, by, decl_loop)? {
                self.moves.steps.0.truncate(start as usize);
                return Err(unsupported(
                    by,
                    "a move out of a part of a local that an assignment earlier in the same loop writes over (the assignment would not test the part's bit)",
                ));
            }
        }
        self.new_part(mask, start, len, base)
    }

    /// A new part at path `steps[start..start + len]` of bitset `mask`: its bit, `None` past `REST_BITS`.
    fn new_part(&mut self, mask: SlotId, start: u32, len: u32, base: u32) -> Result<Option<u32>, BuildError> {
        let used = self.moves.parts.0.iter().filter(|q| q.mask == mask).count() as u32;
        let bit = base + used;
        if bit >= REST_BITS {
            self.moves.steps.0.truncate(start as usize);
            return Ok(None);
        }
        with alloc = self.cap_alloc {
            self.moves.parts.0.push(Part { mask, bit, start, len });
        }
        Ok(Some(bit))
    }

    /// Clears bit `bit` of bitset `mask`: its part moved out.
    fn clear_bit(&mut self, mask: SlotId, bit: u32) {
        self.clear_bits(mask, FieldBits::single(bit));
    }

    /// Clears the bits `bits` of bitset `mask`: their parts moved out.
    pub(super) fn clear_bits(&mut self, mask: SlotId, bits: FieldBits) {
        let fa = self.b.slot_addr(mask);
        for (w, &mask_word) in bits.0.iter().enumerate() {
            if mask_word == 0 {
                continue;
            }
            let off = (w * 8) as i32;
            let word = self.b.load(Ty::I64, Flags::NONE, fa, off, MemAttrs::aligned(3));
            let keep = self.b.iconst(Ty::I64, u128::from(!mask_word));
            let left = self.b.binary(Op::And, Flags::NONE, word, keep);
            self.b.store(Flags::NONE, left, fa, off, MemAttrs::aligned(3));
        }
    }

    /// Sets the bits `bits` of bitset `mask`: their parts are initialized again.
    pub(super) fn set_bits(&mut self, mask: SlotId, bits: FieldBits) {
        let fa = self.b.slot_addr(mask);
        for (w, &mask_word) in bits.0.iter().enumerate() {
            if mask_word == 0 {
                continue;
            }
            let off = (w * 8) as i32;
            let word = self.b.load(Ty::I64, Flags::NONE, fa, off, MemAttrs::aligned(3));
            let set = self.b.iconst(Ty::I64, u128::from(mask_word));
            let held = self.b.binary(Op::Or, Flags::NONE, word, set);
            self.b.store(Flags::NONE, held, fa, off, MemAttrs::aligned(3));
        }
    }

    /// Tests whether bit `bit` of bitset `mask` is still set (its part is still held).
    pub(super) fn test_bit(&mut self, mask: SlotId, bit: u32) -> Value {
        let off = ((bit / 64) * 8) as i32;
        let fa = self.b.slot_addr(mask);
        let word = self.b.load(Ty::I64, Flags::NONE, fa, off, MemAttrs::aligned(3));
        let one = self.b.iconst(Ty::I64, 1u128 << (bit % 64));
        let held = self.b.binary(Op::And, Flags::NONE, word, one);
        let zero = self.b.iconst(Ty::I64, 0);
        self.b.icmp(IntCond::Ne, held, zero)
    }

    /// Records the innermost enclosing `loop` (if any) in which a local's field-flags `mask` was
    /// declared, so `in_one_loop` ignores loops that re-declare and reset the local each turn.
    pub(super) fn record_mask_decl_loop(&mut self, mask: SlotId) {
        if let Some(loop_expr) = self.targets.0.iter().rev().find(|t| t.header.is_some()).map(|t| t.expr) {
            with alloc = self.cap_alloc {
                self.moves.mask_decl_loop.0.push((mask, loop_expr));
            }
        }
    }

    /// Pre-registers moved part bits for every `match` scrutinee, field/tuple-field move, and
    /// `Box` deref move rooted at local `p` (of type `g`, with field-flags slot `mask`) so earlier
    /// whole-local or parent assignments in the same loop (e.g. `ignore::walk::Worker::get_work`
    /// and `regex_automata::nfa::thompson::literal_trie::LiteralTrie::compile`) already test those
    /// parts' bits when dropping the overwritten value.
    ///
    /// The local's own layout is asked first and its refusal returned: a guessed field base of 0
    /// would place an enum's part bits over its variant bits.
    #[must_use = "a refused layout of the local is the build's error"]
    pub(super) fn preregister_local_parts(&mut self, p: PatId, g: PTy, mask: SlotId) -> Result<(), BuildError> {
        let own_l = self.layout(g).map_err(|error| Self::pat_ty_err(p, error))?;
        let own_is_enum = self.layouts.0[own_l as usize].shape.enum_rows().is_some();
        let base = self.enum_field_base(own_l);
        let mut pat_stack = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);
        let expr_count = self.body.exprs.len();
        for i in 0..expr_count {
            let eid = ExprId(i as u32);
            match self.expr(eid)? {
                Expr::Field { .. } | Expr::TupleField { .. } => {
                    let adj_kinds = self.checked.adjusts.column::<1>();
                    let mut borrowed = self.adjust_rows(eid).any(|r| matches!(adj_kinds[r], blaze_typeck::AdjustKind::Borrow { .. }));
                    if !borrowed
                        && let Some((up, _)) = self.expr_parent_of(i)
                        && up != NO_EXPR
                    {
                        borrowed = match self.expr(ExprId(up))? {
                            Expr::Ref { .. } => true,
                            Expr::Assign { lhs, .. } | Expr::AssignOp { lhs, .. } => lhs == eid,
                            _ => false,
                        };
                    }
                    if borrowed {
                        continue;
                    }
                    // A field of another local (its place's root, by syntax) is no part of `p`:
                    // nothing of it is asked. A field of `p` that is moved: its type's facts
                    // and its path are asked and each refusal is the build's error (a
                    // `needs_drop` error is never "no drop": that part's bit would be missing
                    // and its value leak).
                    if self.place_root(eid)? != Some(p) {
                        continue;
                    }
                    let et = self.expr_ty(eid)?;
                    let eg = self.ground_ty(et).map_err(|error| Self::ty_err(eid, error))?;
                    let moved = self.needs_drop(eg).map_err(|error| Self::ty_err(eid, error))? && {
                        let el = self.layout(eg).map_err(|error| Self::ty_err(eid, error))?;
                        self.layouts.0[el as usize].size > 0
                    };
                    if !moved {
                        continue;
                    }
                    // `None` from `field_path`: a base behind a pointer, a union or an unsized
                    // tail ends the path, so no part of `p`'s word is moved (steps as they were).
                    let mark = self.moves.steps.0.len();
                    let Some((q, _, start, len, drops)) = self.field_path(eid)? else { continue };
                    if q != p || len == 0 || drops {
                        self.moves.steps.0.truncate(mark);
                        continue;
                    }
                    // `None`: past the bitset, the steps given back; the move itself is refused
                    // by name when it is built (`move_field`).
                    if self.part_bit(mask, start, len, base, None)?.is_none() {
                        self.moves.steps.0.truncate(mark);
                    }
                    continue;
                }
                Expr::Match { scrutinee, arms } => {
                    // The scrutinee through its parentheses (a finite chain: at most every
                    // expression of the body): only a match on `p` itself, unadjusted, moves
                    // its parts.
                    let mut s = scrutinee;
                    let mut on_p = false;
                    for _ in 0..expr_count {
                        if !self.adjust_rows(s).is_empty() {
                            break;
                        }
                        match self.expr(s)? {
                            Expr::Paren(inner) => s = inner,
                            Expr::Local(q) => {
                                on_p = q == p;
                                break;
                            }
                            _ => break,
                        }
                    }
                    if !on_p {
                        continue;
                    }
                    let arm_list = self.body.arms.get(arms.range()).ok_or(malformed("a match's arms past `arms`"))?;
                    for arm_idx in 0..arm_list.len() {
                        let arm_pat = self.body.arms[arms.start as usize + arm_idx].pat;
                        pat_stack.0.clear();
                        with alloc = self.cap_alloc {
                            pat_stack.0.push(arm_pat);
                        }
                        let mut steps = 0usize;
                        while let Some(q) = pat_stack.0.pop() {
                            steps += 1;
                            if steps > self.body.pats.len() + 1 {
                                return Err(malformed("an arm's pattern visits more patterns than the body has (a cycle)"));
                            }
                            match self.pat(q)? {
                                Pat::Bind { ann, sub, .. } => {
                                    let moved = ann.by_ref.is_none() && {
                                        let bt = *self.checked.local_ty.get(q.ix()).ok_or(malformed("a binding without a type in the record"))?;
                                        let bg = self.ground_in(self.checked.types.view(), bt).map_err(|error| Self::pat_ty_err(q, error))?;
                                        self.needs_drop(bg).map_err(|error| Self::pat_ty_err(q, error))? && {
                                            let bl = self.layout(bg).map_err(|error| Self::pat_ty_err(q, error))?;
                                            self.layouts.0[bl as usize].size > 0
                                        }
                                    };
                                    if moved {
                                        // A by-value binding that needs drop, in a match on `p`:
                                        // a move out of `p`, whose path's refusal (behind a
                                        // reference, E0509) is the error `move_out` would give.
                                        let mark = self.moves.steps.0.len();
                                        let (start, len) = self.move_path(arm_pat, g, q)?;
                                        let direct_enum_field = len == 1
                                            && matches!(self.moves.steps.0.get(start as usize), Some(Step::Variant { .. }))
                                            && own_is_enum;
                                        if len == 0 || direct_enum_field {
                                            self.moves.steps.0.truncate(mark);
                                        } else if self.part_bit(mask, start, len, base, None)?.is_none() {
                                            // Past the bitset: refused by name in `move_out`.
                                            self.moves.steps.0.truncate(mark);
                                        }
                                    }
                                    if let Some(sub_p) = sub {
                                        with alloc = self.cap_alloc {
                                            pat_stack.0.push(sub_p);
                                        }
                                    }
                                }
                                Pat::Tuple { elems, .. } | Pat::TupleStruct { elems, .. } | Pat::Slice { elems, .. } | Pat::Or { alts: elems } => {
                                    let subs = self.body.pat_lists.get(elems.range()).ok_or(malformed("a pattern's elements past `pat_lists`"))?;
                                    with alloc = self.cap_alloc {
                                        pat_stack.0.extend_from_slice(subs);
                                    }
                                }
                                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                                    let fps = self.body.field_pats.get(fields.range()).ok_or(malformed("a struct pattern's fields past `field_pats`"))?;
                                    for fp in fps {
                                        with alloc = self.cap_alloc {
                                            pat_stack.0.push(fp.pat);
                                        }
                                    }
                                }
                                // Behind a reference pattern nothing moves out of `p`.
                                Pat::Ref { .. } | Pat::Missing | Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::Range { .. } => {}
                            }
                        }
                    }
                }
                _ => continue,
            }
        }
        Ok(())
    }

    /// The local at the root of place expression `e` by syntax alone (through parentheses,
    /// fields and dereferences: the chain `field_path` follows), `None` when the place is
    /// rooted at anything else (a call, a temporary). Asks no type: `preregister_local_parts`
    /// uses it to leave every other local's fields unasked.
    fn place_root(&self, e: ExprId) -> Result<Option<PatId>, BuildError> {
        let mut cur = e;
        // A finite chain: at most every expression of the body.
        for _ in 0..=self.body.exprs.len() {
            match self.expr(cur)? {
                Expr::Paren(inner) => cur = inner,
                Expr::Field { base, .. } | Expr::TupleField { base, .. } => cur = base,
                Expr::Unary { op: UnOp::Deref, operand } => cur = operand,
                Expr::Local(x) => return Ok(Some(x)),
                _ => return Ok(None),
            }
        }
        Err(malformed("a place expression's chain longer than its body (a cycle)"))
    }

    /// Whether expressions `a` and `b` share an enclosing `loop` strictly inside `stop` (the
    /// innermost loop in which the local was declared, if any, by `scan_flags`'s parents).
    fn in_one_loop(&self, a: ExprId, b: ExprId, stop: Option<ExprId>) -> Result<bool, BuildError> {
        let mut x = a.0;
        while let Some((up, _)) = self.expr_parent_of(x as usize)
            && up != NO_EXPR
        {
            x = up;
            if stop == Some(ExprId(x)) {
                break;
            }
            if !matches!(self.expr(ExprId(x))?, Expr::Loop { .. }) {
                continue;
            }
            let mut y = b.0;
            while let Some((up_b, _)) = self.expr_parent_of(y as usize)
                && up_b != NO_EXPR
            {
                y = up_b;
                if y == x {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Whether paths `steps[a..a + al]` and `steps[b..b + bl]` are equal.
    fn same_path(&self, a: u32, al: u32, b: u32, bl: u32) -> bool {
        al == bl && self.moves.steps.0[a as usize..(a + al) as usize] == self.moves.steps.0[b as usize..(b + bl) as usize]
    }

    /// The path from pattern `root` (of type `g`) to binding `target`, appended to `steps`
    /// root first: its start and length. A search by a work list; a reference or a slice is
    /// not followed (no move goes through one), so a binding under one is refused by name, and
    /// so is one under a type that implements `Drop`. An or-pattern's alternatives are.
    fn move_path(&mut self, root: PatId, g: PTy, target: PatId) -> Result<(u32, u32), BuildError> {
        let mut seen = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);
        let mut todo = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);
        with alloc = self.cap_alloc {
            todo.0.push((root, g, u32::MAX, None));
        }
        let mut found = None;
        while let Some((q, g, parent, step)) = todo.0.pop() {
            let me = seen.0.len() as u32;
            if q.ix() == target.ix() {
                with alloc = self.cap_alloc {
                    seen.0.push((q, g, parent, step, false));
                }
                found = Some(me);
                break;
            }
            let pat = self.pat(q)?;
            if let Pat::Bind { sub: Some(s), .. } = pat {
                with alloc = self.cap_alloc {
                    seen.0.push((q, g, parent, step, false));
                }
                with alloc = self.cap_alloc {
                    todo.0.push((s, g, me, None));
                }
                continue;
            }
            // An or-pattern: each alternative is over the same value (no step); the binding is
            // in one of them, moved on that alternative's own pass (walk/matches.rs `bind_with`).
            if let Pat::Or { alts } = pat {
                with alloc = self.cap_alloc {
                    seen.0.push((q, g, parent, step, false));
                }
                let subs = self.body.pat_lists.get(alts.range()).ok_or(malformed("an or-pattern's alternatives past `pat_lists`"))?;
                for &sub in subs {
                    with alloc = self.cap_alloc {
                        todo.0.push((sub, g, me, None));
                    }
                }
                continue;
            }
            if !matches!(pat, Pat::Tuple { .. } | Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Record { .. } | Pat::Slice { .. }) {
                continue;
            }
            match self.ground_node(g).map_err(|error| Self::pat_ty_err(q, error))? {
                // The default binding mode becomes `ref`: nothing below moves.
                PNode::Ref(..) => continue,
                PNode::Array(elem, n) => {
                    let Pat::Slice { elems, rest } = pat else { return Err(malformed("an array matched by other than a slice pattern")) };
                    with alloc = self.cap_alloc {
                        seen.0.push((q, g, parent, step, false));
                    }
                    let n = self.ground_len(n).map_err(|error| Self::pat_ty_err(q, error))?;
                    let subs = self.body.pat_lists.get(elems.range()).ok_or(malformed("a pattern's elements past `pat_lists`"))?;
                    let count = subs.len() as u64;
                    for (j, &sub) in subs.iter().enumerate() {
                        let j = j as u64;
                        let k = match rest {
                            // `x @ ..`: a subarray, not followed.
                            Some(r) if j == u64::from(r) => continue,
                            Some(r) if j > u64::from(r) => n - (count - j),
                            _ => j,
                        };
                        let k = u32::try_from(k).map_err(|_| BuildError::UnsupportedPat { pat: q, what: "a move out of an array of 2^32 elements or more" })?;
                        with alloc = self.cap_alloc {
                            todo.0.push((sub, elem, me, Some(Step::Elem(k))));
                        }
                    }
                    continue;
                }
                _ => {}
            }
            let l = self.layout(g).map_err(|error| Self::pat_ty_err(q, error))?;
            let is_enum = self.layouts.0[l as usize].shape.enum_rows().is_some();
            let drops = self.layouts.0[l as usize].drop_fn.is_some();
            with alloc = self.cap_alloc {
                seen.0.push((q, g, parent, step, drops));
            }
            let variant = match pat {
                Pat::TupleStruct { .. } | Pat::Struct { .. } => {
                    Self::def_variant(self.pat_def(q)).ok_or(malformed("a variant pattern the check did not resolve"))?
                }
                _ => 0,
            };
            let (first, len, _) = self.variant_rows(l, variant)?;
            let step_of = |row: u32| if is_enum { Step::Variant { v: variant, row } } else { Step::Field(row) };
            match pat {
                Pat::Tuple { elems, rest } | Pat::TupleStruct { elems, rest, .. } => {
                    let subs = self.body.pat_lists.get(elems.range()).ok_or(malformed("a pattern's elements past `pat_lists`"))?;
                    let n = len as usize;
                    for (j, &sub) in subs.iter().enumerate() {
                        let k = match rest {
                            Some(r) if j >= r as usize => n.checked_sub(subs.len() - j).ok_or(malformed("a tuple pattern longer than its type"))?,
                            _ => j,
                        };
                        let row = first + k as u32;
                        with alloc = self.cap_alloc {
                            todo.0.push((sub, self.layout_field_tys.0[row as usize], me, Some(step_of(row))));
                        }
                    }
                }
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    let fps = self.body.field_pats.get(fields.range()).ok_or(malformed("a struct pattern's fields past `field_pats`"))?;
                    for fp in fps {
                        let row = (first..first + len)
                            .find(|&i| self.layout_fields.0[i as usize].0 == fp.name)
                            .ok_or(malformed("a struct pattern naming a field its variant lacks"))?;
                        with alloc = self.cap_alloc {
                            todo.0.push((fp.pat, self.layout_field_tys.0[row as usize], me, Some(step_of(row))));
                        }
                    }
                }
                // A slice pattern over other than an array: no move out of a slice.
                _ => {}
            }
        }
        let Some(found) = found else {
            return Err(BuildError::UnsupportedPat {
                pat: target,
                what: "a move out of a part behind a reference or inside a slice, in a match by tests",
            });
        };
        // Root first: the chain from `found` up, reversed into `steps`.
        // Every pattern above the binding is a container the part leaves: none may implement
        // `Drop`.
        let start = self.moves.steps.0.len() as u32;
        let mut at = found;
        loop {
            let (_, _, parent, step, _) = seen.0[at as usize];
            if let Some(s) = step {
                with alloc = self.cap_alloc {
                    self.moves.steps.0.push(s);
                }
            }
            if parent == u32::MAX {
                break;
            }
            if seen.0[parent as usize].4 {
                self.moves.steps.0.truncate(start as usize);
                return Err(BuildError::UnsupportedPat { pat: target, what: "a move out of a type that implements `Drop` (E0509)" });
            }
            at = parent;
        }
        let len = self.moves.steps.0.len() as u32 - start;
        self.moves.steps.0[start as usize..].reverse();
        Ok((start, len))
    }

    /// Whether binding drop `drop_owned` of a value of type `g` with field flags `slot` is a
    /// drop of what moves left (`drop_moved`): a struct, tuple or array always (the switch's
    /// flags are an enum's), an enum when a match by tests moved out of it.
    pub(super) fn moves_take(&mut self, g: PTy, slot: SlotId) -> Result<bool, BuildError> {
        let l = self.layout(g).map_err(|_| malformed("a binding with field flags and no layout"))?;
        Ok(self.layouts.0[l as usize].shape.enum_rows().is_none() || self.moves.parts.0.iter().any(|q| q.mask == slot))
    }

    /// Drops the value of type `g` at `at` minus the parts moved out of it (word `mask`, a bit
    /// set while its part is held). `switch_bits`: a local's word, whose first bits are its
    /// enum switch's `field_bit`s. In the Reference's order: fields in declaration order, an
    /// enum's live variant's fields, an array's elements first to last.
    pub(super) fn drop_moved(&mut self, g: PTy, at: (Value, i32), mask: SlotId, switch_bits: bool) -> Result<(), BuildError> {
        let mut ps = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);
        for (i, q) in self.moves.parts.0.iter().enumerate() {
            if q.mask == mask {
                with alloc = self.cap_alloc {
                    ps.0.push(i as u32);
                }
            }
        }
        // The switch's flags are an enum's only (a struct's word holds parts alone).
        let l = self.layout(g).map_err(|_| malformed("a value with a moves word and no layout"))?;
        let switch_bits = switch_bits && self.layouts.0[l as usize].shape.enum_rows().is_some();
        self.drop_tree(Node { g, off: 0, base: None, depth: 0, rep: ps.0.first().copied(), field_bit: None }, at, mask, switch_bits, &ps.0)
    }

    /// Drops node `root` of a value at `at` (word `mask`, parts `ps`), part by part.
    fn drop_tree(&mut self, root: Node, at: (Value, i32), mask: SlotId, switch_bits: bool, ps: &[u32]) -> Result<(), BuildError> {
        let mut todo: Vec<Do, A> = Vec::new_in(self.alloc);
        todo.push(Do::Visit(root));
        while let Some(d) = todo.pop() {
            match d {
                Do::Begin(b) => self.begin(b),
                Do::Jump(b) => self.jump(b, &[]),
                Do::Visit(n) => self.drop_node(n, at, mask, switch_bits && n.depth == 0, ps, &mut todo)?,
                Do::VisitVariant { node, l, row, place } => {
                    let (base, off) = self.variant_field_place(l, row, place)?;
                    self.drop_node(Node { base: Some(base), off, ..node }, at, mask, false, ps, &mut todo)?;
                }
                Do::BoxDyn { g, place, off, bit, free } => {
                    let set = self.test_bit(mask, bit);
                    let yes = self.create();
                    let skip = self.create();
                    self.br(set, (yes, &[]), (skip, &[]));
                    self.begin(yes);
                    let data = self.b.load(Ty::PTR, Flags::NONE, place.0, place.1 + off, MemAttrs::aligned(3));
                    let vt = self.b.load(Ty::PTR, Flags::NONE, place.0, place.1 + off + 8, MemAttrs::aligned(3));
                    if free {
                        let p = self.address(place);
                        self.drop_owing(super::unwind_ladder::DropStep::DynGlue { data, vt }, super::unwind_ladder::DropStep::BoxFree { g, p })?;
                    } else {
                        self.dyn_glue(data, vt)?;
                    }
                    self.jump(skip, &[]);
                    self.begin(skip);
                }
                Do::BoxFree { g, place } => {
                    let p = self.address(place);
                    self.drop_box_free(g, p)?;
                }
            }
        }
        Ok(())
    }

    /// Whether part `q`'s path starts with path `steps[start..start + len]`.
    fn part_under(&self, q: Part, start: u32, len: u32) -> bool {
        q.len >= len && self.moves.steps.0[q.start as usize..(q.start + len) as usize] == self.moves.steps.0[start as usize..(start + len) as usize]
    }

    /// The local and the path (appended to `steps`, root first: its start and length) of
    /// place expression `e` when it is a chain of struct or tuple fields and `Box` contents
    /// (an overloaded `*b` of a box, a base's autoderef through boxes) of a local with field
    /// flags (`Owned::rest`), with no other adjustment on the way; `None` otherwise, `steps`
    /// as it was. `drops`: some container on the path implements `Drop` (E0509 for a move
    /// out; a box's contents are no such field). walk/moves/boxes.rs `place_path`.
    fn field_path(&mut self, e: ExprId) -> Result<Option<(PatId, SlotId, u32, u32, bool)>, BuildError> {
        self.place_path(e, 0)
    }

    /// `let a = t.f.g;`: a move out of a local's field by a place expression `e` (its value
    /// at `at`, held as `repr`, which needs drop). The Reference, [expr.move.movable-place]:
    /// "Only the following place expressions may be moved out of: Variables which are not
    /// currently borrowed. Temporary values. Fields of a place expression which can be moved
    /// out of and don't implement `Drop`. ..."; [expr.move.deinitialization]: "After moving out
    /// of a place expression that evaluates to a local variable, the location is deinitialized
    /// and cannot be read from again until it is reinitialized"; "Destructors": "If a variable has been partially initialized, only its
    /// initialized fields are dropped". The part's bit in the local's word is cleared; the
    /// local's scope end drops the rest (`drop_moved`). The value is copied out first: a later
    /// assignment over the field in the same expression must not change it. Refused by name: a
    /// field of a temporary or behind a pointer, and a move out of a type that implements
    /// `Drop` (E0509).
    pub(super) fn move_field(&mut self, e: ExprId, at: (Value, i32), repr: Repr) -> Result<V, BuildError> {
        let Some((_, mask, start, len, drops)) = self.field_path(e)? else {
            // Not a local's: a temporary's field, or a field behind a pointer.
            return self.move_temp_field(e, at, repr);
        };
        if drops {
            self.moves.steps.0.truncate(start as usize);
            return Err(unsupported(e, "a move out of a field of a type that implements `Drop` (E0509)"));
        }
        let Some(bit) = self.part_bit(mask, start, len, 0, Some(e))? else {
            return Err(unsupported(e, "a move out of more than 256 parts of one local (its bitset)"));
        };
        self.clear_bit(mask, bit);
        let tmp = self.temp(repr);
        self.store(V::Place(at.0, at.1), repr, tmp)?;
        Ok(V::Place(tmp.0, tmp.1))
    }

    /// `let a = make().f;`, `let a = (*make_box()).f;`, `let a = make_box().f;`: a move by place
    /// expression `e` (its value at `at`, held as `repr`, which needs drop) out of a field of a
    /// TEMPORARY (including fields reached through `Box` dereferences).
    fn move_temp_field(&mut self, e: ExprId, at: (Value, i32), repr: Repr) -> Result<V, BuildError> {
        let Some((base, start, len, drops, off, has_box)) = self.temp_path_steps(e, 0)? else {
            return Err(unsupported(
                e,
                "a move out of a field of other than a temporary or a local with field flags (behind a pointer or a smart pointer: E0507)",
            ));
        };
        if drops {
            self.moves.steps.0.truncate(start as usize);
            return Err(unsupported(e, "a move out of a field of a type that implements `Drop` (E0509)"));
        }
        let held_at = if has_box {
            self.moves.temp_spills.0.iter().rev().find(|&&(b, _)| b == base).map(|&(_, spilled)| spilled)
        } else {
            Some((at.0, at.1 - off))
        };
        self.move_temp_part(e, base, start, len, held_at, at, repr)
    }

    /// Moves part `steps[start..start + len]` out of temporary `base` (whose held `scope_pats`
    /// place is `held_at`, and whose moved part's value lives at `at`, held as `repr`). Shared
    /// by `move_temp_field` and `move_temp_box_contents`.
    pub(super) fn move_temp_part(
        &mut self,
        e: ExprId,
        base: ExprId,
        start: u32,
        len: u32,
        held_at: Option<(Value, i32)>,
        at: (Value, i32),
        repr: Repr,
    ) -> Result<V, BuildError> {
        let found = held_at.and_then(|held_at| {
            self.scope_pats.0
                .iter()
                .rposition(|h| matches!(*h, Held::Rest { at: a, variant: None, .. } | Held::Moved { at: a, .. } if a == held_at))
                .map(|i| (i, held_at))
        });
        let Some((i, held_at)) = found else {
            self.moves.steps.0.truncate(start as usize);
            let t = self.expr_ty(base)?;
            let g = self.ground_ty(t).map_err(|error| Self::ty_err(base, error))?;
            if !self.live || !self.needs_drop(g).map_err(|error| Self::ty_err(base, error))? {
                // Unreachable code, or a temporary whose own type needs no drop (e.g.
                // `ManuallyDrop::new(x).value`): `Task::Spill` held nothing because nothing in
                // the temporary drops at statement end.
                let tmp = self.temp(repr);
                self.store(V::Place(at.0, at.1), repr, tmp)?;
                return Ok(V::Place(tmp.0, tmp.1));
            }
            return Err(unsupported(e, "a move out of a field of a temporary not held to its statement's end (an extended temporary)"));
        };
        let mask = match self.scope_pats.0[i] {
            // A second part of the same temporary: its bitset is made.
            Held::Moved { mask, .. } => mask,
            _ => {
                let t = self.expr_ty(base)?;
                let g = self.ground_ty(t).map_err(|error| Self::ty_err(base, error))?;
                let slot = self.new_temp_mask(held_at, base);
                self.scope_pats.0[i] = Held::Moved { at: held_at, g, mask: slot };
                slot
            }
        };
        let Some(bit) = self.part_bit(mask, start, len, 0, Some(e))? else {
            return Err(unsupported(e, "a move out of more than 256 parts of one temporary (its bitset)"));
        };
        self.clear_bit(mask, bit);
        // Copied out first, as `move_field` does.
        let tmp = self.temp(repr);
        self.store(V::Place(at.0, at.1), repr, tmp)?;
        Ok(V::Place(tmp.0, tmp.1))
    }

    /// The path of struct/tuple fields and `Box` dereferences from a temporary to place
    /// expression `e` after `derefs` box dereferences of its value, appended to `steps` root
    /// first: `(base, start, len, drops, off, has_box)`. When `!has_box`, `off` is the field's
    /// byte offset inside the temporary; when `has_box`, the caller locates the temporary's
    /// spilled place via `temp_spills`. `None` (`steps` as it was) for anything else: a local's
    /// place, a union's field, or a field behind a non-`Box` dereference.
    pub(super) fn temp_path_steps(&mut self, e: ExprId, derefs: u32) -> Result<Option<(ExprId, u32, u32, bool, i32, bool)>, BuildError> {
        let start = self.moves.steps.0.len() as u32;
        let mut drops = false;
        let mut off = 0i32;
        let mut has_box = derefs > 0;
        for _ in 0..derefs {
            with alloc = self.cap_alloc {
                self.moves.steps.0.push(Step::Deref);
            }
        }
        let mut cur = e;
        let mut is_base = false;
        let base = loop {
            if is_base {
                let Some(k) = self.box_derefs(cur)? else { break None };
                if k > 0 {
                    has_box = true;
                    for _ in 0..k {
                        with alloc = self.cap_alloc {
                            self.moves.steps.0.push(Step::Deref);
                        }
                    }
                }
            }
            is_base = true;
            match self.expr(cur)? {
                Expr::Paren(inner) => cur = inner,
                Expr::Field { base, .. } | Expr::TupleField { base, .. } => {
                    let col = self.checked.fields.column::<0>();
                    let row = col.binary_search(&cur).map_err(|_| malformed("a field access without its record row"))?;
                    let k = self.checked.fields.column::<2>()[row];
                    if self.box_derefs(base)?.is_none() {
                        break None;
                    }
                    // A temporary cannot be unsized; stop before `repr` refuses a nested DST
                    // field base (`self.inner.header.owned`) with `UNSIZED_BY_VALUE`.
                    let base_ty = self.adjusted_ty(base)?;
                    let base_g = self.ground_ty(base_ty).map_err(|error| Self::ty_err(base, error))?;
                    let base_ls = self.ls_of(base_g).map_err(|error| Self::ty_err(base, error))?;
                    if self.ls.get(base_ls).tail != crate::layout::Tail::Sized {
                        break None;
                    }
                    let Repr::Agg(l) = self.repr(base_g).map_err(|error| Self::ty_err(base, error))? else { break None };
                    if self.layouts.0[l as usize].is_union {
                        break None;
                    }
                    let Shape::Fields { first, len } = self.layouts.0[l as usize].shape else { break None };
                    if k >= len {
                        return Err(malformed("a field index past its aggregate's fields"));
                    }
                    drops |= self.layouts.0[l as usize].drop_fn.is_some();
                    if !has_box {
                        off += self.layout_fields.0[(first + k) as usize].1 as i32;
                    }
                    with alloc = self.cap_alloc {
                        self.moves.steps.0.push(Step::Field(first + k));
                    }
                    cur = base;
                }
                Expr::Unary { op: UnOp::Deref, operand } if self.deref_on_operand(operand) => cur = operand,
                // The chain's root: a temporary (a call, a literal, a block) when it is no place.
                _ if (cur != e || derefs > 0) && !self.is_place_expr(cur)? => break Some(cur),
                _ => break None,
            }
        };
        let Some(base) = base else {
            self.moves.steps.0.truncate(start as usize);
            return Ok(None);
        };
        self.moves.steps.0[start as usize..].reverse();
        let len = self.moves.steps.0.len() as u32 - start;
        Ok(Some((base, start, len, drops, off, has_box)))
    }

    /// Whether `match`/`if let`/`let`-`else` scrutinee `scrutinee` is matched IN PLACE as a
    /// place no one here owns: a place expression reached through a dereference (`*r`,
    /// `self.f` with `self: &S`, `(*b).f`), an index, or a static, of ANY type: whether a place
    /// is copied is never decided by its type or how it is held (a `ref mut` binding of `*r`
    /// with `r: &mut u32` writes `*r`; held as a scalar copy it wrote the copy). The
    /// Reference, "Match expressions": "If the scrutinee expression is a place expression, the
    /// match does not allocate a temporary location; however, a by-value binding may copy or
    /// move from the memory location"; so nothing moves but what a by-value binding binds,
    /// and such a binding of a part that needs drop is refused by name (`move_out` finds no
    /// owner: E0507 behind a reference). A local and a temporary are not this (their own
    /// owners: field flags, `own_scrutinee`); neither is a scrutinee with an adjustment (a
    /// coercion makes a new value). A `Box`'s contents reached from an owned local answer
    /// `true` here too, but are owned by that local (field_scrutinee.rs `field_chain_local`,
    /// which `own_scrutinee` and walk/matches.rs `tested_place` ask first).
    pub(super) fn scrutinee_in_place(&mut self, scrutinee: ExprId) -> Result<bool, BuildError> {
        if !self.adjust_rows(scrutinee).is_empty() {
            return Ok(false);
        }
        let mut cur = scrutinee;
        let borrowed = loop {
            match self.expr(cur)? {
                Expr::Paren(inner) if self.adjust_rows(inner).is_empty() => cur = inner,
                Expr::Field { base, .. } | Expr::TupleField { base, .. } => {
                    let rows = self.adjust_rows(base);
                    if rows.is_empty() {
                        cur = base;
                        continue;
                    }
                    // An autoderef of the base (`self.f`, `self: &S`): behind a pointer.
                    let kinds = self.checked.adjusts.column::<1>().get(rows).ok_or(malformed("adjustment rows past their column"))?;
                    break kinds.iter().all(|k| matches!(k, AdjustKind::Deref { .. }));
                }
                Expr::Unary { op: UnOp::Deref, .. } | Expr::Index { .. } => break true,
                // A static's place.
                Expr::Path(_) => break self.is_place_expr(cur)?,
                // A binding this body does not currently own (a guarded match arm's binding
                // while its guard runs, or a binding captured by a non-`FnOnce` closure):
                // matched in place, owned by no one here (`Err(e) if matches!(e.kind, ..)`).
                // Exclude owned by-value projected captures (`EnvPlaces::owned`), which CAN be
                // moved out of as temporaries (`if let Some(body) = m.catch_all` in an `FnOnce`).
                Expr::Local(x) if !self.local_is_owned(x) => {
                    if self.is_owned_env_place(scrutinee)? {
                        break false;
                    }
                    let t = self.adjusted_ty(scrutinee)?;
                    let g = self.ground_ty(t).map_err(|error| Self::ty_err(scrutinee, error))?;
                    break self.needs_drop(g).map_err(|error| Self::ty_err(scrutinee, error))?;
                }
                _ => break false,
            }
        };
        Ok(borrowed)
    }

    /// `lhs = v` over a value of type `g` at `at` (held as `repr`, needing drop), not a whole
    /// local. The Reference, [expr.assign.drop-target]: "It then has the effect of first
    /// dropping the value at the assigned place, unless the place is an uninitialized local
    /// variable or an uninitialized field of a local variable." For a field of a local with field flags:
    /// the old value drops minus its moved parts (each part's bit tested: a statically moved
    /// field is not dropped, one moved under a branch is dropped by its bit), then the store,
    /// then the bits of the field and of every part under it are set: it is initialized
    /// again, dropped at the scope's end. The assigned field gets a bit of its own, so a move
    /// of it walked later shares it. Anything else: the old value drops whole.
    pub(super) fn assign_over(&mut self, lhs: ExprId, g: PTy, at: (Value, i32), v: V, repr: Repr) -> Result<(), BuildError> {
        let path = self.field_path(lhs)?;
        // Under a type that implements `Drop` nothing moves (E0509), and its glue must run
        // whole: no part there.
        let Some((_, mask, start, len, false)) = path else {
            if let Some((.., start, _, true)) = path {
                self.moves.steps.0.truncate(start as usize);
            }
            self.drop_at(g, at)?;
            return self.store(v, repr, at);
        };
        let Some(bit) = self.part_bit(mask, start, len, 0, None)? else {
            return Err(unsupported(lhs, "an assignment naming more than 256 parts of one local (its bitset)"));
        };
        // The part `part_bit` found or made (an equal one found gives the steps back).
        let me = *self.moves.parts.0.iter().find(|q| q.mask == mask && q.bit == bit).ok_or(malformed("an assigned part missing from its bitset"))?;
        with alloc = self.cap_alloc {
            self.moves.assigned.0.push(Assigned { mask, start: me.start, len: me.len, by: lhs });
        }
        let mut ps = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);
        let mut bits = FieldBits::EMPTY;
        for (i, q) in self.moves.parts.0.iter().enumerate() {
            if q.mask == mask && self.part_under(*q, me.start, me.len) {
                with alloc = self.cap_alloc {
                    ps.0.push(i as u32);
                }
                bits.set(q.bit);
            }
        }
        self.drop_tree(Node { g, off: 0, base: None, depth: me.len, rep: ps.0.first().copied(), field_bit: None }, at, mask, false, &ps.0)?;
        self.store(v, repr, at)?;
        self.set_bits(mask, bits);
        Ok(())
    }

    /// `p = v` over a whole local `p` with field flags, by expression `e` (walk.rs drops what
    /// it holds by `drop_owned` and sets every bit by `hold_all`): kept so a part moved later
    /// in the same loop is refused (`part_bit`), as this drop, walked first, does not test it.
    pub(super) fn note_whole_assign(&mut self, e: ExprId, p: PatId) {
        if let Some(mask) = self.field_mask(p) {
            // The empty path: every part is under it.
            with alloc = self.cap_alloc {
                self.moves.assigned.0.push(Assigned { mask, start: 0, len: 0, by: e });
            }
        }
    }

    /// `lhs = v` over a placed field whose own type needs no drop (e.g. `w.m = ManuallyDrop::new(x)`),
    /// after the store: sets every bit moved under `lhs` back to held, and records the assignment
    /// for `part_bit`'s loop check.
    pub(super) fn reinit_field_bits(&mut self, lhs: ExprId) -> Result<(), BuildError> {
        let path = self.field_path(lhs)?;
        let Some((_, mask, start, len, false)) = path else {
            if let Some((.., start, _, true)) = path
                && let Ok(n) = usize::try_from(start)
            {
                self.moves.steps.0.truncate(n);
            }
            return Ok(());
        };
        let mut bits = FieldBits::EMPTY;
        for q in self.moves.parts.0.iter() {
            if q.mask == mask && self.part_under(*q, start, len) {
                bits.set(q.bit);
            }
        }
        if !bits.is_empty() {
            self.set_bits(mask, bits);
        }
        with alloc = self.cap_alloc {
            self.moves.assigned.0.push(Assigned { mask, start, len, by: lhs });
        }
        Ok(())
    }

    /// Whether part `q`'s path is at least `depth + 1` long and starts with part `rep`'s first
    /// `depth` steps then `next` (any step when `None`).
    fn under(&self, q: u32, rep: u32, depth: u32, next: Option<Step>) -> bool {
        let (q, r) = (self.moves.parts.0[q as usize], self.moves.parts.0[rep as usize]);
        if q.len <= depth || r.len < depth {
            return false;
        }
        let (qs, rs) = (q.start as usize, r.start as usize);
        let d = depth as usize;
        self.moves.steps.0[qs..qs + d] == self.moves.steps.0[rs..rs + d] && next.is_none_or(|s| self.moves.steps.0[qs + d] == s)
    }

    /// Node `n` of the value at `at`: dropped whole, skipped, or descended into (`todo`).
    fn drop_node(&mut self, n: Node, at: (Value, i32), mask: SlotId, root_switch: bool, ps: &[u32], todo: &mut Vec<Do, A>) -> Result<(), BuildError> {
        if !self.needs_drop(n.g).map_err(|_| malformed("a moved-from part's type has no drop answer"))? {
            return Ok(());
        }
        let place = match n.base {
            Some(base) => (base, n.off),
            None => (at.0, at.1 + n.off),
        };
        let exact = n.rep.and_then(|r| {
            ps.iter().copied().find(|&q| {
                let (qp, rp) = (self.moves.parts.0[q as usize], self.moves.parts.0[r as usize]);
                qp.len == n.depth && rp.len >= n.depth && self.moves.steps.0[qp.start as usize..(qp.start + n.depth) as usize] == self.moves.steps.0[rp.start as usize..(rp.start + n.depth) as usize]
            })
        });
        let exact_bit = exact.map(|q| self.moves.parts.0[q as usize].bit);
        let deeper = root_switch || n.rep.is_some_and(|r| ps.iter().any(|&q| self.under(q, r, n.depth, None)));
        let skip = if n.field_bit.is_some() || exact_bit.is_some() { Some(self.create()) } else { None };
        if let Some(skip) = skip {
            for bit in [n.field_bit, exact_bit].into_iter().flatten() {
                let set = self.test_bit(mask, bit);
                let yes = self.create();
                self.br(set, (yes, &[]), (skip, &[]));
                self.begin(yes);
            }
        }
        if !deeper {
            self.drop_at(n.g, place)?;
            if let Some(skip) = skip {
                self.jump(skip, &[]);
                self.begin(skip);
            }
            return Ok(());
        }
        if let Some(skip) = skip {
            todo.push(Do::Begin(skip));
            todo.push(Do::Jump(skip));
        }
        let l = self.layout(n.g).map_err(|_| malformed("a moved-from part with no layout"))?;
        // A `Box` with a moved part under it: its contents at the data pointer, then its
        // allocation freed alone (walk/moves/boxes.rs).
        if let Some(t) = self.box_arg(n.g).map_err(boxes::from_ty)? {
            return self.box_node(n, t, place, ps, todo);
        }
        let child = |this: &Self, step: Step, g: PTy, off: i32, field_bit: Option<u32>| {
            let rep = n.rep.and_then(|r| ps.iter().copied().find(|&q| this.under(q, r, n.depth, Some(step))));
            Node { g, off: n.off + off, base: n.base, depth: n.depth + 1, rep, field_bit }
        };
        match self.layouts.0[l as usize].shape {
            Shape::WitnessByVal { .. } => return Err(malformed("a partial field move out of a witness-erased type")),
            Shape::Fields { .. } if self.layouts.0[l as usize].is_union => return Err(malformed("a move out of a union's field")),
            Shape::Fields { first, len } => {
                for row in (first..first + len).rev() {
                    let off = self.layout_fields.0[row as usize].1 as i32;
                    let node = child(&*self,Step::Field(row), self.layout_field_tys.0[row as usize], off, None);
                    todo.push(Do::Visit(node));
                }
            }
            Shape::Array { len, stride, .. } => {
                let PNode::Array(elem, _) = self.ground_node(n.g).map_err(|_| malformed("an array layout of other than an array"))? else {
                    return Err(malformed("an array layout of other than an array"));
                };
                if len > REST_BITS {
                    return Err(malformed("a move out of an array of more than 256 elements"));
                }
                for k in (0..len).rev() {
                    let node = child(&*self,Step::Elem(k), elem, (k * stride) as i32, None);
                    todo.push(Do::Visit(node));
                }
            }
            shape @ (Shape::Enum { .. } | Shape::WitnessSinglePayloadEnum { .. } | Shape::WitnessMultiPayloadEnum { .. }) => {
                let (first, len) = shape.enum_rows().ok_or(malformed("an enum drop without variant rows"))?;
                // The variants a part moved out of (every one, for a local's switch flags);
                // the rest drop whole by the glue, which reads the discriminant again.
                let join = self.create();
                let default = self.create();
                let mut cases = with alloc = self.cap_alloc {
                    crate::guarded::guard(blaze_own::cap::Vec::with_capacity(len as usize), self.cap_alloc)
                };
                let mut bodies = with alloc = self.cap_alloc {
                    crate::guarded::guard(blaze_own::cap::Vec::with_capacity(len as usize), self.cap_alloc)
                };
                for v in 0..len {
                    let (ff, fl) = self.layout_variants.0[(first + v) as usize];
                    if !self.fields_need_drop(ff, fl) {
                        continue;
                    }
                    let moved = root_switch
                        || n.rep.is_some_and(|r| {
                            (ff..ff + fl).any(|row| ps.iter().any(|&q| self.under(q, r, n.depth, Some(Step::Variant { v, row }))))
                        });
                    if moved {
                        let block = self.create();
                        with alloc = self.cap_alloc {
                            cases.0.push((self.variant_case(l, v)?, block));
                        }
                        with alloc = self.cap_alloc {
                            bodies.0.push((block, v, ff, fl));
                        }
                    }
                }
                let d = self.read_variant_discriminant(l, place)?;
                self.switch(d, default, &cases.0);
                self.begin(default);
                self.drop_at(n.g, place)?;
                self.jump(join, &[]);
                todo.push(Do::Begin(join));
                for &(block, v, ff, fl) in bodies.0.iter().rev() {
                    todo.push(Do::Jump(join));
                    for j in (0..fl).rev() {
                        let row = ff + j;
                        let field_bit = if root_switch { self.field_bit(l, v, j)? } else { None };
                        let node = child(&*self, Step::Variant { v, row }, self.layout_field_tys.0[row as usize], 0, field_bit);
                        todo.push(Do::VisitVariant { node, l, row, place });
                    }
                    todo.push(Do::Begin(block));
                }
            }
        }
        Ok(())
    }

    /// Whether pattern `p` binds the whole matched value by value — directly (`x` / `x @ sub`)
    /// or at the top level of any alternative of a (possibly nested) or-pattern
    /// (`x @ A(_) | x @ B(_)`).
    pub(in crate::walk) fn binds_whole_by_value(&self, p: PatId) -> Result<bool, BuildError> {
        let mut todo = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);
        with alloc = self.cap_alloc {
            todo.0.push(p);
        }
        while let Some(q) = todo.0.pop() {
            match self.pat(q)? {
                Pat::Bind { ann, sub, .. } => {
                    if ann.by_ref.is_none() {
                        return Ok(true);
                    }
                    with alloc = self.cap_alloc {
                        todo.0.extend_from_iter(sub);
                    }
                }
                Pat::Or { alts } => {
                    let subs = self.body.pat_lists.get(alts.range()).ok_or(malformed("an or-pattern past `pat_lists`"))?;
                    with alloc = self.cap_alloc {
                        todo.0.extend_from_slice(subs);
                    }
                }
                _ => {}
            }
        }
        Ok(false)
    }

    /// Whether some binding strictly inside pattern `p` binds by value (`scan_flags`: a
    /// `match` on a local with such an arm may move a part out, so the local gets field
    /// flags).
    pub(super) fn moves_deep(&self, p: PatId) -> Result<bool, BuildError> {
        let mut todo = crate::guarded::guard(blaze_own::cap::Vec::new(), self.cap_alloc);
        with alloc = self.cap_alloc {
            todo.0.push((p, true));
        }
        while let Some((q, root)) = todo.0.pop() {
            let pat = self.pat(q)?;
            if let Pat::Bind { ann, sub, .. } = pat {
                if !root && ann.by_ref.is_none() {
                    return Ok(true);
                }
                with alloc = self.cap_alloc {
                    todo.0.extend_from_iter(sub.map(|s| (s, root)));
                }
                continue;
            }
            match pat {
                Pat::Ref { inner, .. } => with alloc = self.cap_alloc { todo.0.push((inner, false)) },
                Pat::Or { alts } => {
                    let subs = self.body.pat_lists.get(alts.range()).ok_or(malformed("an or-pattern past `pat_lists`"))?;
                    with alloc = self.cap_alloc {
                        todo.0.extend_from_iter(subs.iter().map(|&s| (s, root)));
                    }
                }
                Pat::Tuple { elems, .. } | Pat::TupleStruct { elems, .. } | Pat::Slice { elems, .. } => {
                    let subs = self.body.pat_lists.get(elems.range()).ok_or(malformed("a pattern's elements past `pat_lists`"))?;
                    with alloc = self.cap_alloc {
                        todo.0.extend_from_iter(subs.iter().map(|&s| (s, false)));
                    }
                }
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    let fps = self.body.field_pats.get(fields.range()).ok_or(malformed("a struct pattern's fields past `field_pats`"))?;
                    with alloc = self.cap_alloc {
                        todo.0.extend_from_iter(fps.iter().map(|fp| (fp.pat, false)));
                    }
                }
                _ => {}
            }
        }
        Ok(false)
    }

    /// `scan_flags`, for an `if let`, `while let` or `let`-`else` pattern `pat`, or a `let`
    /// that owns its initializer's parts (matches/irrefutable.rs `let_owns_parts`), over
    /// `scrutinee`: when the scrutinee is a whole local (through parentheses, no adjustment),
    /// the local gets what a `match` arm over it gives it (walk.rs `scan_flags`'s
    /// `Expr::Match`): a drop flag when `pat` binds all of it by value, field flags
    /// (`partial`) when a binding inside `pat` binds a part by value (`moves_deep`), the word
    /// `move_out` clears that part's bit in.
    pub(in crate::walk) fn scan_local_scrutinee(&mut self, scrutinee: ExprId, pat: PatId) -> Result<(), BuildError> {
        if !self.adjust_rows(scrutinee).is_empty() {
            return Ok(());
        }
        let Some(x) = self.local_of(scrutinee)? else { return Ok(()) };
        if self.binds_whole_by_value(pat)? {
            self.set_pat_flag(x.ix(), super::PAT_NEEDS_FLAG, true).ok_or(malformed("a local past `pats`"))?;
        }
        if self.moves_deep(pat)? {
            self.set_pat_flag(x.ix(), super::PAT_PARTIAL, true).ok_or(malformed("a local past `pats`"))?;
        }
        Ok(())
    }
}
