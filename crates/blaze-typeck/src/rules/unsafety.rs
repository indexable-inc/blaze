//! What only `unsafe` code may do (E0133): one pass over the body after the end sequence, when
//! every type, callee and path is settled, in the same check and so in the same record and
//! read list as the types it reads (rules work-once and keys-cover-every-input).
//!
//! The rule is the Reference's, "Unsafety": "the following language level features cannot be
//! used in the safe subset of Rust: dereferencing a raw pointer; reading or writing a mutable or
//! unsafe external static variable; accessing a field of a union, other than to assign to it;
//! calling an unsafe function (including an intrinsic or foreign function); calling a safe
//! function marked with a `target_feature` from a function that does not have a `target_feature`
//! attribute enabling the same features; ... inline assembly". Each is legal only inside an
//! `unsafe` block or the body of an `unsafe fn` ("Unsafe functions", "Unsafe blocks").
//!
//! The context is lexical: a closure, an `async` block and an inline `const` take the context
//! they are written in, so an operation in a closure written inside `unsafe { .. }` is inside
//! it, and an `unsafe` block a macro's expansion writes covers what is written inside that
//! block, whoever wrote it, and nothing outside it.
//!
//! The exceptions the Reference states, each by its words:
//! - "Raw borrow operators": `&raw const *p` "is safe ... the dereference itself is not
//!   performed", and `&raw const STATIC_MUT` (`&raw const` of a `static mut` or an extern
//!   static) is safe ("Mutable statics": "taking a raw pointer to one is safe"); a chain of
//!   union fields under `&raw` (`&raw const u.f`, `&raw const (*p).f` for a union `*p`) is a
//!   place, never a read, so it is safe too. The operand of the dereference is still checked.
//! - "Unions", "Writing to unions": a write of a union field is safe. The place is the left
//!   side of `=` through fields and parentheses (`u.f = x`, `u.s.g = x`); `u.f += 1` reads the
//!   field, and a pattern that binds or tests a union field (`let U { f } = u`) reads it, where
//!   `U { f: _ }` does not.
//!
//! A scoped block or function grants only its listed hazards. An inner unsafe scope replaces
//! the outer grant. In an `unsafe fn`'s body outside any `unsafe` block, an authorized operation
//! is allowed. From edition
//! 2024 it is the `unsafe-op-in-unsafe-fn` lint's finding (rustc's `unsafe_op_in_unsafe_fn`,
//! warn by default there), a [`TypedFinding`] with no level (rule 81); before 2024 that lint is
//! allowed by default, so nothing is filed.
//!
//! A safe `#[target_feature]` fn called from a body with its own `#[target_feature]` is legal
//! when the body enables every feature of the callee; the world does not answer feature SETS
//! yet (rules/target_feature.rs), so that call is [`Undecided`], said by name in the record and
//! never taken as an error or a pass (stdarch calls such fns so throughout:
//! `vmovl_high_s8` calls `vget_high_s8`, core_arch aarch64/neon/generated.rs).
//!
//! Like rustc, the pass does not run over a body with type errors: what an expression is (a
//! raw pointer, a union) is unknown at an error type, and the errors are the program's to fix
//! first.

use blaze_own::{Alloc, cap::Vec};
use blaze_ty::unsafe_cap::UnsafeCapSet;
use blaze_zir::UnsafeHazards;
use edition::{UnsafeHazard, UnsafeHazardSet};

use crate::body::{BodyView, Expr, Pat, Stmt, UnOp};
use crate::diag::{About, At, DiagCode, UnsafeOp};
use crate::error::{CheckError, Limit, Malformed, Stop, table_alloc};
use crate::ids::{Abi, Edition, ExprId, ItemKey, Mutbl, Name, PatId, Range, Safety};
use crate::machine::Machine;
use crate::rules::args_inline::TypedFinding;
use crate::rules::target_feature::Gate;
use crate::ty::{Ty, TyView, TypeCtx};
use crate::world::{AdtKind, Def, World};

/// Policy governing `unsafe` code and inline assembly in non-blessed crates.
///
/// Folded into body check options/keys (Rule 21) so toggling `--allow-unsafe` never reuses a
/// cached body verdict built under the opposite policy.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum UnsafePolicy {
    /// Standard Rust semantics: every crate may write `unsafe` blocks, `unsafe fn`, `unsafe impl`,
    /// `unsafe trait`, and `asm!`.
    #[default]
    Allow,
    /// Default for remote GitHub repositories unless `--allow-unsafe` (or `"allow_unsafe": true`
    /// in a grant spec) is passed: non-blessed crates are forbidden from writing `unsafe` blocks,
    /// `unsafe fn`, `unsafe impl`, `unsafe trait`, or `asm!`.
    ForbidNonBlessed,
}

impl UnsafePolicy {
    /// Returns `true` when non-blessed crates are forbidden from using `unsafe` constructs.
    #[inline]
    pub const fn forbids_non_blessed(self) -> bool {
        matches!(self, UnsafePolicy::ForbidNonBlessed)
    }

    /// Single-byte tag folded into body check keys (Rule 21).
    #[inline]
    pub const fn tag(self) -> u8 {
        match self {
            UnsafePolicy::Allow => 0,
            UnsafePolicy::ForbidNonBlessed => 1,
        }
    }
}

/// Platform crates blessed to contain `unsafe` under [`UnsafePolicy::ForbidNonBlessed`], ONLY
/// when verified by trusted toolchain/sysroot origin (never trusting an arbitrary crates.io or
/// remote crate merely named `"core"` or `"std"`).
pub const BLESSED_PLATFORM_CRATES: &[&str] = &[
    "core",
    "alloc",
    "std",
    "proc_macro",
    "bstd",
    "blaze_own",
    "blaze_sys",
    "blaze_std",
];

/// Anti-spoofing check: returns `true` iff `crate_name` is a blessed platform crate AND
/// `is_trusted_origin` proves it came from the verified toolchain/sysroot.
#[inline]
pub fn is_blessed_platform_crate(crate_name: &str, is_trusted_origin: bool) -> bool {
    is_trusted_origin && BLESSED_PLATFORM_CRATES.contains(&crate_name)
}

/// Which disallowed `unsafe` construct was found in a non-blessed crate under
/// [`UnsafePolicy::ForbidNonBlessed`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnsafeDisallowedKind {
    UnsafeBlock,
    UnsafeFn,
    UnsafeImpl,
    UnsafeTrait,
    InlineAsm,
}

impl UnsafeDisallowedKind {
    /// Human-readable construct name used in diagnostics.
    #[inline]
    pub const fn label(self) -> &'static str {
        match self {
            UnsafeDisallowedKind::UnsafeBlock => "`unsafe` block",
            UnsafeDisallowedKind::UnsafeFn => "`unsafe fn`",
            UnsafeDisallowedKind::UnsafeImpl => "`unsafe impl`",
            UnsafeDisallowedKind::UnsafeTrait => "`unsafe trait`",
            UnsafeDisallowedKind::InlineAsm => "inline assembly (`asm!`)",
        }
    }
}

/// Stage-2 policy diagnostic for a disallowed `unsafe` construct in a non-blessed crate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct UnsafeDisallowedDiag {
    pub kind: UnsafeDisallowedKind,
    pub at: Range,
}

impl core::fmt::Display for UnsafeDisallowedDiag {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "{} is disallowed in non-blessed crates without `--allow-unsafe`",
            self.kind.label()
        )
    }
}

/// Scans a lowered [`BodyView`] for Stage-2 disallowed constructs (`unsafe fn`, `unsafe`
/// blocks, and inline `asm!`) when `policy` forbids `unsafe` in non-blessed crates.
pub fn check_body_unsafe_policy(
    body: &BodyView<'_>,
    owner_is_unsafe_fn: bool,
    policy: UnsafePolicy,
    is_blessed: bool,
    out: &mut Vec<UnsafeDisallowedDiag>,
) -> Result<(), CheckError> using alloc: Alloc<'_> {
    if !policy.forbids_non_blessed() || is_blessed {
        return Ok(());
    }
    if owner_is_unsafe_fn {
        out.try_push(UnsafeDisallowedDiag {
            kind: UnsafeDisallowedKind::UnsafeFn,
            at: Range::default(),
        }).map_err(|r| table_alloc(r.why))?;
    }
    for (idx, expr) in body.exprs.iter().enumerate() {
        // Only representable IDs can appear in the block table. Assembly is
        // carried by the expression itself and must be checked even past it.
        if u32::try_from(idx).is_ok_and(|raw| body.is_unsafe_block(ExprId(raw))) {
            out.try_push(UnsafeDisallowedDiag {
                kind: UnsafeDisallowedKind::UnsafeBlock,
                at: body.expr_ranges.get(idx).copied().unwrap_or_default(),
            }).map_err(|r| table_alloc(r.why))?;
        }
        if matches!(expr, Expr::Asm { .. }) {
            out.try_push(UnsafeDisallowedDiag {
                kind: UnsafeDisallowedKind::InlineAsm,
                at: body.expr_ranges.get(idx).copied().unwrap_or_default(),
            }).map_err(|r| table_alloc(r.why))?;
        }
    }
    Ok(())
}

/// Zero-allocation closure-verification helper over a lowered [`BodyView`]: returns the first
/// disallowed construct (`unsafe fn`, `unsafe` block, or inline/naked `asm!`) when `policy`
/// forbids `unsafe` in non-blessed crates, or `None` when the body is clean (or allowed/blessed).
pub fn first_body_unsafe_violation(
    body: &BodyView<'_>,
    owner_is_unsafe_fn: bool,
    policy: UnsafePolicy,
    is_blessed: bool,
) -> Option<UnsafeDisallowedDiag> {
    if !policy.forbids_non_blessed() || is_blessed {
        return None;
    }
    if owner_is_unsafe_fn {
        return Some(UnsafeDisallowedDiag {
            kind: UnsafeDisallowedKind::UnsafeFn,
            at: Range::default(),
        });
    }
    for (idx, expr) in body.exprs.iter().enumerate() {
        if u32::try_from(idx).is_ok_and(|raw| body.is_unsafe_block(ExprId(raw))) {
            return Some(UnsafeDisallowedDiag {
                kind: UnsafeDisallowedKind::UnsafeBlock,
                at: body.expr_ranges.get(idx).copied().unwrap_or_default(),
            });
        }
        if matches!(expr, Expr::Asm { .. }) {
            return Some(UnsafeDisallowedDiag {
                kind: UnsafeDisallowedKind::InlineAsm,
                at: body.expr_ranges.get(idx).copied().unwrap_or_default(),
            });
        }
    }
    None
}

/// What the unsafety pass could not decide in a body: no error and no pass, filed as "not
/// checked" by the command that prints the body's verdict (rule 3: never quietly a pass).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Undecided {
    /// A call of the safe `#[target_feature]` fn `callee` from a body with a
    /// `#[target_feature]` of its own: legal when the body enables every feature of `callee`,
    /// which the world does not answer yet (the module doc).
    TargetFeatureCall { callee: ItemKey, at: Range },
}

impl Undecided {
    /// Its item-relative range (rule 71).
    pub const fn at(&self) -> Range {
        match *self {
            Undecided::TargetFeatureCall { at, .. } => at,
        }
    }

    /// Why it is not checked, in words a person reads.
    pub const fn says(&self) -> &'static str {
        match self {
            Undecided::TargetFeatureCall { .. } => {
                "a call of a safe `#[target_feature]` fn from a body with its own `#[target_feature]`: whether the body enables every feature of the callee is not read (the world gives no feature sets)"
            }
        }
    }

    /// The order the record keeps them in: by place (rule 25).
    pub const fn order(&self) -> (u32, u32) {
        let at = self.at();
        (at.start, at.end)
    }
}

impl UnsafeOp {
    /// The source language distinguishes union reads from transmutes. The legacy capability
    /// table below deliberately groups them together, so its bits cannot represent this check.
    fn required_hazards(self) -> UnsafeHazardSet {
        UnsafeHazardSet::singleton(match self {
            Self::RawDeref => UnsafeHazard::Ptr,
            // Reifying an item into an unsafe fn pointer erases its hazard contract.
            Self::Call(None) => return UnsafeHazardSet::ALL,
            Self::Call(Some(_)) | Self::ExternStatic(_) => UnsafeHazard::Ffi,
            Self::MutStatic(_) => UnsafeHazard::Sync,
            Self::UnionField => UnsafeHazard::UnionField,
            Self::InlineAsm | Self::TargetFeatureCall(_) => UnsafeHazard::InlineAsm,
        })
    }

    /// Least-privilege [`UnsafeCapSet`] required to perform this unsafe operation inside a scoped
    /// `unsafe(caps) { ... }` block (`blaze_ty::unsafe_cap`).
    ///
    /// Legacy unconstrained `unsafe { ... }` blocks grant [`UnsafeCapSet::ALL`], while scoped
    /// blocks grant only the listed capabilities and reject privilege escalation.
    #[inline]
    pub const fn required_cap(&self) -> UnsafeCapSet {
        match *self {
            UnsafeOp::Call(None) => UnsafeCapSet::ALL,
            UnsafeOp::Call(Some(_)) => UnsafeCapSet::FFI,
            // Calling a `#[target_feature]` fn requires machine ISA assumptions (`ASM`).
            UnsafeOp::TargetFeatureCall(_) => UnsafeCapSet::ASM,
            // Dereferencing a raw pointer `*p` requires `RAW_PTR`.
            UnsafeOp::RawDeref => UnsafeCapSet::RAW_PTR,
            // Reading or writing a `static mut` requires `STATIC_MUT`.
            UnsafeOp::MutStatic(_) => UnsafeCapSet::STATIC_MUT,
            // Accessing an `extern` static requires both `FFI` and `STATIC_MUT`.
            UnsafeOp::ExternStatic(_) => UnsafeCapSet::FFI.union(UnsafeCapSet::STATIC_MUT),
            // Reading a union field reinterprets raw bytes (`TRANSMUTE`).
            UnsafeOp::UnionField => UnsafeCapSet::TRANSMUTE,
            // Inline assembly `asm!` requires `ASM`.
            UnsafeOp::InlineAsm => UnsafeCapSet::ASM,
        }
    }

    /// Returns `true` iff `granted` covers every capability required by `self`.
    #[inline]
    pub const fn is_allowed_by(&self, granted: UnsafeCapSet) -> bool {
        granted.contains(self.required_cap())
    }
}

/// The most parentheses looked through under one `&raw` (rule 18).
const MOST_PEELS: u32 = 256;

/// What covers an expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ctx {
    /// Nothing: an operation here is E0133.
    Safe,
    /// The body of an `unsafe fn`, and no `unsafe` block. From edition 2024 an authorized
    /// operation here is the `unsafe_op_in_unsafe_fn` lint's finding (the Edition Guide,
    /// "unsafe_op_in_unsafe_fn warning": "the body of an unsafe function is no longer treated
    /// as an unsafe block"); before 2024 that lint is allowed by default and nothing is filed.
    UnsafeFn(UnsafeHazardSet),
    Block(UnsafeHazardSet),
}

impl Ctx {
    /// A grant can be skipped only when there is no 2024 lint to record either.
    fn skips(self, edition: Edition, required: UnsafeHazardSet) -> bool {
        match self {
            Self::Safe => false,
            Self::UnsafeFn(set) => edition < Edition::E2024 && required.is_subset_of(set),
            Self::Block(set) => required.is_subset_of(set),
        }
    }
}

/// One expression to visit: what covers it, and whether it is the place the left side of `=`
/// writes (a union field there is written, not read).
#[derive(Clone, Copy)]
struct Visit {
    e: ExprId,
    ctx: Ctx,
    assigned: bool,
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    fn unsafe_grant(&mut self, hazards: UnsafeHazards, at: At, forbid: bool) -> UnsafeHazardSet {
        let about = if forbid {
            let owner = matches!(at, At::Body).then_some(self.body.owner);
            About::Unsafe(UnsafeOp::Call(owner))
        } else {
            match hazards {
                UnsafeHazards::Unscoped => return UnsafeHazardSet::ALL,
                UnsafeHazards::Scoped(set) if self.body.package_edition().allows_scoped_unsafe_hazards() => return set,
                UnsafeHazards::Scoped(_) => About::Rule {
                    rule: "unsafe.hazards", says: "this edition does not permit scoped unsafe hazards",
                },
                UnsafeHazards::Invalid => About::Rule {
                    rule: "unsafe.hazards", says: "invalid unsafe hazard declaration",
                },
            }
        };
        self.diag(DiagCode::RequiresUnsafe, at, about);
        UnsafeHazardSet::EMPTY
    }

    /// The unsafety pass (the module doc), after the end sequence.
    pub(crate) fn unsafety(&mut self) -> Result<(), Stop> {
        self.unsafety_with_policy(UnsafePolicy::Allow, false)
    }

    /// The unsafety pass under an explicit [`UnsafePolicy`] and anti-spoofing `is_blessed` flag.
    ///
    /// When `policy.forbids_non_blessed() && !is_blessed`, `unsafe fn`, `unsafe { ... }` blocks,
    /// and `asm!` (including `naked_asm!`) are refused immediately and `unsafe` blocks do not
    /// excuse unsafe operations inside them.
    pub(crate) fn unsafety_with_policy(&mut self, policy: UnsafePolicy, is_blessed: bool) -> Result<(), Stop> {
        if self.errors > 0 {
            return Ok(());
        }
        let forbid_unsafe = policy.forbids_non_blessed() && !is_blessed;
        let body = self.body;
        let alloc = self.alloc;
        // The owner's context: an `unsafe fn`'s body ("Unsafe functions"). A const, a static,
        // or a fn with no signature in the world is a safe context.
        let owner = match self.reads.fn_sig(body.owner)? {
            // A default expression runs outside the unsafe function body.
            Some(_) if body.types.param_default().is_some() => Ctx::Safe,
            Some(sig) if sig.header.safety == Safety::Unsafe => {
                // A copied body can omit signature syntax. Neither source may widen
                // the other's grant, including when one declaration is invalid.
                let hazards = match (body.fn_hazards(), self.reads.fn_unsafe_hazards(body.owner)?) {
                    (Some(UnsafeHazards::Invalid), _) | (_, Some(UnsafeHazards::Invalid)) =>
                        UnsafeHazards::Invalid,
                    (Some(UnsafeHazards::Scoped(a)), Some(UnsafeHazards::Scoped(b))) =>
                        UnsafeHazards::Scoped(a.intersection(b)),
                    (Some(UnsafeHazards::Scoped(set)), _) | (_, Some(UnsafeHazards::Scoped(set))) =>
                        UnsafeHazards::Scoped(set),
                    (None | Some(UnsafeHazards::Unscoped), None | Some(UnsafeHazards::Unscoped)) =>
                        UnsafeHazards::Unscoped,
                };
                Ctx::UnsafeFn(self.unsafe_grant(hazards, At::Body, forbid_unsafe))
            }
            Some(_) | None => {
                if body.fn_hazards().is_some() {
                    self.diag(DiagCode::RequiresUnsafe, At::Body, About::Rule {
                        rule: "unsafe.hazards", says: "unsafe hazards require an unsafe function signature",
                    });
                }
                Ctx::Safe
            }
        };
        // The settled facts, each sorted by expression for a binary search.
        let mut union_fields = crate::scratch_vec::<ExprId>(alloc);
        with alloc = self.alloc { union_fields.try_extend_from_slice(&self.union_fields) }.map_err(table_alloc)?;
        union_fields.sort_unstable();
        union_fields.dedup();
        let mut statics = crate::scratch_vec::<(ExprId, ItemKey, Mutbl)>(alloc);
        for &(at, def) in self.defs.iter() {
            if let (At::Expr(e), Def::Static(k, m)) = (at, def) {
                with alloc = self.alloc { statics.try_push((e, k, m)) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        statics.sort_unstable_by_key(|s| s.0);
        // The places under `&raw` whose operation is no read (the module doc): a deref of a
        // raw pointer, a static, a union field of the chain.
        let mut raw_places = crate::scratch_vec::<ExprId>(alloc);
        for &x in body.exprs {
            if let Expr::RawRef { operand, .. } = x {
                self.raw_place(operand, &union_fields, &mut raw_places)?;
            }
        }
        raw_places.sort_unstable();
        // The walk, from the root and the fn's parameters, each node once.
        let mut stack = crate::scratch_vec::<Visit>(alloc);
        let mut pats = crate::scratch_vec::<PatId>(alloc);
        let mut kids = crate::scratch_vec::<ExprId>(alloc);
        for &p in body.params {
            self.union_pats(p, owner, &mut pats)?;
        }
        with alloc = self.alloc { stack.try_push(Visit { e: body.root, ctx: owner, assigned: false }) }.map_err(|r| table_alloc(r.why))?;
        let mut remaining = body.exprs.len().saturating_mul(4).saturating_add(64);
        while let Some(Visit { e, ctx, assigned }) = stack.pop() {
            // Each node is under one parent, so the walk meets it once; the bound is the
            // frame column's (rule 18), past which the body is malformed.
            remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
            let x = body.expr(e)?;
            let ctx = if let Some(hazards) = body.block_hazards(e) {
                Ctx::Block(self.unsafe_grant(hazards, At::Expr(e), forbid_unsafe))
            } else {
                ctx
            };
            let open = !ctx.skips(body.edition, UnsafeHazardSet::ALL);
            let raw = raw_places.binary_search(&e).is_ok();
            match x {
                Expr::Call { callee, .. } => match self.last_callee(e) {
                    Some((k, _)) => self.unsafe_call(e, k, ctx)?,
                    None if open => {
                        // expr_call commits the selected autoderef step on the callee.
                        // Its source can be an arbitrary Deref<Target = unsafe fn()>.
                        let mut ty = self.adjust.last_ty(callee)
                            .or_else(|| self.expr_ty.get(callee.ix()).copied())
                            .ok_or(CheckError::Malformed(Malformed::Expr(callee)))?;
                        if matches!(self.view(ty), TyView::Alias { .. }) {
                            ty = self.try_structurally_resolve(ty)?;
                        }
                        if matches!(self.view(ty), TyView::FnPtr(_, h) if h.safety == Safety::Unsafe) {
                            self.refuse(ctx, At::Expr(e), UnsafeOp::Call(None))?;
                        }
                    }
                    None => {}
                },
                Expr::MethodCall { .. } => {
                    if let Some((k, _)) = self.last_callee(e) {
                        self.unsafe_call(e, k, ctx)?;
                    }
                }
                Expr::Unary { op: UnOp::Deref, operand } if open && !raw => {
                    let mut ty = *self.expr_ty.get(operand.ix()).ok_or(CheckError::Malformed(Malformed::Expr(operand)))?;
                    if matches!(self.view(ty), TyView::Alias { .. }) {
                        ty = self.try_structurally_resolve(ty)?;
                    }
                    if matches!(self.view(ty), TyView::Ptr(..)) {
                        self.refuse(ctx, At::Expr(e), UnsafeOp::RawDeref)?;
                    }
                }
                Expr::Path(_) if open && !raw => {
                    if let Ok(i) = statics.binary_search_by_key(&e, |s| s.0) {
                        let &(_, k, m) = statics.get(i).ok_or(CheckError::Malformed(Malformed::Expr(e)))?;
                        // A foreign header and mutable storage impose independent obligations.
                        let mut required = UnsafeHazardSet::EMPTY;
                        if m == Mutbl::Mut {
                            required = required.insert(UnsafeHazard::Sync);
                        }
                        if self.reads.fn_sig(k)?.is_some_and(|s| {
                            s.header.safety == Safety::Unsafe || (m == Mutbl::Mut && s.header.abi != Abi::Rust)
                        }) {
                            required = required.insert(UnsafeHazard::Ffi);
                        }
                        if !required.is_empty() {
                            let op = if required.contains(UnsafeHazard::Ffi) {
                                UnsafeOp::ExternStatic(k)
                            } else {
                                UnsafeOp::MutStatic(k)
                            };
                            self.check_hazards(ctx, At::Expr(e), op, required)?;
                        }
                    }
                }
                Expr::Field { .. } | Expr::TupleField { .. }
                    if open && !raw && !assigned && union_fields.binary_search(&e).is_ok() =>
                {
                    self.refuse(ctx, At::Expr(e), UnsafeOp::UnionField)?;
                }
                // `naked_asm!` inside a `#[unsafe(naked)]` fn is safe to write without an
                // enclosing `unsafe` block (RFC 2972: `#[unsafe(naked)]` is the unsafe boundary),
                // except under `UnsafePolicy::ForbidNonBlessed` where all inline assembly is refused.
                Expr::Asm { options, .. } if forbid_unsafe || (open && (options & crate::asm::ASM_NAKED) == 0) => {
                    self.refuse(ctx, At::Expr(e), UnsafeOp::InlineAsm)?;
                }
                Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Paren(..)
                | Expr::Block { .. } | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. }
                | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. }
                | Expr::Become { .. } | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. }
                | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. }
                | Expr::Cast { .. } | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. }
                | Expr::Struct { .. } | Expr::Record { .. } | Expr::Index { .. } | Expr::Closure { .. }
                | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..)
                | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. }
                | Expr::OutRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => {}
            }
            // The patterns this node binds, in its context.
            match x {
                Expr::Block { stmts, .. } | Expr::ConstBlock { stmts, .. } => {
                    for &s in body.stmt_list(stmts)? {
                        if let Stmt::Let { pat, .. } = body.stmt(s)? {
                            self.union_pats(pat, ctx, &mut pats)?;
                        }
                    }
                }
                Expr::Let { pat, .. } => self.union_pats(pat, ctx, &mut pats)?,
                Expr::Match { arms, .. } => {
                    for arm in body.arm_list(arms)? {
                        self.union_pats(arm.pat, ctx, &mut pats)?;
                    }
                }
                Expr::Closure { params, .. } => {
                    for &p in body.pat_list(params)? {
                        self.union_pats(p, ctx, &mut pats)?;
                    }
                }
                Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Paren(..)
                | Expr::If { .. } | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. }
                | Expr::Return { .. } | Expr::Become { .. } | Expr::Call { .. } | Expr::MethodCall { .. }
                | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. } | Expr::Binary { .. }
                | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. } | Expr::Cast { .. }
                | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. } | Expr::Struct { .. }
                | Expr::Record { .. } | Expr::Index { .. } | Expr::FormatArgs { .. } | Expr::Await(..)
                | Expr::Do(..) | Expr::Defer(..) | Expr::AsyncBlock { .. } | Expr::Underscore
                | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. } | Expr::Asm { .. } => {}
            }
            kids.clear();
            body.children(x, &mut kids, alloc)?;
            if kids.len() > remaining.saturating_sub(stack.len()) {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            // Pushed in reverse, so the walk meets them in source order.
            for &k in kids.iter().rev() {
                let assigned = match x {
                    // The written place: its first node, and on down through fields and
                    // parentheses (the module doc).
                    Expr::Assign { lhs, .. } => k == lhs,
                    Expr::Field { .. } | Expr::TupleField { .. } | Expr::Paren(_) => assigned,
                    Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Block { .. }
                    | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. }
                    | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. }
                    | Expr::Call { .. } | Expr::MethodCall { .. } | Expr::Unary { .. } | Expr::Binary { .. }
                    | Expr::AssignOp { .. } | Expr::Ref { .. } | Expr::Cast { .. } | Expr::Tuple { .. }
                    | Expr::Array { .. } | Expr::Repeat { .. } | Expr::Struct { .. } | Expr::Record { .. }
                    | Expr::Index { .. } | Expr::Closure { .. } | Expr::FormatArgs { .. } | Expr::Await(..)
                    | Expr::Do(..) | Expr::Defer(..) | Expr::AsyncBlock { .. } | Expr::Underscore
                    | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. } | Expr::ConstBlock { .. }
                    | Expr::Asm { .. } => false,
                };
                with alloc = self.alloc { stack.try_push(Visit { e: k, ctx, assigned }) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        Ok(())
    }

    /// The operation `op` at `at`, met in `ctx`: E0133 in a safe context or in an unsafe
    /// scope that lacks the required hazard. In an `unsafe fn`'s body from edition
    /// 2024 the `unsafe-op-in-unsafe-fn` lint's finding (no level: rule 81), before 2024 nothing
    /// ([`Ctx::UnsafeFn`]).
    fn refuse(&mut self, ctx: Ctx, at: At, op: UnsafeOp) -> Result<(), Stop> {
        self.check_hazards(ctx, at, op, op.required_hazards())
    }

    fn check_hazards(&mut self, ctx: Ctx, at: At, op: UnsafeOp, required: UnsafeHazardSet) -> Result<(), Stop> {
        if ctx.skips(self.body.edition, required) {
            return Ok(());
        }
        match ctx {
            Ctx::UnsafeFn(set) if required.is_subset_of(set) => {
                let at = self.range_of(at);
                self.typed_findings.try_push(TypedFinding::UnsafeOpInUnsafeFn { op, at }).map_err(|r| table_alloc(r.why))?;
            }
            Ctx::Safe | Ctx::Block(_) | Ctx::UnsafeFn(_) =>
                self.diag(DiagCode::RequiresUnsafe, at, About::Unsafe(op)),
        }
        Ok(())
    }

    /// A call `e` of the fn item `k`: E0133 when `k` is `unsafe` or a safe `#[target_feature]`
    /// fn in a body that enables none of its features, outside `unsafe`; [`Undecided`] when the
    /// body has features of its own and the outcome would be a finding.
    fn unsafe_call(&mut self, e: ExprId, k: ItemKey, ctx: Ctx) -> Result<(), Stop> {
        if ctx.skips(self.body.edition, UnsafeHazardSet::ALL) {
            return Ok(());
        }
        let (sig, intrinsic) = self.reads.fn_sig_and_intrinsic(k)?;
        let Some(sig) = sig else { return Ok(()) };
        let attrs = self.reads.attrs(k)?;
        if sig.header.safety == Safety::Unsafe {
            if attrs.0 & crate::world::TypeAttrs::DEPRECATED_SAFE_2024 != 0 && self.body.edition < Edition::E2024 {
                return Ok(());
            }
            let op = UnsafeOp::Call(Some(k));
            let is_intrinsic = attrs.0 & crate::world::TypeAttrs::INTRINSIC != 0;
            let declared = match self.reads.fn_unsafe_hazards(k)? {
                Some(UnsafeHazards::Scoped(set)) if sig.header.abi != Abi::Rust =>
                    set.insert(UnsafeHazard::Ffi),
                Some(UnsafeHazards::Scoped(set)) => set,
                Some(UnsafeHazards::Invalid) => UnsafeHazardSet::ALL,
                Some(UnsafeHazards::Unscoped) | None if is_intrinsic => UnsafeHazardSet::EMPTY,
                Some(UnsafeHazards::Unscoped) | None => op.required_hazards(),
            };
            if !is_intrinsic {
                return self.check_hazards(ctx, At::Expr(e), op, declared);
            }
            // Missing or unclassified intrinsics remain available under plain unsafe.
            // Never let an alias (e.g. transmute renamed slice_get_unchecked) select a grant.
            let required = match intrinsic {
                Some(name) if name == Name::of("transmute") || name == Name::of("transmute_unchecked") =>
                    UnsafeHazardSet::singleton(UnsafeHazard::Transmute),
                Some(name) if name == Name::of("slice_get_unchecked") =>
                    UnsafeHazardSet::singleton(UnsafeHazard::Bounds),
                Some(_) | None => UnsafeHazardSet::ALL,
            };
            return self.check_hazards(ctx, At::Expr(e), op, declared.union(required));
        }
        match self.feature_gate(attrs, sig.header.safety)? {
            Gate::Open => {}
            Gate::Unsafe => self.refuse(ctx, At::Expr(e), UnsafeOp::TargetFeatureCall(k))?,
            Gate::FeatureBody => {
                let at = self.range_of(At::Expr(e));
                self.undecided.try_push(Undecided::TargetFeatureCall { callee: k, at }).map_err(|r| table_alloc(r.why))?;
            }
        }
        Ok(())
    }

    /// The nodes of the place under `&raw` whose operation is no read, pushed onto `out`:
    /// through parentheses and the union fields of the chain, the dereference of a raw pointer
    /// or the static at its base (the module doc).
    fn raw_place(&self, mut e: ExprId, union_fields: &[ExprId], out: &mut Vec<ExprId>) -> Result<(), Stop> {
        for _ in 0..MOST_PEELS {
            match self.body.expr(e)? {
                Expr::Paren(inner) => e = inner,
                Expr::Field { base, .. } | Expr::TupleField { base, .. } if union_fields.binary_search(&e).is_ok() => {
                    with alloc = self.alloc { out.try_push(e) }.map_err(|r| table_alloc(r.why))?;
                    e = base;
                }
                Expr::Unary { op: UnOp::Deref, .. } | Expr::Path(_) => {
                    with alloc = self.alloc { out.try_push(e) }.map_err(|r| table_alloc(r.why))?;
                    return Ok(());
                }
                Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Block { .. } | Expr::If { .. }
                | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. } | Expr::Break { .. }
                | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. } | Expr::Call { .. }
                | Expr::MethodCall { .. } | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. }
                | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. }
                | Expr::Cast { .. } | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. }
                | Expr::Struct { .. } | Expr::Record { .. } | Expr::Index { .. } | Expr::Closure { .. }
                | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..)
                | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. }
                | Expr::OutRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => return Ok(()),
            }
        }
        Err(CheckError::Limit(Limit::Table).into())
    }

    /// E0133 for each pattern under `p` that reads a union's field outside `unsafe`: a field
    /// pattern of a union struct pattern that is not `_` ("Unions", "Pattern matching on
    /// unions").
    fn union_pats(&mut self, p: PatId, ctx: Ctx, stack: &mut Vec<PatId>) -> Result<(), Stop> {
        if ctx.skips(self.body.edition, UnsafeHazardSet::singleton(UnsafeHazard::UnionField)) {
            return Ok(());
        }
        let body = self.body;
        stack.clear();
        with alloc = self.alloc { stack.try_push(p) }.map_err(|r| table_alloc(r.why))?;
        let mut remaining = body.pats.len().saturating_mul(4).saturating_add(64);
        while let Some(p) = stack.pop() {
            remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
            let available = remaining.saturating_sub(stack.len());
            match body.pat(p)? {
                Pat::Missing | Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::Range { .. } | Pat::Regex { .. } => {}
                Pat::Bind { sub, .. } => with alloc = self.alloc { stack.try_extend_from_iter(sub) }.map_err(table_alloc)?,
                Pat::Ref { inner, .. } => with alloc = self.alloc { stack.try_push(inner) }.map_err(|r| table_alloc(r.why))?,
                Pat::Tuple { elems, .. } | Pat::TupleStruct { elems, .. } | Pat::Slice { elems, .. } | Pat::Or { alts: elems } => {
                    let children = body.pat_list(elems)?;
                    if children.len() > available {
                        return Err(CheckError::Limit(Limit::Steps).into());
                    }
                    with alloc = self.alloc { stack.try_extend_from_slice(children) }.map_err(table_alloc)?;
                }
                Pat::Struct { fields, .. } => {
                    let fields = body.field_pat_list(fields)?;
                    let union = match self.pat_ty.get(p.ix()).copied() {
                        Some(ty) => self.is_union(ty)?,
                        None => return Err(CheckError::Malformed(Malformed::Pat(p)).into()),
                    };
                    if union {
                        if fields.iter().any(|f| !matches!(body.pat(f.pat), Ok(Pat::Wild))) {
                            self.refuse(ctx, At::Pat(p), UnsafeOp::UnionField)?;
                        }
                    } else {
                        if fields.len() > available {
                            return Err(CheckError::Limit(Limit::Steps).into());
                        }
                        with alloc = self.alloc { stack.try_extend_from_iter(fields.iter().map(|f| f.pat)) }.map_err(table_alloc)?;
                    }
                }
                Pat::Record { fields, .. } => {
                    let fields = body.field_pat_list(fields)?;
                    if fields.len() > available {
                        return Err(CheckError::Limit(Limit::Steps).into());
                    }
                    with alloc = self.alloc { stack.try_extend_from_iter(fields.iter().map(|f| f.pat)) }.map_err(table_alloc)?;
                }
            }
        }
        Ok(())
    }

    /// Whether `t` is a union, through references (a pattern's default binding mode matches
    /// through them).
    fn is_union(&mut self, mut t: Ty) -> Result<bool, Stop> {
        for _ in 0..MOST_PEELS {
            let view = self.view(t);
            if let TyView::Ref(_, inner) | TyView::OutRef(inner) = view {
                t = inner;
            } else if let TyView::Adt(k, _) = view {
                return Ok(self.reads.adt(k)?.is_some_and(|a| a.kind == AdtKind::Union));
            } else {
                return Ok(false);
            }
        }
        Err(CheckError::Limit(Limit::Table).into())
    }
}

#[cfg(test)]
mod tests {
    use blaze_ty::unsafe_cap::UnsafeCapSet;

    use crate::diag::UnsafeOp;
    use crate::ids::ItemKey;

    #[test]
    fn foreign_mutable_static_requires_both_ffi_and_sync() -> Result<(), crate::CheckError> {
        use blaze_ty::effect_ty::EffectRow;
        use blaze_zir::UnsafeHazards;
        use edition::{BlazeEdition, UnsafeHazard, UnsafeHazardSet};
        use crate::diag::{DiagCode, Node};
        use crate::fixture::{Bb, Fx};
        use crate::ids::{Abi, Edition, FnPtrHeader, Mutbl, Safety};
        use crate::world::Def;
        use crate::{CheckError, InferCtx, Malformed, Needs, Outcome, check};

        let alloc = blaze_own::testing::heap().alloc();
        let mut world = Fx::new();
        let unit = world.unit();
        let owner = world.func("test", 0, &[], unit, [].into());
        world.set_effect_row(owner, EffectRow::PURE);
        let item = world.func("foreign_header", 0, &[], unit, [].into());
        world.set_header(item, FnPtrHeader { abi: Abi::C, safety: Safety::Unsafe, ..FnPtrHeader::RUST });
        world.use_path("STATIC", Def::Static(item, Mutbl::Mut));
        world.finish();

        let mut body = Bb::new();
        body.body_edition(Edition::E2024);
        body.blaze_edition(Some(BlazeEdition::Blaze2026_11));
        let access = body.path(&["STATIC"]);
        body.clear_unsafe_blocks();
        let root = body.block(&[], Some(access));
        let sync = UnsafeHazardSet::singleton(UnsafeHazard::Sync);
        let ffi = UnsafeHazardSet::singleton(UnsafeHazard::Ffi);
        for (grant, reject) in [
            (UnsafeHazards::Scoped(sync), true),
            (UnsafeHazards::Scoped(ffi), true),
            (UnsafeHazards::Scoped(sync.union(ffi)), false),
            (UnsafeHazards::Unscoped, false),
        ] {
            let blocks = [(root, grant)];
            let mut view = body.view(owner, root);
            view.types = view.types.with_hazards(&blocks, None);
            let mut cx = InferCtx::analysis_in(alloc);
            let Outcome::Done(checked) = check(&view, &world, &mut cx, &Needs::new_in(alloc), alloc)? else {
                return Err(CheckError::Malformed(Malformed::HoleInAnswer));
            };
            assert_eq!(checked.diags.len(), usize::from(reject), "{grant:?}: {:?}", checked.diags);
            assert_eq!(checked.diags.iter().any(|d| {
                d.code == DiagCode::RequiresUnsafe && d.node == Some(Node::Expr(access))
            }), reject);
        }
        Ok(())
    }

    #[test]
    fn scoped_blocks_check_raw_deref_and_unsafe_calls() -> Result<(), crate::CheckError> {
        use blaze_ty::effect_ty::EffectRow;
        use blaze_zir::UnsafeHazards;
        use edition::{BlazeEdition, UnsafeHazard, UnsafeHazardSet};
        use crate::body::{Expr, UnOp};
        use crate::diag::{DiagCode, Node};
        use crate::fixture::{Bb, Fx};
        use crate::ids::{Abi, Edition, FnPtrHeader, Mutbl, Safety};
        use crate::portable::PNode;
        use crate::world::TypeAttrs;
        use crate::{CheckError, InferCtx, Malformed, Needs, Outcome, check};

        let alloc = blaze_own::testing::heap().alloc();
        let mut world = Fx::new();
        let unit = world.unit();
        let ptr = world.ty(PNode::Ptr(Mutbl::Not, unit));
        let owner = world.func("test", 0, &[ptr], unit, [].into());
        world.set_effect_row(owner, EffectRow::PURE);
        let unsafe_owner = world.func("unsafe_test", 0, &[ptr], unit, [].into());
        world.set_header(unsafe_owner, FnPtrHeader { safety: Safety::Unsafe, ..FnPtrHeader::RUST });
        world.set_effect_row(unsafe_owner, EffectRow::PURE);
        let scoped = |h| UnsafeHazards::Scoped(UnsafeHazardSet::singleton(h));
        for name in ["ffi_fn", "ptr_fn", "foreign_ptr", "transmute", "slice_get_unchecked"] {
            let item = world.func(name, 0, &[], unit, [].into());
            let abi = if name == "foreign_ptr" { Abi::C } else { Abi::Rust };
            world.set_header(item, FnPtrHeader { abi, safety: Safety::Unsafe, ..FnPtrHeader::RUST });
            world.set_effect_row(item, EffectRow::PURE);
            if name == "ptr_fn" || name == "foreign_ptr" {
                world.unsafe_hazards.insert(item, scoped(UnsafeHazard::Ptr));
            } else if name != "ffi_fn" {
                world.set_attrs(item, TypeAttrs(TypeAttrs::INTRINSIC));
            }
        }
        world.finish();
        let bounds = scoped(UnsafeHazard::Bounds);
        let both = UnsafeHazardSet::singleton(UnsafeHazard::Ptr).insert(UnsafeHazard::Ffi);
        for (grant, name, reject_ptr, reject_call) in [
            (scoped(UnsafeHazard::Ffi), "foreign_ptr", true, true),
            (scoped(UnsafeHazard::Ptr), "foreign_ptr", false, true),
            (UnsafeHazards::Scoped(both), "foreign_ptr", false, false),
            (scoped(UnsafeHazard::Ptr), "ptr_fn", false, false),
            (bounds, "ptr_fn", true, true),
            (bounds, "ffi_fn", true, true),
            (scoped(UnsafeHazard::Ptr), "ffi_fn", false, true),
            (scoped(UnsafeHazard::Ffi), "ffi_fn", true, false),
            (UnsafeHazards::Unscoped, "ffi_fn", false, false),
            (UnsafeHazards::Invalid, "ffi_fn", true, true),
            (bounds, "transmute", true, true),
            (bounds, "slice_get_unchecked", true, false),
            (scoped(UnsafeHazard::Transmute), "transmute", true, false),
        ] {
            let mut body = Bb::new();
            body.body_edition(Edition::E2024);
            body.blaze_edition(Some(BlazeEdition::Blaze2026_11));
            let p = body.param("ptr");
            let operand = body.local(p);
            let deref = body.e(Expr::Unary { op: UnOp::Deref, operand });
            let stmt = body.semi(deref);
            let callee = body.path(&[name]);
            let call = body.call(callee, &[]);
            body.clear_unsafe_blocks();
            let root = body.block(&[stmt], Some(call));
            let blocks = [(root, grant)];
            for item in [owner, unsafe_owner] {
                let mut view = body.view(item, root);
                if item == unsafe_owner {
                    view.unsafe_blocks = &[];
                    view.types = view.types.with_hazards(&[], Some(grant));
                } else {
                    view.types = view.types.with_hazards(&blocks, None);
                }
                let mut cx = InferCtx::analysis_in(alloc);
                let result = check(&view, &world, &mut cx, &Needs::new_in(alloc), alloc)?;
                let Outcome::Done(checked) = result else {
                    return Err(CheckError::Malformed(Malformed::HoleInAnswer));
                };
                let rejected = |expr| checked.diags.iter().any(|d| {
                    d.code == DiagCode::RequiresUnsafe && d.node == Some(Node::Expr(expr))
                });
                assert_eq!(rejected(deref), reject_ptr, "{grant:?} {name}: {:?}", checked.diags);
                assert_eq!(rejected(call), reject_call, "{grant:?} {name}: {:?}", checked.diags);
                assert_eq!(rejected(root), item == owner && grant == UnsafeHazards::Invalid);
                assert_eq!(checked.diags.len(), usize::from(reject_ptr) + usize::from(reject_call)
                    + usize::from(grant == UnsafeHazards::Invalid), "{:?}", checked.diags);
            }
        }
        Ok(())
    }

    #[test]
    fn owner_grants_intersect_and_pointer_calls_require_all_hazards() -> Result<(), crate::CheckError> {
        use blaze_ty::effect_ty::{EffectRow, EffectRowSet};
        use blaze_zir::UnsafeHazards;
        use edition::{BlazeEdition, UnsafeHazard, UnsafeHazardSet};
        use crate::diag::{DiagCode, Node};
        use crate::fixture::{Bb, Fx};
        use crate::ids::{Edition, FnPtrHeader, Safety};
        use crate::portable::PNode;
        use crate::{CheckError, InferCtx, Malformed, Needs, Outcome, check};

        let alloc = blaze_own::testing::heap().alloc();
        let mut world = Fx::new();
        let unit = world.unit();
        let io = world.list(&[unit]);
        let header = FnPtrHeader { safety: Safety::Unsafe, ..FnPtrHeader::RUST };
        let ptr = world.ty(PNode::FnPtr(io, header));
        let scoped = world.func("scoped", 0, &[ptr], unit, [].into());
        let plain = world.func("plain", 0, &[ptr], unit, [].into());
        for owner in [scoped, plain] {
            world.set_header(owner, header);
            world.set_effect_row(owner, EffectRow::PURE);
            let slot = (blaze_ty::CallableCapture::None, EffectRowSet::PURE);
            world.param_callables.insert(owner, std::vec![Some(slot)]);
        }
        let ffi = UnsafeHazards::Scoped(UnsafeHazardSet::singleton(UnsafeHazard::Ffi));
        world.unsafe_hazards.insert(scoped, ffi);
        world.finish();
        let mut body = Bb::new();
        body.body_edition(Edition::E2024);
        body.blaze_edition(Some(BlazeEdition::Blaze2026_11));
        let param = body.param("callback");
        let callee = body.local(param);
        let call = body.call(callee, &[]);
        body.clear_unsafe_blocks();
        for (owner, written, reject) in [
            (scoped, None, true),
            (scoped, Some(UnsafeHazards::Unscoped), true),
            (plain, Some(ffi), true),
            (plain, None, false),
        ] {
            let mut view = body.view(owner, call);
            view.types = view.types.with_hazards(&[], written);
            let mut cx = InferCtx::analysis_in(alloc);
            let Outcome::Done(checked) = check(&view, &world, &mut cx, &Needs::new_in(alloc), alloc)? else {
                return Err(CheckError::Malformed(Malformed::HoleInAnswer));
            };
            assert_eq!(checked.diags.len(), usize::from(reject), "{:?}", checked.diags);
            assert_eq!(checked.diags.iter().any(|d| {
                d.code == DiagCode::RequiresUnsafe && d.node == Some(Node::Expr(call))
            }), reject);
        }
        Ok(())
    }

    #[test]
    fn unsafe_op_maps_to_least_privilege_capabilities() {
        let item = ItemKey(0xDEAD_BEEF);

        assert_eq!(UnsafeOp::Call(Some(item)).required_cap(), UnsafeCapSet::FFI);
        assert_eq!(UnsafeOp::Call(None).required_cap(), UnsafeCapSet::ALL);
        assert_eq!(UnsafeOp::TargetFeatureCall(item).required_cap(), UnsafeCapSet::ASM);
        assert_eq!(UnsafeOp::RawDeref.required_cap(), UnsafeCapSet::RAW_PTR);
        assert_eq!(UnsafeOp::MutStatic(item).required_cap(), UnsafeCapSet::STATIC_MUT);
        assert_eq!(
            UnsafeOp::ExternStatic(item).required_cap(),
            UnsafeCapSet::FFI.union(UnsafeCapSet::STATIC_MUT)
        );
        assert_eq!(UnsafeOp::UnionField.required_cap(), UnsafeCapSet::TRANSMUTE);
        assert_eq!(UnsafeOp::InlineAsm.required_cap(), UnsafeCapSet::ASM);

        // Legacy `unsafe { ... }` (`UnsafeCapSet::ALL`) permits every UnsafeOp.
        let all_ops = [
            UnsafeOp::Call(Some(item)),
            UnsafeOp::Call(None),
            UnsafeOp::TargetFeatureCall(item),
            UnsafeOp::RawDeref,
            UnsafeOp::MutStatic(item),
            UnsafeOp::ExternStatic(item),
            UnsafeOp::UnionField,
            UnsafeOp::InlineAsm,
        ];
        for op in all_ops {
            assert!(op.is_allowed_by(UnsafeCapSet::ALL));
            assert!(!op.is_allowed_by(UnsafeCapSet::NONE));
            assert!(!op.is_allowed_by(UnsafeCapSet::BOUNDS));
        }

        // Scoped `unsafe(raw_ptr)` allows RawDeref only, denying UnionField/InlineAsm/FFI.
        assert!(UnsafeOp::RawDeref.is_allowed_by(UnsafeCapSet::RAW_PTR));
        assert!(!UnsafeOp::UnionField.is_allowed_by(UnsafeCapSet::RAW_PTR));
        assert!(!UnsafeOp::InlineAsm.is_allowed_by(UnsafeCapSet::RAW_PTR));
        assert!(!UnsafeOp::Call(Some(item)).is_allowed_by(UnsafeCapSet::RAW_PTR));
        assert!(!UnsafeOp::ExternStatic(item).is_allowed_by(UnsafeCapSet::FFI));
        assert!(
            UnsafeOp::ExternStatic(item)
                .is_allowed_by(UnsafeCapSet::FFI.union(UnsafeCapSet::STATIC_MUT))
        );
    }

    #[test]
    fn blessed_platform_crates_require_trusted_origin() {
        use super::{UnsafeDisallowedDiag, UnsafeDisallowedKind, UnsafePolicy, is_blessed_platform_crate};
        use crate::ids::Range;

        assert!(is_blessed_platform_crate("core", true));
        assert!(is_blessed_platform_crate("std", true));
        assert!(is_blessed_platform_crate("bstd", true));
        assert!(is_blessed_platform_crate("blaze_own", true));
        assert!(is_blessed_platform_crate("blaze_sys", true));
        assert!(is_blessed_platform_crate("blaze_std", true));
        // Anti-spoofing: a crates.io or remote crate merely named `core` is NEVER blessed.
        assert!(!is_blessed_platform_crate("core", false));
        assert!(!is_blessed_platform_crate("std", false));
        assert!(!is_blessed_platform_crate("bstd", false));
        assert!(!is_blessed_platform_crate("evil_crate", true));

        assert!(!UnsafePolicy::Allow.forbids_non_blessed());
        assert!(UnsafePolicy::ForbidNonBlessed.forbids_non_blessed());
        assert_ne!(UnsafePolicy::Allow.tag(), UnsafePolicy::ForbidNonBlessed.tag());

        let diag = UnsafeDisallowedDiag {
            kind: UnsafeDisallowedKind::UnsafeBlock,
            at: Range { start: 0, end: 10 },
        };
        let alloc = blaze_own::testing::heap().alloc();
        let rendered = blaze_own::format_in!(alloc, "{diag}");
        assert!(rendered.as_str().contains("--allow-unsafe"));
    }

    #[test]
    fn check_body_unsafe_policy_covers_unsafe_fn_blocks_and_asm() {
        use super::{
            UnsafeDisallowedDiag, UnsafeDisallowedKind, UnsafePolicy, check_body_unsafe_policy,
            first_body_unsafe_violation,
        };
        use crate::asm::{ASM_NAKED, AsmArch};
        use crate::body::{BodyView, Expr};
        use crate::ids::{Edition, ExprId, List, Range, ScopeId};
        use crate::portable::PTys;

        fn body_with<'b>(
            exprs: &'b [Expr],
            expr_ranges: &'b [Range],
            unsafe_blocks: &'b [ExprId],
        ) -> BodyView<'b> {
            BodyView {
                owner: ItemKey(1),
                edition: Edition::E2024,
                blaze_edition: None,
                params: &[],
                root: ExprId(0),
                exprs,
                expr_ranges,
                pats: &[],
                pat_ranges: &[],
                stmts: &[],
                expr_lists: &[],
                pat_lists: &[],
                stmt_lists: &[],
                arms: &[],
                field_inits: &[],
                field_pats: &[],
                paths: &[],
                segments: &[],
                segment_ranges: &[],
                types: PTys::EMPTY,
                type_lists: &[],
                type_list_ranges: &[],
                method_name_ranges: &[],
                opt_types: &[],
                fmt_uses: &[],
                coroutine: None,
                super_lets: &[],
                fn_mode: blaze_zir::FnMode::Exec,
                source_exprs: &[],
                source_pats: &[],
                ghost_lets: &[],
                ghost_blocks: &[],
                proof_blocks: &[],
                decreases: &[],
                recommends: &[],
                asm_pieces: &[],
                asm_operands: &[],
                asm_clobbers: &[],
                asm_text: "",
                call_arg_ints: &[],
                legacy_args: &[],
                unsafe_blocks,
                synthetic_matches: &[],
                expr_editions: &[],
                pat_editions: &[],
                record_expr_schemas: &[],
                closure_param_regions: &[],
                loop_marks: &[],
                for_indices_loops: &[],
                mut_method_bases: &[],
                requires: &[],
                ensures: &[],
                ensures_ret: None,
                region_stmts: &[],
                with_stmts: &[],
                with_blocks: &[],
                pat_regions: &[],
                expr_regions: &[],
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let safe_block = Expr::Block { stmts: List::EMPTY, tail: None, scope: ScopeId(0) };
        let inline_asm = Expr::Asm {
            pieces: List::EMPTY,
            operands: List::EMPTY,
            options: 0,
            clobber_abis: List::EMPTY,
            arch: AsmArch::Aarch64,
        };
        let naked_asm = Expr::Asm {
            pieces: List::EMPTY,
            operands: List::EMPTY,
            options: ASM_NAKED,
            clobber_abis: List::EMPTY,
            arch: AsmArch::Aarch64,
        };

        // 1. Clean safe body -> zero diagnostics, None first violation.
        let clean_exprs = [safe_block];
        let clean_ranges = [Range { start: 0, end: 2 }];
        let clean_body = body_with(&clean_exprs, &clean_ranges, &[]);
        let mut out = crate::scratch_vec(alloc);
        assert!(with alloc = alloc { check_body_unsafe_policy(&clean_body, false, UnsafePolicy::ForbidNonBlessed, false, &mut out) }.is_ok());
        assert!(out.is_empty());
        assert_eq!(
            first_body_unsafe_violation(&clean_body, false, UnsafePolicy::ForbidNonBlessed, false),
            None
        );

        // 2. Body combining unsafe fn, unsafe block, normal asm!, and naked_asm!.
        let mixed_exprs = [safe_block, inline_asm, naked_asm];
        let mixed_ranges = [
            Range { start: 10, end: 20 },
            Range { start: 25, end: 35 },
            Range { start: 40, end: 52 },
        ];
        let unsafe_blocks = [ExprId(0)];
        let mixed_body = body_with(&mixed_exprs, &mixed_ranges, &unsafe_blocks);

        assert!(with alloc = alloc { check_body_unsafe_policy(&mixed_body, true, UnsafePolicy::ForbidNonBlessed, false, &mut out) }.is_ok());
        assert_eq!(
            out.as_slice(),
            &[
                UnsafeDisallowedDiag { kind: UnsafeDisallowedKind::UnsafeFn, at: Range::default() },
                UnsafeDisallowedDiag { kind: UnsafeDisallowedKind::UnsafeBlock, at: mixed_ranges[0] },
                UnsafeDisallowedDiag { kind: UnsafeDisallowedKind::InlineAsm, at: mixed_ranges[1] },
                UnsafeDisallowedDiag { kind: UnsafeDisallowedKind::InlineAsm, at: mixed_ranges[2] },
            ]
        );
        assert_eq!(
            first_body_unsafe_violation(&mixed_body, true, UnsafePolicy::ForbidNonBlessed, false),
            Some(UnsafeDisallowedDiag { kind: UnsafeDisallowedKind::UnsafeFn, at: Range::default() })
        );
        assert_eq!(
            first_body_unsafe_violation(&mixed_body, false, UnsafePolicy::ForbidNonBlessed, false),
            Some(UnsafeDisallowedDiag { kind: UnsafeDisallowedKind::UnsafeBlock, at: mixed_ranges[0] })
        );

        // 3. Body with only Expr::Asm (no unsafe fn / block).
        let asm_only_exprs = [naked_asm];
        let asm_only_ranges = [Range { start: 5, end: 18 }];
        let asm_only_body = body_with(&asm_only_exprs, &asm_only_ranges, &[]);
        assert_eq!(
            first_body_unsafe_violation(&asm_only_body, false, UnsafePolicy::ForbidNonBlessed, false),
            Some(UnsafeDisallowedDiag { kind: UnsafeDisallowedKind::InlineAsm, at: asm_only_ranges[0] })
        );

        // 4. Blessed crate or UnsafePolicy::Allow produces zero diagnostics.
        out.clear();
        assert!(with alloc = alloc { check_body_unsafe_policy(&mixed_body, true, UnsafePolicy::ForbidNonBlessed, true, &mut out) }.is_ok());
        assert!(with alloc = alloc { check_body_unsafe_policy(&mixed_body, true, UnsafePolicy::Allow, false, &mut out) }.is_ok());
        assert!(out.is_empty());
        assert_eq!(
            first_body_unsafe_violation(&mixed_body, true, UnsafePolicy::ForbidNonBlessed, true),
            None
        );
        assert_eq!(
            first_body_unsafe_violation(&mixed_body, true, UnsafePolicy::Allow, false),
            None
        );
    }
}
