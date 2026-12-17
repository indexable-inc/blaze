//! Bodies built by hand as columns, checked by blaze-typeck over a small world, built, verified
//! and run on blaze-lir's evaluator.

use alloc::alloc::Global;
use alloc::format;
use alloc::string::String;
use blaze_own::blaze_int::{Cast, idx, len32};
use blaze_own::cap::Vec as CapVec;
use crate::guarded::{Guarded, guard};

use blaze_lir::Ty;
use blaze_lir::eval::{Outcome as Run, Val};
use blaze_lir::func::SigId;
use blaze_own::Alloc;
use blaze_sim::{Broke, Config, Tape};
use blaze_typeck::InferCtx;
use blaze_typeck::{
    Adt, AdtKind, Arm, AssocItem, BinOp, BindAnn, BodyPath, BodyView, CtorKind, Def, Edition, Expr, ExprId, Fetch,
    Field, FieldInit, FieldPat, FnSig, Hidden, ImplHeader, IntSuffix, IntTy, ItemKey, LangItem, List, Lit, Mutbl, Name,
    Needs, Outcome, PClause, PNode, PTy, PTys, PatId, PathIdx, PathRes, Pat, PortableTys, Predicates, Range, ScopeId,
    Seal, Segment, Shape, Stmt, StmtId, TypeAttrs, UintTy, Variant, World,
};

use crate::data::DataRecord;
use crate::layout::ReprAttrs;
use crate::test_fixtures::Fixture;
use crate::{Abi, Adts, BuildError, Built, Instance, Intrinsic, StaticItem, Subst};

const VGET: ItemKey = ItemKey(8);

#[track_caller]
fn fixture_ok<T, E: core::fmt::Debug>(result: Result<T, E>, message: &str) -> T {
    match result {
        Ok(value) => value,
        Err(err) => panic!("{message}: {err:?}"),
    }
}

/// A fixture must answer every query. Keep pending questions distinct from checker errors.
fn check_fixture<'a>(
    view: &BodyView<'_>, world: &impl World, alloc: Alloc<'a>,
) -> Result<blaze_typeck::Checked<'a>, String> {
    let mut ty = InferCtx::new_in(alloc);
    match blaze_typeck::check(view, world, &mut ty, &Needs::new_in(alloc), alloc) {
        Ok(Outcome::Done(checked)) => Ok(checked),
        Ok(Outcome::Need(needs)) => Err(format!("the check of {:?} needed {:?}", view.owner, needs.questions)),
        Err(error) => Err(format!("the check of {:?} failed: {error:?}", view.owner)),
    }
}

#[track_caller]
fn checked_fixture<'a>(view: &BodyView<'_>, world: &impl World, alloc: Alloc<'a>) -> blaze_typeck::Checked<'a> {
    fixture_ok(check_fixture(view, world, alloc), "type check")
}

/// A body under construction, with the literal values its form does not hold.
struct BodyBuf {
    exprs: crate::guarded::Guarded<'static, blaze_own::cap::Vec<Expr>>,
    expr_ranges: crate::guarded::Guarded<'static, blaze_own::cap::Vec<Range>>,
    pats: crate::guarded::Guarded<'static, blaze_own::cap::Vec<Pat>>,
    pat_ranges: crate::guarded::Guarded<'static, blaze_own::cap::Vec<Range>>,
    pat_lists: crate::guarded::Guarded<'static, blaze_own::cap::Vec<PatId>>,
    stmts: crate::guarded::Guarded<'static, blaze_own::cap::Vec<Stmt>>,
    expr_lists: crate::guarded::Guarded<'static, blaze_own::cap::Vec<ExprId>>,
    stmt_lists: crate::guarded::Guarded<'static, blaze_own::cap::Vec<StmtId>>,
    arms: crate::guarded::Guarded<'static, blaze_own::cap::Vec<Arm>>,
    field_inits: crate::guarded::Guarded<'static, blaze_own::cap::Vec<FieldInit>>,
    paths: crate::guarded::Guarded<'static, blaze_own::cap::Vec<BodyPath>>,
    segments: crate::guarded::Guarded<'static, blaze_own::cap::Vec<Segment>>,
    params: crate::guarded::Guarded<'static, blaze_own::cap::Vec<PatId>>,
    types: PortableTys<'static>,
    lits: crate::guarded::Guarded<'static, blaze_own::cap::Vec<(ExprId, u128)>>,
    pat_lits: crate::guarded::Guarded<'static, blaze_own::cap::Vec<(PatId, u128)>>,
    strs: crate::guarded::Guarded<'static, blaze_own::cap::Vec<(ExprId, &'static str)>>,
    /// String literal patterns' texts (`Adts::str_pat`).
    pat_strs: crate::guarded::Guarded<'static, blaze_own::cap::Vec<(PatId, &'static str)>>,
    /// Struct patterns' `name: pat` fields (`BodyView::field_pats`).
    field_pats: crate::guarded::Guarded<'static, blaze_own::cap::Vec<FieldPat>>,
    /// `asm!`s' template pieces, operands and text (`BodyView::asm_*`; tests/asm.rs).
    asm_pieces: crate::guarded::Guarded<'static, blaze_own::cap::Vec<blaze_typeck::AsmPiece>>,
    asm_operands: crate::guarded::Guarded<'static, blaze_own::cap::Vec<blaze_typeck::AsmOperand>>,
    asm_text: &'static str,
    /// Call arguments' literal values for `#[rustc_legacy_const_generics]` (`BodyView::call_arg_ints`).
    call_arg_ints: crate::guarded::Guarded<'static, blaze_own::cap::Vec<(ExprId, u128)>>,
    /// Every expression made, as `BodyView::unsafe_blocks`: a test body is checked as written
    /// inside `unsafe`, so its intrinsic calls and `asm!`s need no block (the unsafety check's
    /// own tests are blaze-ladder's tests/front2_unsafety.rs).
    unsafe_blocks: crate::guarded::Guarded<'static, blaze_own::cap::Vec<ExprId>>,
    /// The body's Rust edition (`BodyView::edition`, default 2024).
    edition: Edition,
    /// The body's Blaze edition (`BodyView::blaze_edition`, default `None`).
    blaze_edition: Option<blaze_typeck::BlazeEdition>,
}

impl BodyBuf {
    fn new() -> BodyBuf {
        let alloc = blaze_own::testing::heap().alloc();
        BodyBuf {
            exprs: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            expr_ranges: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            pats: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            pat_ranges: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            pat_lists: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            stmts: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            expr_lists: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            stmt_lists: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            arms: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            field_inits: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            paths: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            segments: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            params: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            types: PortableTys::new_in(alloc),
            lits: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            pat_lits: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            strs: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            pat_strs: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            field_pats: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            asm_pieces: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            asm_operands: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            asm_text: "",
            call_arg_ints: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            unsafe_blocks: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            edition: Edition::E2024,
            blaze_edition: None,
        }
    }

    fn e(&mut self, e: Expr) -> ExprId {
        let at = fixture_ok(len32(self.exprs.0.len()), "fixture row fits u32");
        with alloc = blaze_own::testing::heap().alloc() {
            self.unsafe_blocks.0.push(ExprId(at));
            self.exprs.0.push(e);
            self.expr_ranges.0.push(Range { start: at, end: at + 1 });
        }
        ExprId(at)
    }

    fn set(&mut self, at: ExprId, e: Expr) {
        self.exprs.0[at.ix()] = e;
    }

    fn int(&mut self, value: u128, suffix: Option<IntSuffix>) -> ExprId {
        let e = self.e(Expr::Lit(Lit::Int(suffix)));
        with alloc = blaze_own::testing::heap().alloc() {
            self.lits.0.push((e, value));
        }
        e
    }

    fn bin(&mut self, op: BinOp, lhs: ExprId, rhs: ExprId) -> ExprId {
        self.e(Expr::Binary { op, lhs, rhs })
    }

    fn pat(&mut self, p: Pat) -> PatId {
        let at = fixture_ok(len32(self.pats.0.len()), "fixture row fits u32");
        with alloc = blaze_own::testing::heap().alloc() {
            self.pats.0.push(p);
            self.pat_ranges.0.push(Range { start: at, end: at + 1 });
        }
        PatId(at)
    }

    fn bind(&mut self, name: &str) -> PatId {
        self.pat(Pat::Bind { ann: BindAnn { by_ref: None, mutable: true }, name: Name::of(name), sub: None, ty: None })
    }

    fn pat_int(&mut self, value: u128) -> PatId {
        let p = self.pat(Pat::Lit(Lit::Int(None)));
        with alloc = blaze_own::testing::heap().alloc() {
            self.pat_lits.0.push((p, value));
        }
        p
    }

    fn local(&mut self, p: PatId) -> ExprId {
        self.e(Expr::Local(p))
    }

    fn block(&mut self, stmts: &[Stmt], tail: Option<ExprId>) -> ExprId {
        let start = fixture_ok(len32(self.stmt_lists.0.len()), "fixture row fits u32");
        for &s in stmts {
            let id = StmtId(fixture_ok(len32(self.stmts.0.len()), "fixture row fits u32"));
            with alloc = blaze_own::testing::heap().alloc() {
                self.stmts.0.push(s);
                self.stmt_lists.0.push(id);
            }
        }
        let stmts = List { start, len: fixture_ok(len32(self.stmt_lists.0.len()), "fixture row fits u32") - start };
        self.e(Expr::Block { stmts, tail, scope: ScopeId(0) })
    }

    fn path(&mut self, name: &str) -> PathIdx {
        let start = fixture_ok(len32(self.segments.0.len()), "fixture row fits u32");
        with alloc = blaze_own::testing::heap().alloc() {
            self.segments.0.push(Segment { name: Name::of(name), generic_args: List::EMPTY, has_args: false });
        }
        let at = fixture_ok(len32(self.paths.0.len()), "fixture row fits u32");
        with alloc = blaze_own::testing::heap().alloc() {
            self.paths.0.push(BodyPath { scope: ScopeId(0), segments: List { start, len: 1 }, lang: None, anchor: None, inferred_enum: false });
        }
        PathIdx(at)
    }

    fn exprs_list(&mut self, items: &[ExprId]) -> List {
        let start = fixture_ok(len32(self.expr_lists.0.len()), "fixture row fits u32");
        with alloc = blaze_own::testing::heap().alloc() {
            self.expr_lists.0.extend_from_slice(items);
        }
        List { start, len: fixture_ok(len32(items.len()), "fixture row fits u32") }
    }

    fn pats_list(&mut self, items: &[PatId]) -> List {
        let start = fixture_ok(len32(self.pat_lists.0.len()), "fixture row fits u32");
        with alloc = blaze_own::testing::heap().alloc() {
            self.pat_lists.0.extend_from_slice(items);
        }
        List { start, len: fixture_ok(len32(items.len()), "fixture row fits u32") }
    }

    /// `(elems..)`.
    fn tuple(&mut self, elems: &[ExprId]) -> ExprId {
        let elems = self.exprs_list(elems);
        self.e(Expr::Tuple { elems })
    }

    /// `[elems..]`.
    fn array(&mut self, elems: &[ExprId]) -> ExprId {
        let elems = self.exprs_list(elems);
        self.e(Expr::Array { elems })
    }

    /// `base.index`.
    fn tfield(&mut self, base: ExprId, index: u32) -> ExprId {
        self.e(Expr::TupleField { base, index })
    }

    /// `base.name`.
    fn field(&mut self, base: ExprId, name: &str) -> ExprId {
        self.e(Expr::Field { base, name: Name::of(name) })
    }

    /// `base[index]`.
    fn index(&mut self, base: ExprId, index: ExprId) -> ExprId {
        self.e(Expr::Index { base, index })
    }

    /// `name(args..)`.
    fn call(&mut self, name: &str, args: &[ExprId]) -> ExprId {
        let path = self.path(name);
        let callee = self.e(Expr::Path(path));
        let args = self.exprs_list(args);
        self.e(Expr::Call { callee, args })
    }

    /// `while cond { body.. }` as `loop { if cond { body.. } else { break } }`.
    fn while_(&mut self, cond: ExprId, body: &[Stmt]) -> ExprId {
        let lp = self.e(Expr::Missing);
        let then = self.block(body, None);
        let brk = self.e(Expr::Break { value: None, target: lp });
        let else_ = self.block(&[], Some(brk));
        let iff = self.e(Expr::If { cond, then, else_: Some(else_) });
        let body = self.block(&[], Some(iff));
        self.set(lp, Expr::Loop { body });
        lp
    }

    fn view(&self, owner: ItemKey, root: ExprId) -> BodyView<'_> {
        BodyView {
            owner,
            edition: self.edition,
            blaze_edition: self.blaze_edition,
            params: &self.params.0,
            root,
            exprs: &self.exprs.0,
            expr_ranges: &self.expr_ranges.0,
            pats: &self.pats.0,
            pat_ranges: &self.pat_ranges.0,
            stmts: &self.stmts.0,
            expr_lists: &self.expr_lists.0,
            pat_lists: &self.pat_lists.0,
            stmt_lists: &self.stmt_lists.0,
            arms: &self.arms.0,
            field_inits: &self.field_inits.0,
            field_pats: &self.field_pats.0,
            paths: &self.paths.0,
            segments: &self.segments.0,
            segment_ranges: &[],
            types: self.types.view(),
            type_lists: &[],
            type_list_ranges: &[],
            method_name_ranges: &[],
            opt_types: &[],
            fmt_uses: &[],
            coroutine: None,
            super_lets: &[],
            fn_mode: blaze_typeck::FnMode::Exec,
            source_exprs: &[],
            source_pats: &[],
            ghost_lets: &[],
            ghost_blocks: &[],
            proof_blocks: &[],
            decreases: &[],
            recommends: &[],
            asm_pieces: &self.asm_pieces.0,
            asm_operands: &self.asm_operands.0,
            asm_clobbers: &[],
            asm_text: self.asm_text,
            call_arg_ints: &self.call_arg_ints.0,
            legacy_args: &[],
            unsafe_blocks: &self.unsafe_blocks.0,
            synthetic_matches: &[],
            // A test body is one edition's text: no word of it was written by another's macro.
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
}

struct Fun {
    key: ItemKey,
    fn_mode: blaze_typeck::FnMode,
    name: Name,
    /// Its own generic parameters, `Param(0..generics)` in its types.
    generics: u32,
    inputs: Guarded<'static, CapVec<PTy>>,
    labels: Vec<Option<Name>, Global>,
    defaults: &'static [bool],
    output: PTy,
    /// Its `#[rustc_legacy_const_generics(..)]` positions (`FnSig::legacy_const_generics`,
    /// `Adts::legacy_const_generics`); empty for most.
    legacy_const_generics: Guarded<'static, CapVec<u32>>,
}

struct Struct {
    key: ItemKey,
    kind: AdtKind,
    generics: u32,
    variants: Guarded<'static, CapVec<Variant>>,
    fields: Guarded<'static, CapVec<Field>>,
}

/// Fns and structs by one-segment name; one type table for all their types.
struct TestWorld {
    tracking_queries: core::cell::Cell<usize>,
    types: PortableTys<'static>,
    nominal: Option<comptime_body::NominalAlias>,
    /// What [`Adts::panic`] answers (tests/unwind.rs sets `Unwind`).
    panic: crate::Panic,
    /// What [`Adts::overflow_checks`] answers.
    overflow: crate::OverflowChecks,
    /// What [`Adts::ub_checks`] answers.
    ub: crate::UbChecks,
    fns: crate::guarded::Guarded<'static, blaze_own::cap::Vec<Fun>>,
    call_report: Option<Guarded<'static, blaze_typeck::CheckExtrasReport>>,
    structs: crate::guarded::Guarded<'static, blaze_own::cap::Vec<Struct>>,
    /// The fns declared `extern "C"`; every other is of the Rust ABI.
    c_abi: crate::guarded::Guarded<'static, blaze_own::cap::Vec<ItemKey>>,
    /// The fns declared `extern "rust-call"` (to the builder only: the checker sees them as
    /// Rust fns, which types their bodies and calls the same).
    rust_call: crate::guarded::Guarded<'static, blaze_own::cap::Vec<ItemKey>>,
    /// The `panic_bounds_check` lang item fn, if declared.
    bounds: Option<ItemKey>,
    /// The `drop_in_place` lang item fn, if declared.
    drop_in_place: Option<ItemKey>,
    /// The `panic_cannot_unwind` lang item fn, if declared (tests/nounwind.rs).
    cannot_unwind: Option<ItemKey>,
    /// Per struct with a `Drop` impl: the struct, and the `Drop::drop` fn its drop calls.
    drops: crate::guarded::Guarded<'static, blaze_own::cap::Vec<(ItemKey, ItemKey)>>,
    /// The fns declared `#[rustc_intrinsic]`, and which intrinsic each is.
    intrinsics: crate::guarded::Guarded<'static, blaze_own::cap::Vec<(ItemKey, Intrinsic)>>,
    /// The ADTs with `repr` attributes; every other is `repr(Rust)`.
    reprs: crate::guarded::Guarded<'static, blaze_own::cap::Vec<(ItemKey, ReprAttrs)>>,
    /// The `static` items a path may name.
    statics: crate::guarded::Guarded<'static, blaze_own::cap::Vec<(ItemKey, StaticItem)>>,
    /// The `const` items and their evaluated values (`None`: the evaluator gave none).
    consts: Vec<(ItemKey, Option<DataRecord<Global>>), Global>,
    const_block: Option<(ItemKey, ExprId, DataRecord<Global>)>,
    /// The promoted borrows and their evaluated values (`None`: the evaluator gave none).
    promoted: Vec<(ExprId, Option<DataRecord<Global>>), Global>,
    /// Every item's const generic parameters (`World::const_params`), by index, their types of
    /// this world's table, and the one-segment names that resolve to them as `Def::TyParam`
    /// (tests/const_paths.rs).
    const_params: crate::guarded::Guarded<'static, blaze_own::cap::Vec<(u32, PTy)>>,
    param_names: crate::guarded::Guarded<'static, blaze_own::cap::Vec<(Name, u32)>>,
    /// What `Adts::const_fn_instance` answers: the instance a constant's fn relocation names.
    const_fns: crate::guarded::Guarded<'static, blaze_own::cap::Vec<(crate::InstanceKey, Instance)>>,
    /// `#[lang = "deref"] trait Deref { type Target; }` (`DEREF`) and its one impl (`DEREF_IMPL`):
    /// `impl Deref for <self> { type Target = <target>; }`, both types of this world's table.
    deref: Option<(PTy, PTy)>,
    deref_generics: u32,
    /// The trait's associated type, and the impl's `Target`.
    deref_defs: crate::guarded::Guarded<'static, blaze_own::cap::Vec<blaze_typeck::AssocTyDef>>,
    deref_assoc: crate::guarded::Guarded<'static, blaze_own::cap::Vec<(Name, PTy)>>,
    /// What `Adts::deref_fn(Not)` answers: the fn a call at `[Self]` runs.
    deref_fn: Option<ItemKey>,
    /// The ADT `Adts::lang_adt(ManuallyDrop)` answers.
    manually_drop: Option<ItemKey>,
    /// The ADT `Adts::lang_adt(OwnedBox)` answers (tests/box_moves.rs).
    owned_box: Option<ItemKey>,
    /// The fixture solver of `LayoutFacts::normalize`: `<self_ as Deref>::Target = target`,
    /// both types of this world's table (tests/projections.rs).
    projs: crate::guarded::Guarded<'static, blaze_own::cap::Vec<(PTy, PTy)>>,
    /// A fn's where-clauses (`T: Deref`), their types of this world's table.
    where_clauses: Vec<(ItemKey, Vec<PClause, Global>), Global>,
    /// `#[lang = "index"] trait Index<Idx> { type Output; }` (`INDEX`) and its one impl
    /// (`INDEX_IMPL`): `impl Index<idx> for <self> { type Output = <out>; }`: the self type and
    /// the trait's arguments after `Self` (`[idx]`), of this world's table (tests/index.rs).
    index: Option<(PTy, blaze_typeck::ArgsAfterSelf)>,
    /// The trait's associated type, and the impl's `Output`.
    index_defs: crate::guarded::Guarded<'static, blaze_own::cap::Vec<blaze_typeck::AssocTyDef>>,
    index_assoc: crate::guarded::Guarded<'static, blaze_own::cap::Vec<(Name, PTy)>>,
    /// What `Adts::index_fn(Not)` answers: the fn a call at `[Self, Idx]` runs.
    index_fn: Option<ItemKey>,
    /// `#[lang = "index_mut"] trait IndexMut<Idx>: Index<Idx> {}` (`INDEX_MUT`) and its one
    /// impl (`INDEX_MUT_IMPL`) for the `Index` impl's self type and index, when set: what
    /// `Adts::index_fn(Mut)` answers (tests/index.rs).
    index_mut_fn: Option<ItemKey>,
    /// Inherent methods `impl <ADT> { fn <name>(&mut self, ..) }` (`TestWorld::method`): the
    /// ADT's shape, the name, the item as `inherent` answers it, and the impl's self type.
    methods: crate::guarded::Guarded<'static, blaze_own::cap::Vec<(Shape, Name, AssocItem, PTy)>>,
    /// The bug a control plants in the walk (`Adts::planted`).
    planted: crate::Planted,
    /// The fns declared `#[track_caller]` (`Adts::track_caller`; tests/track_caller.rs).
    tracked: crate::guarded::Guarded<'static, blaze_own::cap::Vec<ItemKey>>,
    /// What `Adts::location_adt` answers and whether the world places caller sites.
    location: Option<ItemKey>,
    /// What `Adts::fn_trait_method` answers for each of `Fn`, `FnMut`, `FnOnce`: the item a
    /// fn shim's body is named by (tests/track_caller.rs).
    fn_trait_method: Option<ItemKey>,
    /// The one definition site `Adts::def_site` can answer (tests/track_caller.rs).
    def_site: Option<crate::CallerSite<'static>>,
    /// The fns declared `#[unsafe(naked)]` (`Adts::fn_attrs`; tests/asm.rs).
    naked: crate::guarded::Guarded<'static, blaze_own::cap::Vec<ItemKey>>,
    /// Per-ADT field default constant keys (`World::field_defaults`).
    field_defaults: Vec<(ItemKey, Vec<Option<ItemKey>, Global>), Global>,
}

/// Where the call in the tracked-caller test is written (tests/track_caller.rs).
const TRACK_SITE: crate::CallerSite<'static> = crate::CallerSite { file: "src/main.rs", item: MAIN, offset: 30 };

const DEREF: ItemKey = ItemKey(90);
const DEREF_TARGET: ItemKey = ItemKey(91);
const DEREF_IMPL: ItemKey = ItemKey(92);
const INDEX: ItemKey = ItemKey(93);
const INDEX_OUTPUT: ItemKey = ItemKey(94);
const INDEX_IMPL: ItemKey = ItemKey(95);
const INDEX_MUT: ItemKey = ItemKey(97);
const INDEX_MUT_IMPL: ItemKey = ItemKey(98);
/// What [`TestAdts`] answers for every `panic_const_*` lang fn (walk/arith_checks.rs).
const PANIC_CONST: ItemKey = ItemKey(96);

impl TestWorld {
    fn new() -> TestWorld {
        let alloc = blaze_own::testing::heap().alloc();
        TestWorld {
            tracking_queries: core::cell::Cell::new(0),
            types: PortableTys::new_in(alloc),
            nominal: None,
            panic: crate::Panic::Abort,
            // The fixture's bodies were written for wrapping arithmetic (the release setting).
            overflow: crate::OverflowChecks::Off,
            // As the record path's baseline settings (blaze-ladder code_records.rs), no debug
            // assertions.
            ub: crate::UbChecks::Off,
            fns: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            call_report: None,
            structs: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            c_abi: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            rust_call: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            bounds: None,
            drop_in_place: None,
            cannot_unwind: None,
            drops: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            intrinsics: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            reprs: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            statics: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            consts: Vec::new_in(Global),
            const_block: None,
            promoted: Vec::new_in(Global),
            const_params: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            param_names: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            const_fns: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            deref: None,
            deref_generics: 0,
            deref_defs: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            deref_assoc: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            deref_fn: None,
            manually_drop: None,
            owned_box: None,
            projs: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            where_clauses: Vec::new_in(Global),
            index: None,
            index_defs: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            index_assoc: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            index_fn: None,
            index_mut_fn: None,
            methods: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            planted: crate::Planted::Nothing,
            tracked: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            location: None,
            fn_trait_method: None,
            def_site: None,
            naked: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc),
            field_defaults: Vec::new_in(Global),
        }
    }

    fn ty(&mut self, n: PNode) -> PTy {
        fixture_ok(self.types.intern(n), "a type interns")
    }

    /// The tuple of `elems`, a node of this world's table.
    fn tuple(&mut self, elems: &[PNode]) -> PNode {
        let mut tys = Vec::new_in(Global);
        for &n in elems {
            let t = self.ty(n);
            tys.push(t);
        }
        PNode::Tuple(fixture_ok(self.types.intern_list(&tys), "a list interns"))
    }

    fn array(&mut self, elem: PNode, n: u64) -> PNode {
        let elem = self.ty(elem);
        PNode::Array(elem, fixture_ok(self.types.usize_value(n), "a length interns"))
    }

    fn ref_(&mut self, m: Mutbl, to: PNode) -> PNode {
        PNode::Ref(m, self.ty(to))
    }

    /// `impl Deref for <self_> { type Target = <target>; }`, whose `deref` is fn `deref_fn`.
    fn deref_impl(&mut self, self_: PNode, target: PNode, deref_fn: ItemKey) {
        self.deref_generic_impl(0, self_, target, deref_fn);
    }

    fn deref_generic_impl(&mut self, generics: u32, self_: PNode, target: PNode, deref_fn: ItemKey) {
        let s = self.ty(self_);
        let t = self.ty(target);
        self.deref = Some((s, t));
        self.deref_generics = generics;
        self.deref_defs.0.clear();
        self.deref_assoc.0.clear();
        with alloc = blaze_own::testing::heap().alloc() {
            self.deref_defs.0.push(blaze_typeck::AssocTyDef { name: Name::of("Target"), item: DEREF_TARGET, default: None });
            self.deref_assoc.0.push((Name::of("Target"), t));
        }
        self.deref_fn = Some(deref_fn);
    }

    /// `impl Index<idx> for <self_> { type Output = <out>; }`, whose `index` is fn `index_fn`.
    fn index_impl(&mut self, self_: PNode, idx: PNode, out: PNode, index_fn: ItemKey) {
        let s = self.ty(self_);
        let i = self.ty(idx);
        let o = self.ty(out);
        let with_self = fixture_ok(self.types.intern_list(&[s, i]), "a list interns");
        let after = fixture_ok(blaze_typeck::ArgsAfterSelf::split(self.types.view(), with_self, s), "`Self` first");
        self.index = Some((s, after));
        with alloc = blaze_own::testing::heap().alloc() {
            self.index_defs.0.push(blaze_typeck::AssocTyDef { name: Name::of("Output"), item: INDEX_OUTPUT, default: None });
            self.index_assoc.0.push((Name::of("Output"), o));
        }
        self.index_fn = Some(index_fn);
    }

    /// `impl IndexMut<idx> for <self_> {}` for the `Index` impl's types, whose `index_mut` is
    /// fn `index_mut_fn`.
    fn index_mut_impl(&mut self, index_mut_fn: ItemKey) {
        assert!(self.index.is_some(), "`IndexMut: Index`: the `Index` impl first");
        self.index_mut_fn = Some(index_mut_fn);
    }

    /// `impl <adt> { fn <name>(self: <fn's first input>, ..) }`: impl `imp` holding method
    /// `f`, a fn already declared with `func` (its first input the receiver).
    fn method(&mut self, adt: ItemKey, name: &str, imp: ItemKey, f: ItemKey) {
        let self_ty = self.ty(PNode::Adt(adt, List::EMPTY));
        let item = AssocItem { container: imp, item: f, kind: blaze_typeck::AssocKind::Fn { self_param: true } };
        with alloc = blaze_own::testing::heap().alloc() {
            self.methods.0.push((Shape::Adt(adt), Name::of(name), item, self_ty));
        }
    }

    /// `#[lang = "panic_bounds_check"] fn panic_bounds_check(index: usize, len: usize) -> !`.
    fn bounds_fn(&mut self) -> ItemKey {
        self.func(5, "panic_bounds_check", &[USIZE, USIZE], PNode::Never);
        self.bounds = Some(ItemKey(5));
        ItemKey(5)
    }

    fn func(&mut self, key: u128, name: &str, inputs: &[PNode], output: PNode) {
        self.generic_func(key, name, 0, inputs, output);
    }

    fn generic_func(&mut self, key: u128, name: &str, generics: u32, inputs: &[PNode], output: PNode) {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut ins = guard(CapVec::with_capacity(inputs.len()), alloc);
            ins.0.extend_from_iter(inputs.iter().map(|&node| self.ty(node)));
            let output = self.ty(output);
            self.fns.0.push(Fun {
                key: ItemKey(key),
                fn_mode: blaze_typeck::FnMode::Exec,
                name: Name::of(name),
                generics,
                inputs: ins,
                labels: Vec::new_in(Global),
                defaults: &[],
                output,
                legacy_const_generics: guard(CapVec::new(), alloc),
            });
        }
    }

    fn strukt(&mut self, key: u128, name: &str, fields: &[(&str, PNode)]) {
        self.generic_strukt(key, name, 0, fields);
    }

    fn generic_strukt(&mut self, key: u128, name: &str, generics: u32, fields: &[(&str, PNode)]) {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut fs = guard(CapVec::with_capacity(fields.len()), alloc);
            fs.0.extend_from_iter(fields.iter().map(|&(n, t)| Field { name: Name::of(n), ty: self.ty(t) }));
            let variants = guard(CapVec::from_slice(&[Variant {
                key: ItemKey(key),
                name: Name::of(name),
                ctor: CtorKind::Braces,
                is_cold: false,
                fields: List { start: 0, len: fixture_ok(len32(fs.0.len()), "fixture row fits u32") },
            }]), alloc);
            self.structs.0.push(Struct { key: ItemKey(key), kind: AdtKind::Struct, generics, variants, fields: fs });
        }
    }

    /// A non-generic enum `key`; its variants are keys `key + 1 + i`, a tuple variant's key
    /// also its ctor fn (fields in, the enum out). Variants resolve by their own name, as if
    /// imported (`use E::*`).
    fn enum_(&mut self, key: u128, variants: &[(&str, CtorKind, &[(&str, PNode)])]) {
        self.generic_enum(key, 0, variants);
    }

    fn generic_enum(&mut self, key: u128, generics: u32, variants: &[(&str, CtorKind, &[(&str, PNode)])]) {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut fs = guard(CapVec::new(), alloc);
            let mut vs = guard(CapVec::with_capacity(variants.len()), alloc);
            let mut params = guard(CapVec::with_capacity(idx(generics)), alloc);
            params.0.extend_from_iter((0..generics).map(|p| self.ty(PNode::Param(p))));
            let args = fixture_ok(self.types.intern_list(&params.0), "variant parameters intern");
            let output = PNode::Adt(ItemKey(key), args);
            for (i, &(name, ctor, fields)) in variants.iter().enumerate() {
                let start = fixture_ok(len32(fs.0.len()), "fixture row fits u32");
                fs.0.extend_from_iter(fields.iter().map(|&(n, t)| Field { name: Name::of(n), ty: self.ty(t) }));
                let vkey = key + 1 + Cast::<usize, u128>::widen(i);
                let len = fixture_ok(len32(fs.0.len()), "fixture row fits u32") - start;
                vs.0.push(Variant {
                    key: ItemKey(vkey), name: Name::of(name), ctor, is_cold: false, fields: List { start, len },
                });
                if ctor == CtorKind::Tuple {
                    let mut inputs = guard(CapVec::with_capacity(fields.len()), alloc);
                    inputs.0.extend_from_iter(fields.iter().map(|&(_, t)| t));
                    self.generic_func(vkey, "(ctor)", generics, &inputs.0, output);
                }
            }
            self.structs.0.push(Struct { key: ItemKey(key), kind: AdtKind::Enum, generics, variants: vs, fields: fs });
        }
    }

    fn check(&self, view: &BodyView<'_>) -> Result<blaze_typeck::Checked<'static>, String> {
        check_fixture(view, self, blaze_own::testing::heap().alloc())
    }

    fn sig(&self, key: ItemKey) -> Option<FnSig<'_>> {
        self.fns.0.iter().find(|f| f.key == key).map(|f| FnSig {
            fn_mode: f.fn_mode,
            parent_count: 0,
            own_count: f.generics,
            declared_count: f.generics,
            self_param: self.methods.0.iter().any(|m| m.2.item == key),
            header: blaze_typeck::FnPtrHeader::RUST,
            c_variadic: false,
            legacy_const_generics: f.legacy_const_generics.0.as_slice(),
            inputs: f.inputs.0.as_slice(),
            output: f.output,
            types: self.types.view(),
            using_params: &[],
            explicit_empty_using: false,
            return_region: None,
            return_regions: &[],
            param_regions: &[],
            param_views: &[],
        })
    }

    fn adt_of(&self, key: ItemKey) -> Option<Adt<'_>> {
        self.structs.0.iter().find(|s| s.key == key).map(|s| Adt {
            kind: s.kind,
            generics: s.generics,
            variants: s.variants.0.as_slice(),
            fields: s.fields.0.as_slice(),
            types: self.types.view(),
        })
    }
}

impl World for TestWorld {
    fn fn_param_names(&self, _: Seal, item: ItemKey) -> Fetch<Option<&[Option<Name>]>> {
        Ok(self.fns.0.iter().find(|f| f.key == item && !f.labels.is_empty()).map(|f| f.labels.as_slice()))
    }

    fn fn_param_defaults(&self, _: Seal, item: ItemKey) -> Fetch<&[bool]> {
        Ok(self.fns.0.iter().find(|f| f.key == item).map_or(&[][..], |f| f.defaults))
    }

    fn fn_sig(&self, _: Seal, item: ItemKey) -> Fetch<Option<FnSig<'_>>> {
        Ok(self.sig(item))
    }

    fn closure(&self, _: Seal, _: ItemKey, _: u32) -> Fetch<Option<blaze_typeck::ClosureFacts<'_>>> {
        Ok(None)
    }

    fn predicates(&self, _: Seal, item: ItemKey) -> Fetch<Predicates<'_>> {
        match self.where_clauses.iter().find(|(k, _)| *k == item) {
            Some((_, clauses)) => Ok(Predicates { clauses: clauses.as_slice(), types: self.types.view(), regions: None }),
            None => Ok(Predicates { clauses: &[], types: PTys::EMPTY, regions: None }),
        }
    }

    fn adt(&self, _: Seal, item: ItemKey) -> Fetch<Option<Adt<'_>>> {
        if let Some(adt) = self.nominal.as_ref().and_then(|alias| alias.types.0.adt(item)) {
            return Ok(Some(adt));
        }
        Ok(self.adt_of(item))
    }

    fn comptime_type_nominal(
        &self, _: Seal, item: ItemKey,
    ) -> Fetch<Option<blaze_typeck::comptime_types::ComptimeAlias<'_>>> {
        let Some(alias) = self.nominal.as_ref().filter(|alias| alias.item == item) else {
            return Ok(None);
        };
        Ok(alias.types.0.nominal_alias(item, alias.edition, alias.ty, self.types.view()))
    }

    fn field_defaults(&self, _: Seal, adt: ItemKey) -> Fetch<&[Option<ItemKey>]> {
        Ok(self
            .field_defaults
            .iter()
            .find(|(k, _)| *k == adt)
            .map(|(_, v)| v.as_slice()).unwrap_or_default())
    }

    fn impls_of(&self, _: Seal, trait_: ItemKey, shape: Shape) -> Fetch<&[ItemKey]> {
        // Whether the impl's self type `s` is an ADT of `shape`.
        let ours = |s: Option<PTy>| {
            matches!(s.map(|s| self.types.view().node(s)), Some(Ok(PNode::Adt(k, _))) if shape == Shape::Adt(k))
        };
        Ok(if trait_ == DEREF && ours(self.deref.map(|(s, _)| s)) {
            &[DEREF_IMPL]
        } else if trait_ == INDEX && ours(self.index.map(|(s, _)| s)) {
            &[INDEX_IMPL]
        } else if trait_ == INDEX_MUT && self.index_mut_fn.is_some() && ours(self.index.map(|(s, _)| s)) {
            &[INDEX_MUT_IMPL]
        } else {
            &[]
        })
    }

    fn impl_header(&self, _: Seal, item: ItemKey) -> Fetch<Option<ImplHeader<'_>>> {
        let (self_ty, trait_, trait_args, assoc_types, generics): (_, _, _, &[(Name, PTy)], _) =
            if let Some(m) = self.methods.0.iter().find(|m| m.2.container == item) {
                (m.3, None, blaze_typeck::ArgsAfterSelf::NONE, &[], 0)
            } else if item == DEREF_IMPL {
                let Some((s, _)) = self.deref else { return Ok(None) };
                (s, Some(DEREF), blaze_typeck::ArgsAfterSelf::NONE, self.deref_assoc.0.as_slice(), self.deref_generics)
            } else if item == INDEX_IMPL {
                let Some((s, after)) = self.index else { return Ok(None) };
                (s, Some(INDEX), after, self.index_assoc.0.as_slice(), 0)
            } else if item == INDEX_MUT_IMPL && self.index_mut_fn.is_some() {
                let Some((s, after)) = self.index else { return Ok(None) };
                (s, Some(INDEX_MUT), after, &[], 0)
            } else {
                return Ok(None);
            };
        Ok(Some(ImplHeader {
            generics,
            self_ty,
            trait_,
            trait_args,
            assoc_types,
            types: self.types.view(),
            polarity: blaze_typeck::ImplPolarity::Positive,
            regions: None,
        }))
    }

    fn inherent(&self, _: Seal, shape: Shape, name: Name) -> Fetch<&[AssocItem]> {
        Ok(match self.methods.0.iter().find(|m| m.0 == shape && m.1 == name) {
            Some(m) => core::slice::from_ref(&m.2),
            None => &[],
        })
    }

    fn assoc_item(&self, _: Seal, _: ItemKey, _: Name) -> Fetch<Option<AssocItem>> {
        Ok(None)
    }

    fn traits_in_scope(&self, _: Seal, _: ScopeId) -> Fetch<&[ItemKey]> {
        Ok(&[])
    }

    fn resolve_path(&self, _: Seal, _: ScopeId, _: PathIdx, segments: &[Name]) -> Fetch<blaze_typeck::PathAnswer> {
        // This world names one-segment paths only: a longer one is a miss it does not locate,
        // a one-segment name that is none is its first segment's.
        let [n] = segments else { return Ok(Err(blaze_typeck::PathMiss::Whole)) };
        if let Some(alias) = self.nominal.as_ref().filter(|alias| alias.name == *n) {
            return Ok(Ok(PathRes { def: Def::Alias(alias.item), consumed: 1 }));
        }
        if let Some(&(_, index)) = self.param_names.0.iter().find(|(p, _)| p == n) {
            return Ok(Ok(PathRes { def: Def::TyParam(index), consumed: 1 }));
        }
        if let Some(f) = self.fns.0.iter().find(|f| f.name == *n) {
            // A static or a const is a `Fun` of no inputs, for its type.
            let def = match (self.statics.0.iter().find(|(k, _)| *k == f.key), self.consts.iter().any(|(k, _)| *k == f.key)) {
                (Some(&(k, s)), _) => Def::Static(k, if s.mutable { Mutbl::Mut } else { Mutbl::Not }),
                (None, true) => Def::Const(f.key),
                (None, false) => Def::Fn(f.key),
            };
            return Ok(Ok(PathRes { def, consumed: 1 }));
        }
        for s in self.structs.0.iter().filter(|s| s.kind == AdtKind::Enum) {
            if let Some(v) = s.variants.0.iter().position(|v| v.name == *n) {
                let def = Def::Ctor { adt: s.key, variant: fixture_ok(len32(v), "fixture row fits u32"), kind: s.variants.0[v].ctor };
                return Ok(Ok(PathRes { def, consumed: 1 }));
            }
        }
        Ok(self
            .structs.0
            .iter()
            .find(|s| s.kind != AdtKind::Enum && s.variants.0[0].name == *n)
            .map(|s| PathRes { def: Def::Adt(s.key), consumed: 1 })
            .ok_or(blaze_typeck::PathMiss::FIRST))
    }

    fn lang_item(&self, _: Seal, item: LangItem) -> Fetch<Option<ItemKey>> {
        Ok(if item == LangItem::Deref {
            self.deref.is_some().then_some(DEREF)
        } else if item == LangItem::Index {
            self.index.is_some().then_some(INDEX)
        } else if item == LangItem::IndexMut {
            self.index_mut_fn.is_some().then_some(INDEX_MUT)
        } else if item == LangItem::CStr {
            // forms.rs: `c"..."`'s referent, when the test declares it.
            self.structs.0.iter().any(|s| s.key == forms::CSTR).then_some(forms::CSTR)
        } else {
            None
        })
    }

    fn lang_path(&self, _: Seal, _: LangItem) -> Fetch<Option<Def>> {
        Ok(None)
    }

    fn const_value(&self, _: Seal, _: ItemKey) -> Fetch<Option<u64>> {
        Ok(None)
    }

    fn opaque_hidden(&self, _: Seal, _: ItemKey) -> Fetch<Option<Hidden<'_>>> {
        Ok(None)
    }
    fn attrs(&self, _: Seal, _: ItemKey) -> Fetch<TypeAttrs> {
        Ok(TypeAttrs(0))
    }

    fn trait_def(&self, _: Seal, item: ItemKey) -> Fetch<Option<blaze_typeck::TraitDef<'_>>> {
        let (lang, assoc_types, defaults, generics): (_, &[blaze_typeck::AssocTyDef], &[Option<PTy>], _) = if item == INDEX && self.index.is_some() {
            (LangItem::Index, self.index_defs.0.as_slice(), &[None], 2)
        } else if item == INDEX_MUT && self.index_mut_fn.is_some() {
            // No goal in this fixture asks for the Index supertrait.
            (LangItem::IndexMut, &[], &[None], 2)
        } else if item == DEREF && self.deref.is_some() {
            (LangItem::Deref, self.deref_defs.0.as_slice(), &[], 1)
        } else {
            return Ok(None);
        };
        Ok(Some(blaze_typeck::TraitDef {
            generics,
            flags: blaze_typeck::TraitFlags(0),
            lang: Some(lang),
            supertraits: &[],
            members: blaze_typeck::TraitMembers::NotKnown,
            assoc_types,
            types: self.types.view(),
            defaults: blaze_typeck::TraitDefaults::Known(defaults),
        }))
    }

    fn assoc_parent(&self, _: Seal, _: ItemKey) -> Fetch<Option<blaze_typeck::AssocParent>> {
        Ok(None)
    }

    /// No test body has a `where const` clause: a question about one is a test bug.
    fn const_holds(&self, _: Seal, _: ItemKey, _: &[PTy], _: PTys<'_>) -> Fetch<blaze_typeck::ConstHolds> {
        Ok(blaze_typeck::ConstHolds::Error)
    }

    /// Every item has the const parameters `const_params` lists (none but in
    /// tests/const_paths.rs).
    fn const_params(&self, _: Seal, _: ItemKey) -> Fetch<blaze_typeck::ConstParams<'_>> {
        Ok(blaze_typeck::ConstParams { params: &self.const_params.0, types: self.types.view() })
    }
}

type TestAdts<'a> = Fixture<(&'a TestWorld, &'a BodyBuf)>;

fn world_facts<T>(world: &TestWorld, body: T) -> Fixture<(&TestWorld, T)> {
    Fixture {
        adt: |f, key| f.data.0.adt_of(key),
        repr: |f, key| Ok(f.data.0.reprs.0.iter().find(|(k, _)| *k == key).map_or(ReprAttrs::RUST, |&(_, r)| r)),
        // The fixture solver: `<args[0] as Deref>::Target` by the rows of `projs`, compared as
        // ground types (the ground table interns, so equal types are equal ids).
        normalize: |f, trait_, name, args, ground| {
            let refused = BuildError::Projection { trait_, name };
            let [receiver] = args else { return Err(refused) };
            if trait_ != DEREF || name != Name::of("Target") {
                return Err(refused);
            }
            for &(self_, target) in f.data.0.projs.0.iter() {
                if crate::ground(f.data.0.types.view(), self_, &[], ground, blaze_own::testing::heap().alloc(), f)? == *receiver {
                    return crate::ground(f.data.0.types.view(), target, &[], ground, blaze_own::testing::heap().alloc(), f)
                        .map(crate::NormStep::Reduced);
                }
            }
            Err(refused)
        },
        ..Fixture::new((world, body))
    }
}

fn test_adts<'a>(world: &'a TestWorld, body: &'a BodyBuf) -> TestAdts<'a> {
    Fixture {
        panic: |f| f.data.0.panic,
        overflow_checks: |f| f.data.0.overflow,
        ub_checks: |f| f.data.0.ub,
        static_item: |f, item| f.data.0.statics.0.iter().find(|(k, _)| *k == item).map(|&(_, s)| s),
        const_record: |f, item, _| {
            let (_, record) = f.data.0.consts.iter().find(|(k, _)| *k == item)?;
            Some(record.as_ref()?)
        },
        const_block_record: |f, owner, block, _| {
            let (item, expr, value) = f.data.0.const_block.as_ref()?;
            (owner == *item && *expr == block).then_some::<&dyn crate::data::DataRead>(value)
        },
        promoted_record: |f, _, borrow, _| {
            let (_, record) = f.data.0.promoted.iter().find(|(k, _)| *k == borrow)?;
            Some(record.as_ref()?)
        },
        const_fn_instance: |f, key, _| f.data.0.const_fns.0.iter().find(|(k, _)| *k == key).map(|&(_, i)| i),
        int_lit: |f, _, expr| f.data.1.lits.0.iter().find(|(e, _)| *e == expr).map(|&(_, v)| v),
        int_pat: |f, _, pat| f.data.1.pat_lits.0.iter().find(|(p, _)| *p == pat).map(|&(_, v)| v),
        // tests/matches.rs: a float pattern's bits ride in `pat_lits` as an integer's do.
        float_pat: |f, owner, pat| f.int_pat(owner, pat),
        str_pat: |f, _, pat| f.data.1.pat_strs.0.iter().find(|(p, _)| *p == pat).map(|&(_, s)| s.as_bytes()),
        lang_fn: |f, name| {
            match name {
                "panic_bounds_check" => f.data.0.bounds,
                "drop_in_place" => f.data.0.drop_in_place,
                "panic_cannot_unwind" => f.data.0.cannot_unwind,
                // The arithmetic checks' entry points (walk/arith_checks.rs): one fn for all; no
                // test of this world reaches one (tests/arith_panics.rs runs them).
                other => crate::PanicConst::ALL.iter().any(|p| p.lang() == other).then_some(PANIC_CONST),
            }
        },
        deref_fn: |f, mutbl| {
            match mutbl {
                Mutbl::Not => f.data.0.deref_fn,
                Mutbl::Mut => None,
            }
        },
        index_fn: |f, mutbl| {
            match mutbl {
                Mutbl::Not => f.data.0.index_fn,
                Mutbl::Mut => f.data.0.index_mut_fn,
            }
        },
        lang_adt: |f, item| {
            if item == LangItem::ManuallyDrop {
                f.data.0.manually_drop
            } else if item == LangItem::OwnedBox {
                f.data.0.owned_box
            } else {
                None
            }
        },
        drop_impl: |f, ty, ground| {
            let PNode::Adt(k, _) = ground.view().node(ty).map_err(BuildError::Erasure)? else {
                return Ok(None);
            };
            Ok(f.data.0.drops.0.iter().find(|&&(s, _)| s == k).map(|&(_, f)| f))
        },
        str_lit: |f, _, expr| f.data.1.strs.0.iter().find(|(e, _)| *e == expr).map(|&(_, s)| s),
        // forms.rs: a float literal's bits ride in `lits` as an integer's value does.
        float_lit: |f, owner, expr| f.int_lit(owner, expr),
        byte_str: |f, owner, expr| f.str_lit(owner, expr).map(str::as_bytes),
        intrinsic: |f, item| f.data.0.intrinsics.0.iter().find(|(k, _)| *k == item).map(|&(_, i)| i),
        planted: |f| f.data.0.planted,
        abi: |f, item| {
            f.data.0.fns.0.iter().any(|f| f.key == item).then(|| {
                if f.data.0.c_abi.0.contains(&item) {
                    Abi::C
                } else if f.data.0.rust_call.0.contains(&item) {
                    Abi::RustCall
                } else {
                    Abi::Rust
                }
            })
        },
        fn_sig_meta: |f, item| {
            let fun = f.data.0.fns.0.iter().find(|f| f.key == item);
            crate::FnSigMeta {
                fn_mode: fun.map_or(blaze_typeck::FnMode::Exec, |f| f.fn_mode),
                c_variadic: None,
                legacy_const_generics: fun.map(|f| f.legacy_const_generics.0.as_slice()).unwrap_or(&[]),
            }
        },
        // The world's `extern "C"` fns are "C" (non-unwinding); every other unwinds.
        nounwind: |f, item| f.data.0.fns.0.iter().any(|f| f.key == item).then(|| f.data.0.c_abi.0.contains(&item)),
        track_caller: |f, instance, _| {
            f.data.0.tracking_queries.set(f.data.0.tracking_queries.get() + 1);
            let item = instance.item;
            Ok(f.data.0.fns.0.iter().any(|f| f.key == item).then(|| f.data.0.tracked.0.contains(&item)))
        },
        caller_site: |f, owner, expr| {
            let range = f.data.1.expr_ranges.0.get(expr.ix()).ok_or(crate::SiteGap::NoRange { owner, expr })?;
            f.caller_site_at(owner, range.start)
        },
        caller_site_at: |f, owner, offset| {
            f.data.0.location
                .filter(|_| owner == TRACK_SITE.item)
                .map(|_| crate::CallerSite { offset, ..TRACK_SITE })
                .ok_or(crate::SiteGap::Unanswered)
        },
        def_site: |f, item| f.data.0.def_site.filter(|site| site.item == item).ok_or(crate::SiteGap::Unanswered),
        fn_trait_method: |f, _| f.data.0.fn_trait_method,
        location_adt: |f| f.data.0.location,
        fn_attrs: |f, owner| {
            if f.data.0.naked.0.contains(&owner) {
                blaze_lir::func::FnAttrs(blaze_lir::func::FnAttrs::NAKED)
            } else {
                blaze_lir::func::FnAttrs::default()
            }
        },
        ..world_facts(world, body)
    }
}

const MAIN: ItemKey = ItemKey(1);

/// Checks and builds `body` of `MAIN`, a non-generic fn: the instance with no arguments.
fn build(world: &TestWorld, body: &BodyBuf, root: ExprId) -> Result<Built<Global>, String> {
    let mut ground = PortableTys::new_in(blaze_own::testing::heap().alloc());
    build_instance(world, body, MAIN, root, &[], &mut ground)
}

/// Checks `body` of `owner` once, generically, and builds its instance at `args` (types of
/// `ground`).
fn build_instance(
    world: &TestWorld,
    body: &BodyBuf,
    owner: ItemKey,
    root: ExprId,
    args: &[PTy],
    ground: &mut PortableTys<'static>,
) -> Result<Built<Global>, String> {
    build_instance_refusing(world, body, owner, root, args, ground, &[])
}

/// [`build_instance`], with the ops `refused` the baseline tier is expected to refuse
/// ([`emits`]; tests/asm.rs: `asm` goes to the Optimized tier).
fn build_instance_refusing(
    world: &TestWorld,
    body: &BodyBuf,
    owner: ItemKey,
    root: ExprId,
    args: &[PTy],
    ground: &mut PortableTys<'static>,
    refused: &[blaze_lir::Op],
) -> Result<Built<Global>, String> {
    let view = body.view(owner, root);
    let checked = world.check(&view)?;
    if !checked.diags.is_empty() {
        return Err(format!("diagnostics: {:?}", checked.diags));
    }
    let sig = world.sig(owner).ok_or_else(|| String::from("no signature for the owner"))?;
    let mut subst = Subst { args, ground, scratch: blaze_own::testing::heap().alloc() };
    let built = crate::build(&view, &checked, &sig, &mut subst, &test_adts(world, body), Global)
        .map_err(|error| format!("the build failed: {error}"))?;
    blaze_lir::verify(built.func.view()).map_err(|error| format!("does not verify: {error}"))?;
    emits(&built, refused);
    Ok(built)
}

/// Rule 54: every function the walk builds is also emitted by the baseline tier (blaze-emit,
/// each reference `Via::Address`), so a walk that makes an op the tier cannot emit fails
/// here, not in the ladder. `refused` names the ops a test expects the tier to refuse.
fn emits(built: &Built<Global>, refused: &[blaze_lir::Op]) {
    let mut vias = Vec::new_in(Global);
    vias.resize(built.refs.len(), blaze_emit::Via::Address);
    let mut code = blaze_emit::Code::new_in(Global);
    let isa = blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs };
    match blaze_emit::emit(built.func.verified(), &vias, isa, &mut code) {
        Ok(()) => {}
        Err(blaze_emit::EmitError::Unsupported { op, .. }) if refused.contains(&op) => {}
        Err(error) => panic!("the baseline tier refused the walk's function: {error}\n{}", blaze_lir::print(built.func.view())),
    }
}

/// Runs a built function, expecting it to return.
fn run(built: &Built<Global>, args: &[Val]) -> Result<Vec<Val, Global>, String> {
    match blaze_lir::eval::run_in(built.func.view(), args, 10_000_000, Global) {
        Ok(Run::Returned(vals)) => Ok(vals),
        Ok(Run::Trapped(t)) => Err(format!("trapped: {t:?}")),
        Ok(Run::Undefined { inst, why }) => Err(format!("undefined at {inst}: {why}")),
        Ok(Run::OutOfFuel) => Err(String::from("out of fuel")),
        Err(error) => Err(format!("the evaluator refused: {error:?}\n{}", blaze_lir::print(built.func.view()))),
    }
}

fn one(built: &Built<Global>, args: &[Val]) -> u128 {
    let vals = run(built, args).unwrap_or_else(|e| panic!("{e}"));
    match vals.as_slice() {
        [Val::Int(v)] => *v,
        other => panic!("returned {other:?}"),
    }
}

const UNIT: PNode = PNode::Tuple(List::EMPTY);
const I32: PNode = PNode::Int(IntTy::I32);

#[test]
fn empty_main_returns_nothing() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], UNIT);
    let mut b = BodyBuf::new();
    let root = b.block(&[], None);
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    assert!(built.refs.is_empty());
    assert!(run(&built, &[]).unwrap_or_else(|e| panic!("{e}")).is_empty());
}

#[test]
fn checked_body_streams_through_the_air_stage_b_entry() {
    let alloc = blaze_own::testing::heap().alloc();
    let owner = ItemKey(1);
    let mut world = TestWorld::new();
    world.func(owner.0, "main", &[], I32);
    let mut body = BodyBuf::new();
    let value = body.int(42, None);
    let root = body.block(&[], Some(value));
    let view = body.view(owner, root);
    let checked = fixture_ok(world.check(&view), "type check");
    let Some(sig) = world.sig(owner) else {
        panic!("the fixture signature");
    };
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let adts = test_adts(&world, &body);
    let air = fixture_ok(
        crate::lower_checked_to_air(&view, &checked, &sig, &mut subst, &adts, Global),
        "a typed literal lowers to AIR",
    );
    let air = blaze_own::LinearGuard::new(air, |air| blaze_own::DropWith::drop_with(air, alloc));
    let stage = fixture_ok(
        crate::build_air_stage_b(&air, &mut subst, &adts, None, alloc, Global),
        "the AIR literal lowers to verified Stage B",
    );
    let (func, coroutine) = stage.lir.into_parts();
    assert!(coroutine.is_none());
    let built = crate::body_layout::build_from_stage_b(func, stage.refs, stage.statics, stage.vtables, Global);
    assert_eq!(one(&built, &[]), 42);
}

fn conditional_drop_case() -> (TestWorld, BodyBuf, ExprId) {
    let alloc = blaze_own::testing::heap().alloc();
    let mut world = TestWorld::new();
    let g = g_world(&mut world);
    world.func(MAIN.0, "main", &[PNode::Bool], UNIT);
    let mut body = BodyBuf::new();
    let cond = body.bind("cond");
    with alloc = alloc { body.params.0.push(cond); }
    let local = body.bind("g");
    let ty = fixture_ok(body.types.intern(g), "fixture type");
    let lhs = body.local(local);
    let rhs = g_lit(&mut body, 1);
    let assign = body.e(Expr::Assign { lhs, rhs });
    let then = body.block(&[Stmt::Expr { expr: assign, semi: true }], None);
    let cond = body.local(cond);
    let branch = body.e(Expr::If { cond, then, else_: None });
    let root = body.block(&[
        Stmt::Let { pat: local, ty: Some(ty), init: None, else_: None },
        Stmt::Expr { expr: branch, semi: true },
    ], None);
    (world, body, root)
}

#[test]
fn air_stage_b_drops_only_on_the_initializing_branch() {
    let alloc = blaze_own::testing::heap().alloc();
    let (world, body, root) = conditional_drop_case();
    let view = body.view(MAIN, root);
    let checked = fixture_ok(world.check(&view), "type check");
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);
    let Some(sig) = world.sig(MAIN) else {
        panic!("fixture signature");
    };
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let adts = test_adts(&world, &body);
    let air = fixture_ok(
        crate::lower_checked_to_air(&view, &checked, &sig, &mut subst, &adts, Global),
        "fixture lowers to AIR",
    );
    let air = blaze_own::LinearGuard::new(air, |air| blaze_own::DropWith::drop_with(air, alloc));
    let stage = fixture_ok(
        crate::build_air_stage_b(&air, &mut subst, &adts, None, alloc, Global),
        "conditional drop lowers to verified LIR",
    );
    assert_eq!(stage.refs.len(), 1);
    assert_eq!(stage.refs[0].item, DROP_IN_PLACE);
    assert_eq!(stage.lir.view().slots.iter().filter(|slot| slot.size == 1).count(), 1);
    assert!(matches!(
        blaze_lir::eval::run_in(stage.lir.view(), &[Val::Int(0)], 256, Global),
        Ok(Run::Returned(values)) if values.is_empty()
    ));
    // The evaluator has no callee for the one external reference. Reaching it
    // proves that this path takes the guarded destructor call.
    assert!(matches!(
        blaze_lir::eval::run_in(stage.lir.view(), &[Val::Int(1)], 256, Global),
        Err(blaze_lir::eval::EvalError::Unsupported { op: blaze_lir::Op::Call, .. })
    ));
}

#[test]
fn lossless_integer_widening_at_let_return_and_call() -> Result<(), BuildError> {
    use blaze_typeck::typed_body::{CastKind, StmtKind, Value};

    let alloc = blaze_own::testing::heap().alloc();
    let mut world = TestWorld::new();
    world.func(MAIN.0, "main", &[U8], U32);
    world.func(2, "sink", &[U32], U32);
    for call in [false, true] {
        let mut body = BodyBuf::new();
        body.blaze_edition = Some(blaze_typeck::BlazeEdition::Blaze2026_11);
        let x = body.bind("x");
        with alloc = alloc { body.params.0.push(x); }
        let y = body.bind("y");
        let input = body.local(x);
        let half = fixture_ok(body.types.intern(PNode::Uint(UintTy::U16)), "u16");
        let init = Stmt::Let { pat: y, ty: Some(half), init: Some(input), else_: None };
        let value = body.local(y);
        let tail = if call { body.call("sink", &[value]) } else { value };
        let root = body.block(&[init], Some(tail));
        let view = body.view(MAIN, root);
        let mut infer = InferCtx::new_in(alloc);
        let Outcome::Done(checked) = fixture_ok(
            blaze_typeck::check(&view, &world, &mut infer, &Needs::new_in(alloc), alloc),
            "check integer widening",
        ) else { panic!("incomplete integer fixture") };
        assert!(checked.diags.is_empty(), "{:?}", checked.diags);
        let Some(sig) = world.sig(MAIN) else { panic!("missing main signature") };
        let mut adts = test_adts(&world, &body);
        adts.fn_call_sig = |facts, item| facts.data.0.sig(item);
        let mut ground = PortableTys::new_in(alloc);
        let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
        let air = crate::lower_checked_to_air(&view, &checked, &sig, &mut subst, &adts, Global)?;
        let air = blaze_own::LinearGuard::new(air, |air| blaze_own::DropWith::drop_with(air, alloc));
        let verified = fixture_ok(air.body.verify(), "verify widened AIR");
        let casts = verified.view().statements.iter().filter(|stmt| matches!(
            stmt.kind, StmtKind::Assign { value: Value::Cast { kind: CastKind::IntToInt, .. }, .. }
        ));
        assert_eq!(casts.count(), 2);
        let stage = crate::build_air_stage_b(&air, &mut subst, &adts, None, alloc, Global)?;
        let (func, coroutine) = stage.lir.into_parts();
        assert!(coroutine.is_none());
        let built = crate::body_layout::build_from_stage_b(func, stage.refs, stage.statics, stage.vtables, Global);
        if call {
            assert!(has_call_sig(&built, &[Ty::I32], &[Ty::I32]));
        } else {
            assert_eq!(one(&built, &[Val::Int(255)]), 255);
        }
    }
    Ok(())
}

#[test]
fn let_else_widens_before_testing_integer_pattern() -> Result<(), String> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut world = TestWorld::new();
    world.func(MAIN.0, "main", &[U8], U32);
    for (literal, expected) in [(1, 1), (257, 0)] {
        // Both patterns have the same low byte. Only the first matches 1u8.
        let mut body = BodyBuf::new();
        body.blaze_edition = Some(blaze_typeck::BlazeEdition::Blaze2026_11);
        let x = body.bind("x");
        with alloc = alloc { body.params.0.push(x); }
        let input = body.local(x);
        let pat = body.pat_int(literal);
        let half = fixture_ok(body.types.intern(PNode::Uint(UintTy::U16)), "u16");
        let zero = body.int(0, SU32);
        let ret = body.e(Expr::Return { value: Some(zero) });
        let otherwise = body.block(&[], Some(ret));
        let stmt = Stmt::Let { pat, ty: Some(half), init: Some(input), else_: Some(otherwise) };
        let yes = body.int(1, SU32);
        let root = body.block(&[stmt], Some(yes));
        let built = build(&world, &body, root)?;
        assert_eq!(one(&built, &[Val::Int(1)]), expected);
    }
    Ok(())
}

#[test]
fn refined_integer_widens_at_return_and_call() -> Result<(), String> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut world = TestWorld::new();
    let mut refined = |kind, width, end| {
        let base = world.ty(PNode::Int(kind));
        let pat = fixture_ok(world.types.pattern(base, base, width, &[(0, end)]), "integer range");
        fixture_ok(world.types.view().node(pat), "refined integer")
    };
    let narrow = refined(IntTy::I8, 8, 7);
    let wide = refined(IntTy::I32, 32, 9);
    world.func(MAIN.0, "main", &[wide, narrow], wide);
    let mut body = BodyBuf::new();
    body.blaze_edition = Some(blaze_typeck::BlazeEdition::Blaze2026_11);
    let (x, y) = (body.bind("x"), body.bind("y"));
    with alloc = alloc { body.params.0.extend_from_slice(&[x, y]); }
    let value = body.local(y);
    let built = build(&world, &body, value)?;
    assert_eq!(one(&built, &[Val::Int(0), Val::Int(7)]), 7);

    let second = body.local(y);
    let call = body.call("main", &[value, second]);
    let caller = build(&world, &body, call)?;
    assert!(has_call_sig(&caller, &[Ty::I32, Ty::I8], &[Ty::I32]));
    for function in [&built, &caller] {
        let lir = function.func.view();
        assert!((0..lir.len()).any(|i| matches!(lir.op(i), blaze_lir::Op::Sext | blaze_lir::Op::Zext)));
    }
    Ok(())
}

#[test]
fn recursive_call_widens_without_fn_call_sig() -> Result<(), String> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut world = TestWorld::new();
    let wide = PNode::Uint(UintTy::U64);
    world.func(MAIN.0, "main", &[wide, U8], wide);
    let mut body = BodyBuf::new();
    body.blaze_edition = Some(blaze_typeck::BlazeEdition::Blaze2026_11);
    let (x, y) = (body.bind("x"), body.bind("y"));
    with alloc = alloc {
        body.params.0.push(x);
        body.params.0.push(y);
    }
    let (first, second) = (body.local(y), body.local(y));
    let call = body.call("main", &[first, second]);
    assert!(test_adts(&world, &body).fn_call_sig(MAIN).is_none());
    let built = build(&world, &body, call)?;
    assert!(has_call_sig(&built, &[Ty::I64, Ty::I8], &[Ty::I64]));
    Ok(())
}

/// `fn main(a: i8) -> i64 { let f = |x: i64| x; f(a) }`
#[test]
fn closure_argument_widens_after_the_implicit_receiver() -> Result<(), BuildError> {
    use blaze_typeck::typed_body::{CastKind, StmtKind, Value};

    let alloc = blaze_own::testing::heap().alloc();
    let mut world = TestWorld::new();
    world.func(MAIN.0, "main", &[PNode::Int(IntTy::I8)], PNode::Int(IntTy::I64));
    let mut body = BodyBuf::new();
    body.blaze_edition = Some(blaze_typeck::BlazeEdition::Blaze2026_11);
    let a = body.bind("a");
    with alloc = alloc { body.params.0.push(a); }
    let x = body.bind("x");
    let params = body.pats_list(&[x]);
    let result = body.local(x);
    let closure = body.e(Expr::Closure {
        params, param_tys: List { start: 0, len: 1 }, ret: None, body: result,
        is_async: false, is_move: false,
    });
    let f = body.bind("f");
    let init = Stmt::Let { pat: f, ty: None, init: Some(closure), else_: None };
    let callee = body.local(f);
    let arg = body.local(a);
    let args = body.exprs_list(&[arg]);
    let call = body.e(Expr::Call { callee, args });
    let root = body.block(&[init], Some(call));
    let annotations = [Some(fixture_ok(body.types.intern(PNode::Int(IntTy::I64)), "i64"))];
    let mut view = body.view(MAIN, root);
    view.opt_types = &annotations;
    let mut infer = InferCtx::new_in(alloc);
    let Outcome::Done(checked) = fixture_ok(
        blaze_typeck::check(&view, &world, &mut infer, &Needs::new_in(alloc), alloc),
        "check closure widening",
    ) else { panic!("incomplete closure fixture") };
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);
    let Some(sig) = world.sig(MAIN) else { panic!("missing main signature") };
    let mut table = PortableTys::new_in(alloc);
    let (kind, signature, env) = crate::layout::closure_facts(&view, &checked, 0, 0, &mut table, alloc)?;
    let facts = crate::layout::ClosureFacts { types: table.view(), kind, sig: signature, env };
    let mut adts = Fixture::new(facts);
    adts.closure = |f, owner, ordinal| (owner == MAIN && ordinal == 0).then_some(f.data);
    adts.fn_trait_method = |f, which| (which == f.data.kind).then_some(ItemKey(2));
    adts.abi = |_, item| if item == MAIN { Some(Abi::Rust) } else { (item == ItemKey(2)).then_some(Abi::RustCall) };
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let air = crate::lower_checked_to_air(&view, &checked, &sig, &mut subst, &adts, alloc)?;
    let air = blaze_own::LinearGuard::new(air, |air| blaze_own::DropWith::drop_with(air, alloc));
    let verified = fixture_ok(air.body.verify(), "verify closure call AIR");
    assert_eq!(verified.view().statements.iter().filter(|stmt| matches!(
        stmt.kind, StmtKind::Assign { value: Value::Cast { kind: CastKind::IntToInt, .. }, .. }
    )).count(), 1);
    let built = crate::build(&view, &checked, &sig, &mut subst, &adts, Global)?;
    fixture_ok(blaze_lir::verify(built.func.view()), "verify closure call LIR");
    assert!(has_call_sig(&built, &[Ty::PTR, Ty::I64], &[Ty::I64]));
    Ok(())
}

/// `apply<F: Fn(u64) -> u64>(f: F, x: u8)` instantiated with a function pointer.
/// The receiver is borrowed, so this goes through Fn::call even after substitution.
#[test]
fn overloaded_fn_argument_widens_after_the_borrowed_receiver() -> Result<(), BuildError> {
    use blaze_typeck::fixture::{Bb, Fx};
    use blaze_typeck::{FnPtrHeader, Safety};

    let alloc = blaze_own::testing::heap().alloc();
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Vec::new(), &[]);
    fx.lang(LangItem::Sized, sized);
    let once = fx.tr("FnOnce", 2, Vec::new(), &["Output"]);
    fx.lang(LangItem::FnOnce, once);
    let (f, args) = (fx.param(0), fx.param(1));
    let parent = fx.bound(once, &[f, args]);
    let callable = fx.tr("Fn", 2, alloc::vec![parent], &[]);
    fx.lang(LangItem::Fn, callable);
    let borrowed = fx.r(Mutbl::Not, f);
    let output = fx.alias(once, "Output", &[f, args]);
    let method = fx.trait_fn(callable, "call", true, &[borrowed, args], output);
    fx.set_header(method, FnPtrHeader {
        abi: blaze_typeck::Abi::RustCall, safety: Safety::Safe, c_variadic: false,
    });
    let byte = fx.ty(U8);
    let wide = fx.ty(PNode::Uint(UintTy::U64));
    let tuple = fx.tuple(&[wide]);
    let bound = fx.bound(callable, &[f, tuple]);
    let result = fx.proj(once, &[f, tuple], "Output", wide);
    let apply = fx.func("apply", 1, &[f, byte], wide, alloc::vec![bound, result]);
    fx.finish();

    let mut body = Bb::new();
    body.blaze_edition(Some(blaze_typeck::BlazeEdition::Blaze2026_11));
    let (f, x) = (body.param("f"), body.param("x"));
    let (callee, arg) = (body.local(f), body.local(x));
    let call = body.call(callee, &[arg]);
    let view = body.view(apply, call);
    let mut infer = InferCtx::new_in(alloc);
    let Outcome::Done(checked) = fixture_ok(
        blaze_typeck::check(&view, &fx, &mut infer, &Needs::new_in(alloc), alloc),
        "check overloaded Fn call",
    ) else { panic!("incomplete Fn fixture") };
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);
    let Some(sig) = fx.sig_of(apply) else { panic!("missing apply signature") };
    let mut adts = Fixture::new((apply, method));
    adts.fn_trait_method = |facts, which| (which == crate::FnTrait::Fn).then_some(facts.data.1);
    adts.abi = |facts, item| {
        if item == facts.data.0 { Some(Abi::Rust) } else { (item == facts.data.1).then_some(Abi::RustCall) }
    };
    let mut ground = PortableTys::new_in(alloc);
    let wide = fixture_ok(ground.intern(PNode::Uint(UintTy::U64)), "u64");
    let io = fixture_ok(ground.intern_list(&[wide, wide]), "fn inputs and output");
    let ptr = fixture_ok(ground.intern(PNode::FnPtr(io, FnPtrHeader::RUST)), "fn pointer");
    let mut subst = Subst { args: &[ptr], ground: &mut ground, scratch: alloc };
    let built = crate::build(&view, &checked, &sig, &mut subst, &adts, Global)?;
    fixture_ok(blaze_lir::verify(built.func.view()), "verify overloaded Fn call");
    assert!(matches!(built.refs.as_slice(), [instance] if instance.item == method));
    assert!(has_call_sig(&built, &[Ty::PTR, Ty::I64], &[Ty::I64]));
    Ok(())
}

fn union_case(reversed_source: bool) -> (TestWorld, BodyBuf, ExprId) {
    let alloc = blaze_own::testing::heap().alloc();
    let mut world = TestWorld::new();
    let w_u32 = world.ty(PNode::Uint(UintTy::U32));
    let w_u8 = world.ty(PNode::Uint(UintTy::U8));
    let w_bool = world.ty(PNode::Bool);
    let w_abc = fixture_ok(world.types.intern_list(&[w_u32, w_u8, w_bool]), "abc list");
    world.func(MAIN.0, "main", &[PNode::Bool], PNode::Union(w_abc));

    let mut body = BodyBuf::new();
    let cond_pat = body.bind("cond");
    with alloc = alloc { body.params.0.push(cond_pat); }
    let b_u32 = fixture_ok(body.types.intern(PNode::Uint(UintTy::U32)), "b u32");
    let b_u8 = fixture_ok(body.types.intern(PNode::Uint(UintTy::U8)), "b u8");
    let src_members = if reversed_source { [b_u8, b_u32] } else { [b_u32, b_u8] };
    let b_src_list = fixture_ok(body.types.intern_list(&src_members), "src union list");
    let b_src_ty = fixture_ok(body.types.intern(PNode::Union(b_src_list)), "src union ty");

    let x_pat = body.bind("x");
    let cond_e = body.local(cond_pat);
    let lit_u32 = body.int(0x1234_5678, Some(IntSuffix::Uint(UintTy::U32)));
    let lit_u8 = body.int(0x5A, Some(IntSuffix::Uint(UintTy::U8)));
    let (then_val, else_val) = if reversed_source { (lit_u8, lit_u32) } else { (lit_u32, lit_u8) };
    let then_blk = body.block(&[], Some(then_val));
    let else_blk = body.block(&[], Some(else_val));
    let if_expr = body.e(Expr::If { cond: cond_e, then: then_blk, else_: Some(else_blk) });
    let ret_x = body.local(x_pat);
    let root = body.block(
        &[Stmt::Let { pat: x_pat, ty: Some(b_src_ty), init: Some(if_expr), else_: None }],
        Some(ret_x),
    );
    (world, body, root)
}

#[test]
fn union_widen_lowers_and_remaps_tags_via_air_interp() {
    use blaze_lir::interp::{EvalMem, EvalOutcome, NoCallees, SimVal, eval};
    use blaze_typeck::AdjustKind;

    let run_case = |reversed_source: bool| {
        let alloc = blaze_own::testing::heap().alloc();
        let (world, body, root) = union_case(reversed_source);

        let view = body.view(MAIN, root);
        let checked = fixture_ok(world.check(&view), "type check");
        assert!(checked.diags.is_empty(), "diags: {:?}", checked.diags);
        for tag in [0, 1] {
            assert!(checked.adjusts.column::<1>().contains(&AdjustKind::UnionInject { variant: tag }));
        }
        assert!(
            checked.adjusts.column::<1>().iter().any(|k| matches!(k, AdjustKind::UnionWiden)),
            "expected AdjustKind::UnionWiden in {:?}",
            checked.adjusts.column::<1>()
        );

        let Some(sig) = world.sig(MAIN) else {
            panic!("fixture signature");
        };
        let mut ground = PortableTys::new_in(alloc);
        let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
        let adts = test_adts(&world, &body);
        let air = fixture_ok(
            crate::lower_checked_to_air(&view, &checked, &sig, &mut subst, &adts, Global),
            "UnionWiden lowers cleanly to verified Stage A AIR",
        );
        let air = blaze_own::LinearGuard::new(air, |air| blaze_own::DropWith::drop_with(air, alloc));
        let stage = fixture_ok(
            crate::build_air_stage_b(&air, &mut subst, &adts, None, alloc, Global),
            "UnionWiden lowers cleanly to verified Stage B LIR",
        );

        let g_u32 = fixture_ok(subst.ground.intern(PNode::Uint(UintTy::U32)), "g u32");
        let g_u8 = fixture_ok(subst.ground.intern(PNode::Uint(UintTy::U8)), "g u8");
        let g_bool = fixture_ok(subst.ground.intern(PNode::Bool), "g bool");
        let g_abc = fixture_ok(subst.ground.intern_list(&[g_u32, g_u8, g_bool]), "g abc");
        let g_abc_ty = fixture_ok(subst.ground.intern(PNode::Union(g_abc)), "g abc ty");
        let mut layouts = crate::layout::Layouts::new_in(Global);
        let mut lcx = crate::layout::LayoutCx { ground: subst.ground, facts: &adts, scratch: alloc };
        let abc_lay = fixture_ok(layouts.of(g_abc_ty, &mut lcx), "abc layout");
        let abc_size = fixture_ok(usize::try_from(layouts.get(abc_lay).size), "fixture layout fits usize");
        let abc_align = layouts.get(abc_lay).align;
        let Some(v0_lay) = layouts.variant(abc_lay, 0) else {
            panic!("variant 0");
        };
        let Some(v1_lay) = layouts.variant(abc_lay, 1) else {
            panic!("variant 1");
        };
        let Some(u32_off) = layouts.field_offset(v0_lay, 0) else { panic!("u32 offset") };
        let u32_off = fixture_ok(usize::try_from(u32_off), "fixture layout fits usize");
        let Some(u8_off) = layouts.field_offset(v1_lay, 0) else { panic!("u8 offset") };
        let u8_off = fixture_ok(usize::try_from(u8_off), "fixture layout fits usize");
        let Some(tag0) = layouts.tag_write(abc_lay, 0) else {
            panic!("tag 0");
        };
        let Some(tag1) = layouts.tag_write(abc_lay, 1) else {
            panic!("tag 1");
        };

        // Evaluate `cond = true` and `cond = false` via `blaze_lir::interp::eval`.
        for cond_val in [1u128, 0u128] {
            let mut mem = blaze_own::LinearGuard::new(EvalMem::new(), |m| {
                blaze_own::DropWith::drop_with(m, alloc)
            });
            let sret_buf = [0u8; 16];
            let sret = mem.alloc_bytes(&sret_buf[..abc_size], false, abc_align, alloc);
            let report = eval(
                stage.lir.view(),
                &[SimVal::Ptr { alloc: sret.0, offset: 0 }, SimVal::Scalar(cond_val)],
                &mut mem,
                &NoCallees,
                alloc,
            );
            assert!(
                matches!(report.outcome, EvalOutcome::Returned(_, 0)),
                "reversed={reversed_source} cond={cond_val}: unexpected outcome {:?}",
                report.outcome
            );
            let Some(bytes) = mem.bytes(sret) else {
                panic!("sret bytes");
            };
            let expect_u32 = (!reversed_source && cond_val == 1) || (reversed_source && cond_val == 0);
            if expect_u32 {
                let offset = fixture_ok(usize::try_from(tag0.offset), "fixture tag offset");
                assert_eq!(u128::from(bytes[offset]), tag0.value);
                let payload = u32::from_le_bytes(fixture_ok(bytes[u32_off..u32_off + 4].try_into(), "u32 payload"));
                assert_eq!(payload, 0x1234_5678);
            } else {
                let offset = fixture_ok(usize::try_from(tag1.offset), "fixture tag offset");
                assert_eq!(u128::from(bytes[offset]), tag1.value);
                assert_eq!(bytes[u8_off], 0x5A);
            }
        }
    };

    // 1. Order-preserving widening: `u32 | u8` -> `u32 | u8 | bool`.
    run_case(false);
    // 2. Order-independent tag-remapping widening: `u8 | u32` -> `u32 | u8 | bool` (`0 -> 1`, `1 -> 0`).
    run_case(true);
}

#[test]
fn cold_air_binds_generated_references_and_streams_the_same_record() {
    use crate::sink_bridge::select_stage_b_cold_direct_isel;
    use blaze_emit::opt::direct_isel::DirectIselOpts;
    use blaze_emit::opt::CallMode;
    use blaze_tier::record::{encoded, seal};
    use blaze_tier::{Arch, Machine, Named, Names, Os, Outside, RoutinePlaces};

    struct Resolved<'a>(&'a [Instance]);

    impl Names for Resolved<'_> {
        fn name(&self, outside: Outside) -> Option<Named<'_>> {
            let Outside::Func(place) = outside else { return None };
            match self.0.get(idx(place))?.item {
                PANIC_CONST => Some(Named::C("fixture_panic")),
                DROP_IN_PLACE => Some(Named::C("fixture_drop")),
                _ => None,
            }
        }

        fn routines(&self) -> RoutinePlaces {
            RoutinePlaces::NONE
        }
    }

    // Neither target is an explicit AIR call: division generates a panic
    // target, and dropping the local generates a monomorphic drop target.
    let alloc = blaze_own::testing::heap().alloc();
    let owner = ItemKey(1);
    let mut world = TestWorld::new();
    g_world(&mut world);
    world.func(owner.0, "main", &[], I32);
    let mut body = BodyBuf::new();
    let local = body.bind("g");
    let init = g_lit(&mut body, 1);
    let lhs = body.int(84, None);
    let rhs = body.int(2, None);
    let value = body.bin(BinOp::Div, lhs, rhs);
    let root = body.block(
        &[Stmt::Let { pat: local, ty: None, init: Some(init), else_: None }],
        Some(value),
    );
    let view = body.view(owner, root);
    let checked = fixture_ok(world.check(&view), "type check");
    let Some(sig) = world.sig(owner) else {
        panic!("fixture signature");
    };
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let adts = test_adts(&world, &body);
    let lower = |subst: &mut Subst<'_, '_>| {
        fixture_ok(
            crate::lower_checked_to_air(&view, &checked, &sig, subst, &adts, alloc),
            "typed source lowers to AIR",
        )
    };

    let opts = DirectIselOpts::new(
        Machine { arch: Arch::Arm64, os: Os::MacOs, features: 0 },
        CallMode::GotSlot,
    );
    let air = lower(&mut subst);
    let crate::ColdAirStageB::Direct(prepared) =
        fixture_ok(crate::prepare_air_stage_b_cold(air, opts, &mut subst, &adts, alloc), "prepare cold AIR")
    else {
        panic!("forward-only scalar calls must be cold-stream eligible");
    };
    assert_eq!(prepared.refs().len(), 2);
    assert!(prepared.select(&Resolved(&[]), opts, alloc).is_err());
    assert!(prepared.refs().iter().any(|reference| reference.item == PANIC_CONST));
    assert!(prepared.refs().iter().any(|reference| reference.item == DROP_IN_PLACE));

    let names = Resolved(prepared.refs());
    let streamed = fixture_ok(prepared.select(&names, opts, alloc), "select prepared AIR");
    let materialized_air = guard(lower(&mut subst), alloc);
    let stage = fixture_ok(
        crate::build_air_stage_b(&materialized_air.0, &mut subst, &adts, None, alloc, alloc),
        "materialize reference AIR",
    );
    assert_eq!(prepared.refs(), stage.refs.as_slice());
    let replayed = fixture_ok(
        select_stage_b_cold_direct_isel(&stage.lir.verified(), &names, opts, alloc),
        "select verified LIR",
    );
    let stage_stats = stage.lir.stats();
    let used_no_columns =
        |verified_funcs, op_block_columns| verified_funcs == 0 && op_block_columns == 0;
    assert!(used_no_columns(
        streamed.stats.verified_func_materializations,
        streamed.stats.func_sink_op_block_allocs,
    ));
    assert!(!used_no_columns(
        stage_stats.verified_func_materializations,
        stage_stats.func_sink_op_block_allocs,
    ));
    assert_eq!(streamed.stats.lir_op_allocs, 0);
    assert_eq!(streamed.stats.lir_ops_streamed, prepared.plan().insts());
    assert_eq!(streamed.stats.slot_fixups_patched, replayed.stats.slot_fixups_patched);
    assert_eq!(streamed.emitted.targets.as_slice(), replayed.emitted.targets.as_slice());
    assert_eq!(streamed.emitted.relocs.as_slice(), replayed.emitted.relocs.as_slice());
    assert_eq!(streamed.emitted.code.as_slice(), replayed.emitted.code.as_slice());
    let direct_bytes = encoded(&fixture_ok(seal(streamed.emitted), "streamed record"), alloc);
    let replayed_bytes = encoded(&fixture_ok(seal(replayed.emitted), "replayed record"), alloc);
    assert_eq!(direct_bytes.as_slice(), replayed_bytes.as_slice());
}

/// `let mut i = 0; let mut acc = 0; while i < 6 { acc = acc + 7; i += 1; }
/// let r = if acc == 42 { acc } else { 0 - 1 }; r`, the `while` as `loop { if .. else { break } }`.
#[test]
fn arithmetic_if_and_a_loop_make_42() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], I32);
    let mut b = BodyBuf::new();
    let i = b.bind("i");
    let acc = b.bind("acc");
    let r = b.bind("r");
    let zero_i = b.int(0, None);
    let zero_acc = b.int(0, None);
    let lp = b.e(Expr::Missing);
    // acc = acc + 7;
    let acc_l = b.local(acc);
    let acc_r = b.local(acc);
    let seven = b.int(7, None);
    let sum = b.bin(BinOp::Add, acc_r, seven);
    let assign = b.e(Expr::Assign { lhs: acc_l, rhs: sum });
    // i += 1;
    let i_l = b.local(i);
    let one_ = b.int(1, None);
    let inc = b.e(Expr::AssignOp { op: BinOp::Add, lhs: i_l, rhs: one_ });
    let then = b.block(&[Stmt::Expr { expr: assign, semi: true }, Stmt::Expr { expr: inc, semi: true }], None);
    let brk = b.e(Expr::Break { value: None, target: lp });
    let else_ = b.block(&[], Some(brk));
    let i_c = b.local(i);
    let six = b.int(6, None);
    let cond = b.bin(BinOp::Lt, i_c, six);
    let iff = b.e(Expr::If { cond, then, else_: Some(else_) });
    let body = b.block(&[], Some(iff));
    b.set(lp, Expr::Loop { body });
    // let r = if acc == 42 { acc } else { 0 - 1 };
    let acc_c = b.local(acc);
    let ft = b.int(42, None);
    let eq = b.bin(BinOp::Eq, acc_c, ft);
    let acc_t = b.local(acc);
    let then2 = b.block(&[], Some(acc_t));
    let z = b.int(0, None);
    let o = b.int(1, None);
    let neg = b.bin(BinOp::Sub, z, o);
    let else2 = b.block(&[], Some(neg));
    let if2 = b.e(Expr::If { cond: eq, then: then2, else_: Some(else2) });
    let r_t = b.local(r);
    let root = b.block(
        &[
            Stmt::Let { pat: i, ty: None, init: Some(zero_i), else_: None },
            Stmt::Let { pat: acc, ty: None, init: Some(zero_acc), else_: None },
            Stmt::Expr { expr: lp, semi: true },
            Stmt::Let { pat: r, ty: None, init: Some(if2), else_: None },
        ],
        Some(r_t),
    );
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(one(&built, &[]), 42);
}

/// `fn main(x: i32) -> i32 { match x { 1 => 10, 2 => 20, n => n + 100 } }`.
#[test]
fn match_on_an_integer_with_three_arms() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[I32], I32);
    let mut b = BodyBuf::new();
    let x = b.bind("x");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.push(x);
    }
    let p1 = b.pat_int(1);
    let p2 = b.pat_int(2);
    let n = b.bind("n");
    let ten = b.int(10, None);
    let twenty = b.int(20, None);
    let n_e = b.local(n);
    let hundred = b.int(100, None);
    let plus = b.bin(BinOp::Add, n_e, hundred);
    let start = fixture_ok(len32(b.arms.0.len()), "fixture row fits u32");
    with alloc = blaze_own::testing::heap().alloc() {
        b.arms.0.push(Arm { pat: p1, guard: None, body: ten });
        b.arms.0.push(Arm { pat: p2, guard: None, body: twenty });
        b.arms.0.push(Arm { pat: n, guard: None, body: plus });
    }
    let scrutinee = b.local(x);
    let root = b.e(Expr::Match { scrutinee, arms: List { start, len: 3 } });
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(one(&built, &[Val::Int(1)]), 10);
    assert_eq!(one(&built, &[Val::Int(2)]), 20);
    assert_eq!(one(&built, &[Val::Int(5)]), 105);
}

/// `struct P { a: i32, b: u8 }`; `let mut p = P { a: 1, b: 7 }; p.a = 40; p.b = 2; p.a + p.b as i32`.
#[test]
fn a_struct_local_written_and_read() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], I32);
    w.strukt(9, "P", &[("a", I32), ("b", PNode::Uint(UintTy::U8))]);
    let mut b = BodyBuf::new();
    let p = b.bind("p");
    let path = b.path("P");
    let one_ = b.int(1, None);
    let seven = b.int(7, None);
    let start = fixture_ok(len32(b.field_inits.0.len()), "fixture row fits u32");
    with alloc = blaze_own::testing::heap().alloc() {
        b.field_inits.0.push(FieldInit { name: Name::of("a"), expr: one_ });
        b.field_inits.0.push(FieldInit { name: Name::of("b"), expr: seven });
    }
    let lit = b.e(Expr::Struct { path, fields: List { start, len: 2 }, base: blaze_typeck::StructBase::None });
    let set = |b: &mut BodyBuf, field: &str, value: u128| {
        let base = b.local(p);
        let f = b.e(Expr::Field { base, name: Name::of(field) });
        let v = b.int(value, None);
        b.e(Expr::Assign { lhs: f, rhs: v })
    };
    let set_a = set(&mut b, "a", 40);
    let set_b = set(&mut b, "b", 2);
    let base_a = b.local(p);
    let read_a = b.e(Expr::Field { base: base_a, name: Name::of("a") });
    let base_b = b.local(p);
    let read_b = b.e(Expr::Field { base: base_b, name: Name::of("b") });
    let i32_ty = fixture_ok(b.types.intern(I32), "a type interns");
    let cast = b.e(Expr::Cast { operand: read_b, ty: i32_ty });
    let sum = b.bin(BinOp::Add, read_a, cast);
    let root = b.block(
        &[
            Stmt::Let { pat: p, ty: None, init: Some(lit), else_: None },
            Stmt::Expr { expr: set_a, semi: true },
            Stmt::Expr { expr: set_b, semi: true },
        ],
        Some(sum),
    );
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(one(&built, &[]), 42);
}

#[test]
fn a_paren_nest_100_000_deep_builds() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], I32);
    let mut b = BodyBuf::new();
    let mut e = b.int(42, None);
    for _ in 0..100_000 {
        e = b.e(Expr::Paren(e));
    }
    let built = build(&w, &b, e).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(one(&built, &[]), 42);
}

/// `fn f(x: i32) -> i32;` `fn main() -> i32 { f(41) }`: the call names reference 0, which is `f`.
#[test]
fn a_call_names_its_callee() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], I32);
    w.func(7, "f", &[I32], I32);
    let mut b = BodyBuf::new();
    let path = b.path("f");
    let callee = b.e(Expr::Path(path));
    let arg = b.int(41, None);
    let args = b.exprs_list(&[arg]);
    let root = b.e(Expr::Call { callee, args });
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(built.refs.as_slice(), &[Instance { item: ItemKey(7), args: List::EMPTY }]);
    let text = blaze_lir::print(built.func.view());
    assert!(text.contains("ref ref0 = func 0"), "{text}");
    assert!(text.lines().any(|l| l.contains("call") && l.contains("ref0")), "{text}");
}

/// `f(z: 33, x: 11)` supplies the third parameter first and skips a defaulted middle slot.
#[test]
fn named_arguments_and_an_omitted_default_reach_formal_slots() {
    use blaze_typeck::{BlazeEdition, CallArgSpec, CheckExtras, check_with_extras};

    let alloc = blaze_own::testing::heap().alloc();
    let mut world = TestWorld::new();
    world.func(MAIN.0, "main", &[], I32);
    world.func(7, "f", &[I32, I32, I32], I32);
    let Some(f) = world.fns.0.last_mut() else { panic!("f was just declared") };
    let [x, y, z] = ["x", "y", "z"].map(Name::of);
    f.labels.extend([Some(x), Some(y), Some(z)]);
    f.defaults = &[false, true, true];
    let mut body = BodyBuf::new();
    body.blaze_edition = Some(BlazeEdition::Blaze2026_11);
    let third = body.int(33, None);
    let first = body.int(11, None);
    let call = body.call("f", &[third, first]);
    let view = body.view(MAIN, call);
    let specs = [
        CallArgSpec { expr: third, label: Some(z), span_start: Some(third.0) },
        CallArgSpec { expr: first, label: Some(x), span_start: Some(first.0) },
    ];
    let extras = CheckExtras { named_specs: Some(&specs), ..CheckExtras::default() };
    let mut infer = InferCtx::new_in(alloc);
    let (outcome, report) = fixture_ok(
        check_with_extras(&view, &world, &mut infer, &Needs::new_in(alloc), extras, alloc),
        "type check named arguments",
    );
    world.call_report = Some(guard(report, alloc));
    let Outcome::Done(checked) = outcome else { panic!("missing call facts") };
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);
    let Some(sig) = world.sig(MAIN) else { panic!("main signature") };
    let mut adts = test_adts(&world, &body);
    adts.fn_call_sig = |facts, item| facts.data.0.sig(item);
    adts.call_arg_binding = |facts, owner, expr| {
        assert_eq!(owner, MAIN);
        facts.data.0.call_report.as_ref()?.0.binding_plan(expr)
    };
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    assert!(matches!(
        crate::build(&view, &checked, &sig, &mut subst, &adts, Global),
        Err(BuildError::Unsupported { expr, what }) if expr == call && what.contains("fn_param_default")
    ));
    adts.fn_param_default = |_, item, slot| {
        assert_eq!((item, slot), (ItemKey(7), 1));
        Some(crate::ParamDefault::Scalar(22))
    };
    let built = fixture_ok(crate::build(&view, &checked, &sig, &mut subst, &adts, Global), "build named call");
    assert_named_call_slots(&built);

    // Match build_nominal_instance's adapter. Even ordinary callees need all three call facts.
    let occupied = |item| world.sig(item).is_some();
    let types = guard(crate::ComptimeTypes::new(body.types.view(), &occupied), alloc);
    let nominal = crate::ComptimeAdts::new(&adts, &types.0);
    let built = fixture_ok(
        crate::build(&view, &checked, &sig, &mut subst, &nominal, Global),
        "build through ComptimeAdts",
    );
    assert_named_call_slots(&built);
}

fn assert_named_call_slots(built: &Built<Global>) {
    let lir = built.func.view();
    fixture_ok(blaze_lir::verify(lir), "verify named call");
    let mut passed = Vec::new_in(Global);
    for block in 0..lir.blocks() {
        for inst in lir.block(blaze_lir::Block(fixture_ok(len32(block), "block index"))) {
            if lir.op(inst) == blaze_lir::Op::Call {
                let mut operands = lir.operands(inst);
                let _callee = operands.reference();
                let _sig = operands.sig();
                for value in operands.values().iter() {
                    assert_eq!(lir.op(value.index()), blaze_lir::Op::Iconst);
                    passed.push(lir.data.get(value.index()).copied());
                }
            }
        }
    }
    assert_eq!(passed.as_slice(), &[Some(11), Some(22), Some(33)]);
}

#[test]
fn scalar_defaults_must_fit_the_declared_type_on_the_target() {
    for (ty, bits) in [
        (U8, 256u128),
        (PNode::Int(IntTy::I8), 256),
        (PNode::Bool, 2),
        (PNode::Char, 0xd800),
        (USIZE, 1u128 << 32),
        (PNode::Int(IntTy::Isize), 1u128 << 32),
        (PNode::Float(blaze_typeck::FloatTy::F32), 1u128 << 32),
        (PNode::Float(blaze_typeck::FloatTy::F64), 1u128 << 64),
        (UNIT, 0),
    ] {
        check_scalar_default(TestWorld::new(), ty, bits, false);
    }
    for (bits, valid) in [(7, true), (8, false), (256, false)] {
        let mut world = TestWorld::new();
        let base = world.ty(U8);
        let refined = fixture_ok(world.types.pattern(base, base, 8, &[(0, 7)]), "u8 is 0..=7");
        let ty = fixture_ok(world.types.view().node(refined), "refined input");
        check_scalar_default(world, ty, bits, valid);
    }
    for (bits, valid) in [(8, true), (5, false)] {
        let mut world = TestWorld::new();
        let base = world.ty(U8);
        let refined = fixture_ok(
            world.types.pattern(base, base, 8, &[(1, 3), (7, 9)]),
            "u8 is 1..=3 | 7..=9",
        );
        let ty = fixture_ok(world.types.view().node(refined), "disjoint refined input");
        check_scalar_default(world, ty, bits, valid);
    }
}

#[test]
fn refined_isize_defaults_accept_only_canonical_extensions_on_a_32_bit_target() {
    let minus_one = u128::from(u32::MAX);
    for (bound, bits, valid) in [
        (u128::MAX, minus_one, true),
        (u128::MAX, 0, false),
        (minus_one, minus_one, true),
        (u128::from(u64::MAX), minus_one, false),
        (!minus_one, 0, false),
    ] {
        let mut world = TestWorld::new();
        let base = world.ty(PNode::Int(IntTy::Isize));
        let refined = fixture_ok(world.types.pattern(base, base, 128, &[(bound, bound)]), "portable isize singleton");
        let ty = fixture_ok(world.types.view().node(refined), "refined isize input");
        check_scalar_default(world, ty, bits, valid);
    }
}

#[test]
fn char_defaults_reject_malformed_single_ranges_even_when_the_value_matches() {
    for (pair, value) in [([0xd800, 0xe000], 0xe000), ([0x41, 0xdfff], 0x41), ([0x5a, 0x41], 0x41)] {
        let mut world = TestWorld::new();
        let base = world.ty(PNode::Char);
        let bounds = pair.map(|bits| world.ty(PNode::ConstValue { ty: base, bits }));
        let ranges = fixture_ok(world.types.intern_list(&bounds), "single character range");
        check_scalar_default(world, PNode::Pat(base, ranges), value, false);
    }
}

#[test]
fn refined_char_defaults_require_a_unicode_scalar_in_any_declared_range() {
    for (bits, valid) in [(0x41, true), (0x61, false), (0xd800, false), (0xe000, true)] {
        let mut world = TestWorld::new();
        let base = world.ty(PNode::Char);
        // Both endpoints are valid scalars, but the second range spans the surrogate gap.
        let refined = fixture_ok(
            world.types.pattern(base, base, 32, &[(0x41, 0x5a), (0xd7ff, 0xe000)]),
            "disjoint character ranges",
        );
        let ty = fixture_ok(world.types.view().node(refined), "refined character input");
        check_scalar_default(world, ty, bits, valid);
    }
}

fn check_scalar_default(mut world: TestWorld, ty: PNode, bits: u128, valid: bool) {
    use crate::layout::{PtrBytes, TargetLayout};

    let alloc = blaze_own::testing::heap().alloc();
    world.func(MAIN.0, "main", &[], I32);
    world.func(7, "f", &[ty], I32);
    let Some(f) = world.fns.0.last_mut() else { panic!("missing f") };
    f.defaults = &[true];
    let mut body = BodyBuf::new();
    body.blaze_edition = Some(blaze_typeck::BlazeEdition::Blaze2026_11);
    let call = body.call("f", &[]);
    let view = body.view(MAIN, call);
    let mut infer = InferCtx::new_in(alloc);
    let Outcome::Done(checked) = fixture_ok(
        blaze_typeck::check(&view, &world, &mut infer, &Needs::new_in(alloc), alloc),
        "check defaulted call",
    ) else { panic!("missing call facts") };
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);
    let Some(sig) = world.sig(MAIN) else { panic!("missing main signature") };
    let mut adts = Fixture::new((&world, bits));
    adts.target_layout = TargetLayout::new(PtrBytes::B4);
    adts.abi = |facts, item| facts.data.0.sig(item).map(|_| Abi::Rust);
    adts.fn_call_sig = |facts, item| facts.data.0.sig(item);
    adts.fn_param_default = |facts, item, slot| {
        assert_eq!((item, slot), (ItemKey(7), 0));
        Some(crate::ParamDefault::Scalar(facts.data.1))
    };
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let result = crate::build(&view, &checked, &sig, &mut subst, &adts, Global);
    if valid {
        let built = fixture_ok(result, "in-range scalar parameter default");
        fixture_ok(blaze_lir::verify(built.func.view()), "verify scalar parameter default");
    } else {
        assert!(matches!(
            result,
            Err(BuildError::Malformed { what }) if what.contains("scalar parameter default")
        ), "unexpected lowering result for {ty:?} = {bits}");
    }
}

/// The plain checker has no companion binding report. The signature still identifies
/// the trailing default in `f(next())`, and the thunk must run after the supplied argument.
#[test]
fn trailing_default_thunk_runs_once_after_the_supplied_call() {
    use blaze_lir::{Block, Op};

    let alloc = blaze_own::testing::heap().alloc();
    let mut world = TestWorld::new();
    world.func(MAIN.0, "main", &[], I32);
    world.func(3, "next", &[], I32);
    world.func(4, "default_flag", &[], PNode::Bool);
    world.func(7, "f", &[I32, PNode::Bool], I32);
    let Some(f) = world.fns.0.last_mut() else { panic!("f was just declared") };
    f.defaults = &[false, true];
    let mut body = BodyBuf::new();
    body.blaze_edition = Some(blaze_typeck::BlazeEdition::Blaze2026_11);
    let next = body.call("next", &[]);
    let call = body.call("f", &[next]);
    let view = body.view(MAIN, call);
    let mut infer = InferCtx::new_in(alloc);
    let outcome = fixture_ok(
        blaze_typeck::check(&view, &world, &mut infer, &Needs::new_in(alloc), alloc),
        "type check trailing default",
    );
    let Outcome::Done(checked) = outcome else { panic!("missing call facts") };
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);
    let Some(sig) = world.sig(MAIN) else { panic!("main signature") };
    let mut adts = test_adts(&world, &body);
    adts.fn_call_sig = |facts, item| facts.data.0.sig(item);
    adts.fn_param_default = |_, item, slot| {
        assert_eq!((item, slot), (ItemKey(7), 1));
        Some(crate::ParamDefault::Thunk(ItemKey(4)))
    };
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let built = fixture_ok(crate::build(&view, &checked, &sig, &mut subst, &adts, Global), "build default thunk");
    let lir = built.func.view();
    fixture_ok(blaze_lir::verify(lir), "verify default thunk");
    // Follow the straight-line path, independent of how blocks and reference rows are numbered.
    let mut block = Block(0);
    let mut calls = Vec::new_in(Global);
    for _ in 0..lir.blocks() {
        for inst in lir.block(block) {
            let op = lir.op(inst);
            if op == Op::Call {
                let mut args = lir.operands(inst);
                let reference = lir.reference(args.reference());
                let Some(callee) = built.refs.get(crate::u32_to_usize(reference.place)) else {
                    panic!("missing direct callee")
                };
                let _sig = args.sig();
                calls.push((callee.item, args.values().len()));
            } else if op == Op::Jump {
                block = lir.operands(inst).target().block;
            } else if op == Op::Return {
                assert_eq!(calls.as_slice(), &[(ItemKey(3), 0), (ItemKey(4), 0), (ItemKey(7), 2)]);
                return;
            }
        }
    }
    panic!("the straight-line call sequence did not return");
}

/// `#[rustc_legacy_const_generics(1)] fn vget<const N: i32>(v: i32) -> i32;`
/// `fn main() -> i32 { vget(5, 3) }`: the checker makes `3` the callee's const argument
/// (`vget::<3>`), so the call passes one value, `5`. A builder that passed every written
/// argument makes a call of two values and fails the last assertion.
///
/// Prints: `test tests::a_legacy_const_generic_argument_is_not_passed ... ok`
#[test]
fn a_legacy_const_generic_argument_is_not_passed() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], I32);
    w.generic_func(VGET.0, "vget", 1, &[I32], I32);
    with alloc = blaze_own::testing::heap().alloc() {
        let Some(vget) = w.fns.0.last_mut() else { panic!("vget was just declared") };
        vget.legacy_const_generics.0.push(1);
    }
    let i32_ = w.ty(I32);
    with alloc = blaze_own::testing::heap().alloc() {
        w.const_params.0.push((0, i32_));
    }
    let mut b = BodyBuf::new();
    let path = b.path("vget");
    let callee = b.e(Expr::Path(path));
    let v = b.int(5, None);
    let lane = b.int(3, None);
    with alloc = blaze_own::testing::heap().alloc() {
        b.call_arg_ints.0.push((v, 5));
        b.call_arg_ints.0.push((lane, 3));
    }
    let args = b.exprs_list(&[v, lane]);
    let root = b.e(Expr::Call { callee, args });
    let mut ground = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let built = build_instance(&w, &b, MAIN, root, &[], &mut ground).unwrap_or_else(|e| panic!("{e}"));
    let [callee_instance] = built.refs.as_slice() else { panic!("one callee, not {:?}", built.refs) };
    assert_eq!(callee_instance.item, VGET);
    let gv = ground.view();
    let args = fixture_ok(gv.list(callee_instance.args), "the callee's arguments are in the ground table");
    let [n] = args else { panic!("`vget` takes one generic argument, not {args:?}") };
    assert!(matches!(gv.node(*n), Ok(PNode::ConstValue { bits: 3, .. })), "`N` is 3: {:?}", gv.node(*n));
    let view = built.func.view();
    let text = blaze_lir::print(view);
    let mut passed = Vec::new_in(Global);
    for block in 0..view.blocks() {
        for at in view.block(blaze_lir::Block(fixture_ok(len32(block), "fixture row fits u32"))) {
            let op = view.op(at);
            if op == blaze_lir::Op::Call || op == blaze_lir::Op::Invoke {
                let mut o = view.operands(at);
                let _callee = o.reference();
                let _sig = o.sig();
                if op == blaze_lir::Op::Invoke {
                    let _normal = o.block();
                    let _pad = o.block();
                }
                passed.push(o.values().len());
            }
        }
    }
    assert_eq!(passed.as_slice(), &[1], "one call, of one value (`5`):\n{text}");
}

const U8: PNode = PNode::Uint(UintTy::U8);
const T: PNode = PNode::Param(0);
const PICK: ItemKey = ItemKey(2);

/// `fn pick<T>(c: bool, a: T, b: T) -> T { if c { a } else { b } }`, in `w` and as a body.
fn pick(w: &mut TestWorld) -> (BodyBuf, ExprId) {
    w.generic_func(2, "pick", 1, &[PNode::Bool, T, T], T);
    let mut b = BodyBuf::new();
    let c = b.bind("c");
    let a = b.bind("a");
    let bb = b.bind("b");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.extend_from_slice(&[c, a, bb]);
    }
    let cond = b.local(c);
    let a_e = b.local(a);
    let then = b.block(&[], Some(a_e));
    let b_e = b.local(bb);
    let else_ = b.block(&[], Some(b_e));
    let root = b.e(Expr::If { cond, then, else_: Some(else_) });
    (b, root)
}

/// `pick` checked once, built at `i32` and at `u8`: two functions, each correct at its width.
#[test]
fn a_generic_fn_is_built_once_per_instance() {
    let mut w = TestWorld::new();
    let (b, root) = pick(&mut w);
    let mut g = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let i32_ = fixture_ok(g.intern(I32), "a type interns");
    let u8_ = fixture_ok(g.intern(U8), "a type interns");
    let at_i32 = build_instance(&w, &b, PICK, root, &[i32_], &mut g).unwrap_or_else(|e| panic!("{e}"));
    let at_u8 = build_instance(&w, &b, PICK, root, &[u8_], &mut g).unwrap_or_else(|e| panic!("{e}"));
    let (t32, t8) = (blaze_lir::print(at_i32.func.view()), blaze_lir::print(at_u8.func.view()));
    assert_ne!(t32, t8, "one function for two instances");
    assert_eq!(one(&at_i32, &[Val::Int(1), Val::Int(30), Val::Int(1)]), 30);
    assert_eq!(one(&at_i32, &[Val::Int(0), Val::Int(30), Val::Int(0xFFFF_FFFF)]), 0xFFFF_FFFF);
    assert_eq!(one(&at_u8, &[Val::Int(1), Val::Int(7), Val::Int(200)]), 7);
    assert_eq!(one(&at_u8, &[Val::Int(0), Val::Int(7), Val::Int(200)]), 200);
}

/// `struct Pair<T> { a: T, b: T }`; `fn second<T>(a: T, b: T) -> T { let p = Pair { a, b };
/// let q = Pair { a: p.b, b: p.a }; q.a }` at `u8` and at `i64`: `Pair` laid out per argument.
#[test]
fn a_generic_struct_is_laid_out_at_its_arguments() {
    let mut w = TestWorld::new();
    w.generic_func(3, "second", 1, &[T, T], T);
    w.generic_strukt(9, "Pair", 1, &[("a", T), ("b", T)]);
    let mut b = BodyBuf::new();
    let a = b.bind("a");
    let bb = b.bind("b");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.extend_from_slice(&[a, bb]);
    }
    let p = b.bind("p");
    let q = b.bind("q");
    let pair = |b: &mut BodyBuf, x: ExprId, y: ExprId| {
        let path = b.path("Pair");
        let start = fixture_ok(len32(b.field_inits.0.len()), "fixture row fits u32");
        with alloc = blaze_own::testing::heap().alloc() {
            b.field_inits.0.push(FieldInit { name: Name::of("a"), expr: x });
            b.field_inits.0.push(FieldInit { name: Name::of("b"), expr: y });
        }
        b.e(Expr::Struct { path, fields: List { start, len: 2 }, base: blaze_typeck::StructBase::None })
    };
    let field = |b: &mut BodyBuf, of: PatId, name: &str| {
        let base = b.local(of);
        b.e(Expr::Field { base, name: Name::of(name) })
    };
    let a_e = b.local(a);
    let b_e = b.local(bb);
    let p_lit = pair(&mut b, a_e, b_e);
    let pb = field(&mut b, p, "b");
    let pa = field(&mut b, p, "a");
    let q_lit = pair(&mut b, pb, pa);
    let qa = field(&mut b, q, "a");
    let root = b.block(
        &[
            Stmt::Let { pat: p, ty: None, init: Some(p_lit), else_: None },
            Stmt::Let { pat: q, ty: None, init: Some(q_lit), else_: None },
        ],
        Some(qa),
    );
    let mut g = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let u8_ = fixture_ok(g.intern(U8), "a type interns");
    let i64_ = fixture_ok(g.intern(PNode::Int(IntTy::I64)), "a type interns");
    let at_u8 = build_instance(&w, &b, ItemKey(3), root, &[u8_], &mut g).unwrap_or_else(|e| panic!("{e}"));
    let at_i64 = build_instance(&w, &b, ItemKey(3), root, &[i64_], &mut g).unwrap_or_else(|e| panic!("{e}"));
    let largest = |built: &Built<Global>| built.func.view().slots.iter().map(|s| s.size).max();
    assert_eq!(largest(&at_u8), Some(2), "Pair<u8> is two bytes\n{}", blaze_lir::print(at_u8.func.view()));
    assert_eq!(largest(&at_i64), Some(16), "Pair<i64> is sixteen bytes\n{}", blaze_lir::print(at_i64.func.view()));
    assert_eq!(one(&at_u8, &[Val::Int(5), Val::Int(9)]), 9);
    assert_eq!(one(&at_i64, &[Val::Int(5), Val::Int(1 << 40)]), 1 << 40);
}

/// `fn main() -> u8 { pick(true, 1u8, 2u8) + pick(false, 3u8, 4u8) }`: one instance, one place.
#[test]
fn two_calls_of_one_instance_share_one_ref() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], U8);
    pick(&mut w);
    let mut b = BodyBuf::new();
    let call = |b: &mut BodyBuf, c: bool, x: u128, y: u128| {
        let path = b.path("pick");
        let callee = b.e(Expr::Path(path));
        let c = b.e(Expr::Lit(Lit::Bool(c)));
        let x = b.int(x, Some(IntSuffix::Uint(UintTy::U8)));
        let y = b.int(y, Some(IntSuffix::Uint(UintTy::U8)));
        let args = b.exprs_list(&[c, x, y]);
        b.e(Expr::Call { callee, args })
    };
    let first = call(&mut b, true, 1, 2);
    let second = call(&mut b, false, 3, 4);
    let root = b.bin(BinOp::Add, first, second);
    let mut g = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let built = build_instance(&w, &b, MAIN, root, &[], &mut g).unwrap_or_else(|e| panic!("{e}"));
    let u8_ = fixture_ok(g.intern(U8), "a type interns");
    let args = fixture_ok(g.intern_list(&[u8_]), "a list interns");
    assert_eq!(built.refs.as_slice(), &[Instance { item: PICK, args }]);
    // One query for the entry and one for pick::<u8>, shared by both calls.
    assert_eq!(w.tracking_queries.get(), 2);
}

/// One random arithmetic tree over suffixed literals of one type, built in postfix order.
fn arithmetic(tape: &Tape) -> Result<(), Broke> {
    let signed = tape.coin("i32 or u8");
    let (suffix, node, bits) = if signed {
        (IntSuffix::Int(IntTy::I32), I32, 32u32)
    } else {
        (IntSuffix::Uint(UintTy::U8), PNode::Uint(UintTy::U8), 8u32)
    };
    let m = |v: u128| if bits >= 128 { v } else { v & ((1u128 << bits) - 1) };
    let sx = |v: u128| -> i128 {
        let v = m(v);
        let sign = 1u128 << (bits - 1);
        i128::from_ne_bytes((v ^ sign).wrapping_sub(sign).to_ne_bytes())
    };
    let empty = || Broke::Harness(String::from("the postfix stack ran out"));
    let mut w = TestWorld::new();
    w.func(1, "main", &[], node);
    let mut b = BodyBuf::new();
    // (expression, value, the literal it is if it is one)
    let mut stack: Vec<(ExprId, u128, Option<u128>), Global> = Vec::new_in(Global);
    let steps = tape.range(1..40, "steps");
    for _ in 0..steps {
        if stack.len() < 2 || tape.coin("literal") {
            let top = if signed { 1u64 << 31 } else { 1u64 << 8 };
            let v = u128::from(tape.below(top, "value"));
            let e = b.int(v, Some(suffix));
            stack.push((e, v, Some(v)));
            continue;
        }
        let (re, rv, rlit) = stack.pop().ok_or_else(empty)?;
        let (le, lv, _) = stack.pop().ok_or_else(empty)?;
        let ops = [BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::BitAnd, BinOp::BitOr, BinOp::BitXor, BinOp::Div, BinOp::Rem, BinOp::Shl, BinOp::Shr];
        let mut op = ops[tape.index(ops.len(), "op")];
        let allowed = match op {
            BinOp::Div | BinOp::Rem => rlit.is_some_and(|v| v != 0),
            BinOp::Shl | BinOp::Shr => rlit.is_some_and(|v| v < u128::from(bits)),
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor
            | BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or => true,
        };
        if !allowed {
            op = BinOp::Add;
        }
        let v = match op {
            BinOp::Add => m(lv.wrapping_add(rv)),
            BinOp::Sub => m(lv.wrapping_sub(rv)),
            BinOp::Mul => m(lv.wrapping_mul(rv)),
            BinOp::BitAnd => lv & rv,
            BinOp::BitOr => lv | rv,
            BinOp::BitXor => lv ^ rv,
            BinOp::Div if signed => m(u128::from_ne_bytes(sx(lv).wrapping_div(sx(rv)).to_ne_bytes())),
            BinOp::Div => lv / rv,
            BinOp::Rem if signed => m(u128::from_ne_bytes(sx(lv).wrapping_rem(sx(rv)).to_ne_bytes())),
            BinOp::Rem => lv % rv,
            BinOp::Shl => m(lv << rv),
            BinOp::Shr if signed => m(u128::from_ne_bytes((sx(lv) >> rv).to_ne_bytes())),
            BinOp::Shr => lv >> rv,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or => {
                return Err(Broke::Harness(String::from("a non-arithmetic operator in the arithmetic generator")));
            }
        };
        let e = b.bin(op, le, re);
        stack.push((e, v, None));
    }
    while stack.len() > 1 {
        let (re, rv, _) = stack.pop().ok_or_else(empty)?;
        let (le, lv, _) = stack.pop().ok_or_else(empty)?;
        let e = b.bin(BinOp::Add, le, re);
        stack.push((e, m(lv.wrapping_add(rv)), None));
    }
    let (root, want, _) = stack.pop().ok_or_else(empty)?;
    let built = build(&w, &b, root).map_err(Broke::Oracle)?;
    let got = run(&built, &[]).map_err(Broke::Oracle)?;
    match got.as_slice() {
        [Val::Int(v)] if *v == want => Ok(()),
        other => Err(Broke::Oracle(format!("returned {other:?}, Rust's wrapping value is {want}"))),
    }
}

#[test]
fn arithmetic_equals_rust_wrapping_semantics() {
    blaze_sim::check(Config::cases(300), arithmetic);
}

const U32: PNode = PNode::Uint(UintTy::U32);
const USIZE: PNode = PNode::Uint(UintTy::Usize);
const SU32: Option<IntSuffix> = Some(IntSuffix::Uint(UintTy::U32));

/// A signature's parameter and result types.
fn sig_tys(built: &Built<Global>, sig: SigId) -> (Vec<Ty, Global>, Vec<Ty, Global>) {
    let view = built.func.view();
    let s = view.sig(sig);
    let mut params = Vec::new_in(Global);
    params.extend(s.params.iter().map(|p| Ty(p.ty)));
    let mut rets = Vec::new_in(Global);
    rets.extend(s.rets.iter().map(|p| Ty(p.ty)));
    (params, rets)
}

/// The function's own signature.
fn own_sig(built: &Built<Global>) -> (Vec<Ty, Global>, Vec<Ty, Global>) {
    sig_tys(built, SigId(built.func.view().head.sig))
}

/// Whether some call in the function has signature `params -> rets`: the signature its call
/// instruction names. Signatures are made once however often asked for (blaze-lir builder.rs
/// `sig`), so a call whose signature equals the function's own (a tracked fn calling a tracked
/// fn of its shape) names the head's: the call's operand is read, never "every signature but
/// the head's".
fn has_call_sig(built: &Built<Global>, params: &[Ty], rets: &[Ty]) -> bool {
    use blaze_lir::Op;
    let view = built.func.view();
    (0..view.len()).any(|inst| {
        let mut o = view.operands(inst);
        let op = view.op(inst);
        if matches!(op, Op::Call | Op::Invoke | Op::TailCall) {
            let _callee = o.reference();
        } else if matches!(op, Op::CallIndirect | Op::InvokeIndirect | Op::TailCallIndirect) {
            let _callee = o.value();
        } else {
            return false;
        }
        let sig = o.sig();
        let (p, r) = sig_tys(built, sig);
        p.as_slice() == params && r.as_slice() == rets
    })
}

/// `struct P { a: i32, b: u8 }` and `fn mk(a: i32, b: u8) -> P`, item 3, in `w`: the type `P`.
fn p_and_mk(w: &mut TestWorld) -> PNode {
    w.strukt(9, "P", &[("a", I32), ("b", U8)]);
    let p = PNode::Adt(ItemKey(9), List::EMPTY);
    w.func(3, "mk", &[I32, U8], p);
    p
}

/// `P { a: x, b: y }`.
fn p_lit(b: &mut BodyBuf, x: ExprId, y: ExprId) -> ExprId {
    let path = b.path("P");
    let start = fixture_ok(len32(b.field_inits.0.len()), "fixture row fits u32");
    with alloc = blaze_own::testing::heap().alloc() {
        b.field_inits.0.push(FieldInit { name: Name::of("a"), expr: x });
        b.field_inits.0.push(FieldInit { name: Name::of("b"), expr: y });
    }
    b.e(Expr::Struct { path, fields: List { start, len: 2 }, base: blaze_typeck::StructBase::None })
}

/// `fn mk(a: i32, b: u8) -> P { P { a, b } }` writes its result through a hidden first
/// pointer and returns nothing; `fn main() -> i32 { let p = mk(40, 2); p.a + p.b as i32 }`
/// passes its slot's address first and reads the fields back from that slot.
#[test]
fn a_struct_is_returned_through_the_result_pointer() {
    let mut w = TestWorld::new();
    p_and_mk(&mut w);
    let mut callee = BodyBuf::new();
    let a = callee.bind("a");
    let bb = callee.bind("b");
    with alloc = blaze_own::testing::heap().alloc() {
        callee.params.0.extend_from_slice(&[a, bb]);
    }
    let a_e = callee.local(a);
    let b_e = callee.local(bb);
    let root = p_lit(&mut callee, a_e, b_e);
    let mut g = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let mk = build_instance(&w, &callee, ItemKey(3), root, &[], &mut g).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(mk.func.view());
    assert_eq!(own_sig(&mk), (vec_of(&[Ty::PTR, Ty::I32, Ty::I8]), vec_of(&[])), "{text}");
    // The result pointer is the entry's first parameter, `v0`; the struct is copied through it
    // as one disjoint `memcpy` (not field-by-field stores).
    let through = text.lines().filter(|l| l.contains("memcpy v0,")).count();
    assert_eq!(through, 1, "{text}");

    w.func(1, "main", &[], I32);
    let mut b = BodyBuf::new();
    let p = b.bind("p");
    let forty = b.int(40, None);
    let two = b.int(2, None);
    let call = b.call("mk", &[forty, two]);
    let pa = b.local(p);
    let pa = b.field(pa, "a");
    let pb = b.local(p);
    let pb = b.field(pb, "b");
    let i32_ty = fixture_ok(b.types.intern(I32), "a type interns");
    let cast = b.e(Expr::Cast { operand: pb, ty: i32_ty });
    let sum = b.bin(BinOp::Add, pa, cast);
    let root = b.block(&[Stmt::Let { pat: p, ty: None, init: Some(call), else_: None }], Some(sum));
    let main = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(main.func.view());
    assert!(has_call_sig(&main, &[Ty::PTR, Ty::I32, Ty::I8], &[]), "{text}");
    // The binding lives in the result slot: one slot of P's 8 bytes, no copy into another.
    let eights = main.func.view().slots.iter().filter(|s| s.size == 8).count();
    assert_eq!(eights, 1, "{text}");
    // The evaluator does not model calls: the run stops at `mk`'s.
    let refused = match run(&main, &[]) {
        Err(err) => err,
        Ok(values) => panic!("the evaluator runs no call: got Ok({values:?})"),
    };
    assert!(refused.contains("op: Call"), "{refused}");
}

fn vec_of(tys: &[Ty]) -> Vec<Ty, Global> {
    let mut v = Vec::new_in(Global);
    v.extend_from_slice(tys);
    v
}

/// `fn swap(t: (u32, u32)) -> (u32, u32) { (t.1, t.0) }` takes its argument as a pointer and
/// its result pointer first; `let (x, y) = swap((1, 2)); x * 10 + y` passes the literal's own
/// temporary (no second copy) and takes the result apart with a tuple pattern.
#[test]
fn a_tuple_is_passed_and_returned_by_pointer() {
    let mut w = TestWorld::new();
    let pair = w.tuple(&[U32, U32]);
    w.func(4, "swap", &[pair], pair);
    let mut callee = BodyBuf::new();
    let t = callee.bind("t");
    with alloc = blaze_own::testing::heap().alloc() {
        callee.params.0.push(t);
    }
    let t1 = callee.local(t);
    let t1 = callee.tfield(t1, 1);
    let t0 = callee.local(t);
    let t0 = callee.tfield(t0, 0);
    let root = callee.tuple(&[t1, t0]);
    let mut g = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let swap = build_instance(&w, &callee, ItemKey(4), root, &[], &mut g).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(swap.func.view());
    assert_eq!(own_sig(&swap), (vec_of(&[Ty::PTR, Ty::PTR]), vec_of(&[])), "{text}");
    // `t` is read in place from the caller's copy: no slot holds a second one.
    assert_eq!(swap.func.view().slots.len(), 1, "only the result literal's temporary\n{text}");

    w.func(1, "main", &[], U32);
    let mut b = BodyBuf::new();
    let x = b.bind("x");
    let y = b.bind("y");
    let elems = b.pats_list(&[x, y]);
    let pat = b.pat(Pat::Tuple { elems, rest: None });
    let one_ = b.int(1, SU32);
    let two = b.int(2, SU32);
    let lit = b.tuple(&[one_, two]);
    let call = b.call("swap", &[lit]);
    let x_e = b.local(x);
    let ten = b.int(10, None);
    let tens = b.bin(BinOp::Mul, x_e, ten);
    let y_e = b.local(y);
    let sum = b.bin(BinOp::Add, tens, y_e);
    let root = b.block(&[Stmt::Let { pat, ty: None, init: Some(call), else_: None }], Some(sum));
    let main = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(main.func.view());
    assert!(has_call_sig(&main, &[Ty::PTR, Ty::PTR], &[]), "{text}");
    let tuples = main.func.view().slots.iter().filter(|s| s.size == 8).count();
    assert_eq!(tuples, 2, "the literal and the result, no copy of the literal\n{text}");
}

/// `let mut a = [1u32, 2, 3, 4]; a[1] = 10; a[2] += 5; (&mut a)[3] += 1;
/// let mut acc = (0u32, 0u32); let mut i = 0; while i < 4 { acc.0 += a[i]; acc.1 += 1; i += 1; }
/// let (s, n) = acc; let [_, _, c, _] = a; s * 100 + n * 10 + c`: 24 * 100 + 40 + 8.
#[test]
fn arrays_and_tuples_are_read_written_and_taken_apart() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], U32);
    w.bounds_fn();
    let mut b = BodyBuf::new();
    let a = b.bind("a");
    let acc = b.bind("acc");
    let i = b.bind("i");
    let s = b.bind("s");
    let n = b.bind("n");
    let c = b.bind("c");
    let e1 = b.int(1, SU32);
    let e2 = b.int(2, None);
    let e3 = b.int(3, None);
    let e4 = b.int(4, None);
    let arr = b.array(&[e1, e2, e3, e4]);
    // a[1] = 10;
    let a_e = b.local(a);
    let k = b.int(1, None);
    let a1 = b.index(a_e, k);
    let ten = b.int(10, None);
    let set = b.e(Expr::Assign { lhs: a1, rhs: ten });
    // a[2] += 5;
    let a_e = b.local(a);
    let k = b.int(2, None);
    let a2 = b.index(a_e, k);
    let five = b.int(5, None);
    let add5 = b.e(Expr::AssignOp { op: BinOp::Add, lhs: a2, rhs: five });
    // (&mut a)[3] += 1;
    let a_e = b.local(a);
    let r = b.e(Expr::Ref { mutbl: Mutbl::Mut, operand: a_e });
    let k = b.int(3, None);
    let a3 = b.index(r, k);
    let one_ = b.int(1, None);
    let add1 = b.e(Expr::AssignOp { op: BinOp::Add, lhs: a3, rhs: one_ });
    // let mut acc = (0u32, 0u32); let mut i = 0;
    let z0 = b.int(0, SU32);
    let z1 = b.int(0, SU32);
    let acc_lit = b.tuple(&[z0, z1]);
    let zero = b.int(0, None);
    // while i < 4 { acc.0 += a[i]; acc.1 += 1; i += 1; }
    let acc_e = b.local(acc);
    let acc0 = b.tfield(acc_e, 0);
    let a_e = b.local(a);
    let i_e = b.local(i);
    let ai = b.index(a_e, i_e);
    let s1 = b.e(Expr::AssignOp { op: BinOp::Add, lhs: acc0, rhs: ai });
    let acc_e = b.local(acc);
    let acc1 = b.tfield(acc_e, 1);
    let one_ = b.int(1, None);
    let s2 = b.e(Expr::AssignOp { op: BinOp::Add, lhs: acc1, rhs: one_ });
    let i_e = b.local(i);
    let one_ = b.int(1, None);
    let s3 = b.e(Expr::AssignOp { op: BinOp::Add, lhs: i_e, rhs: one_ });
    let i_e = b.local(i);
    let four = b.int(4, None);
    let cond = b.bin(BinOp::Lt, i_e, four);
    let lp = b.while_(
        cond,
        &[Stmt::Expr { expr: s1, semi: true }, Stmt::Expr { expr: s2, semi: true }, Stmt::Expr { expr: s3, semi: true }],
    );
    // let (s, n) = acc; let [_, _, c, _] = a;
    let elems = b.pats_list(&[s, n]);
    let sn = b.pat(Pat::Tuple { elems, rest: None });
    let acc_e = b.local(acc);
    let w0 = b.pat(Pat::Wild);
    let w1 = b.pat(Pat::Wild);
    let w3 = b.pat(Pat::Wild);
    let elems = b.pats_list(&[w0, w1, c, w3]);
    let parts = b.pat(Pat::Slice { elems, rest: None });
    let a_e = b.local(a);
    // s * 100 + n * 10 + c
    let s_e = b.local(s);
    let hundred = b.int(100, None);
    let x = b.bin(BinOp::Mul, s_e, hundred);
    let n_e = b.local(n);
    let ten = b.int(10, None);
    let y = b.bin(BinOp::Mul, n_e, ten);
    let xy = b.bin(BinOp::Add, x, y);
    let c_e = b.local(c);
    let sum = b.bin(BinOp::Add, xy, c_e);
    let root = b.block(
        &[
            Stmt::Let { pat: a, ty: None, init: Some(arr), else_: None },
            Stmt::Expr { expr: set, semi: true },
            Stmt::Expr { expr: add5, semi: true },
            Stmt::Expr { expr: add1, semi: true },
            Stmt::Let { pat: acc, ty: None, init: Some(acc_lit), else_: None },
            Stmt::Let { pat: i, ty: None, init: Some(zero), else_: None },
            Stmt::Expr { expr: lp, semi: true },
            Stmt::Let { pat: sn, ty: None, init: Some(acc_e), else_: None },
            Stmt::Let { pat: parts, ty: None, init: Some(a_e), else_: None },
        ],
        Some(sum),
    );
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(one(&built, &[]), 24 * 100 + 4 * 10 + 8);
}

/// Constant reads and a write through a borrowed element need no bounds lang item.
#[test]
fn fixed_array_indices_use_direct_offsets() {
    use blaze_lir::Op;
    let mut w = TestWorld::new();
    w.func(1, "main", &[], U32);
    w.func(30, "K", &[], USIZE);
    w.consts.push((ItemKey(30), Some(record(&3u64.to_le_bytes(), 3))));
    for (index, expected) in [(0u128, 1u128), (15, 16), (3, 42)] {
        let mut b = BodyBuf::new();
        let a = b.bind("a");
        let elems: [ExprId; 16] = core::array::from_fn(|i| b.int(Cast::<usize, u128>::widen(i) + 1, SU32));
        let arr = b.array(&elems);
        let base = b.local(a);
        let path = b.path("K");
        let k = b.e(Expr::Path(path));
        let place = b.index(base, k);
        let ptr = b.e(Expr::Ref { mutbl: Mutbl::Mut, operand: place });
        let lhs = b.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand: ptr });
        let rhs = b.int(42, None);
        let write = b.e(Expr::Assign { lhs, rhs });
        let base = b.local(a);
        let suffix = (index == 15).then_some(IntSuffix::Uint(UintTy::Usize));
        let k = b.int(index, suffix);
        let read = b.index(base, k);
        let root = b.block(
            &[
                Stmt::Let { pat: a, ty: None, init: Some(arr), else_: None },
                Stmt::Expr { expr: write, semi: true },
            ],
            Some(read),
        );
        let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
        let view = built.func.view();
        assert!(built.refs.is_empty());
        for inst in 0..view.len() {
            assert!(
                !matches!(view.op(inst), Op::Icmp | Op::Br | Op::Mul | Op::Call | Op::Invoke | Op::Trap | Op::Unreachable),
                "unexpected op for index {index}:\n{}", blaze_lir::print(view),
            );
        }
        assert_eq!(one(&built, &[]), expected);
    }
}

#[test]
fn constant_block_and_instance_indices_use_their_evaluated_values() {
    let mut w = TestWorld::new();
    w.generic_func(1, "main", 1, &[], U32);
    let word = w.ty(USIZE);
    with alloc = blaze_own::testing::heap().alloc() {
        w.const_params.0.push((0, word));
        w.param_names.0.push((Name::of("N"), 0));
    }
    let mut b = BodyBuf::new();
    let a = b.bind("a");
    let elems = [1u128, 2, 4, 8].map(|v| b.int(v, SU32));
    let array = b.array(&elems);
    let base = b.local(a);
    let lhs = b.int(1, Some(IntSuffix::Uint(UintTy::Usize)));
    let rhs = b.int(2, None);
    let sum = b.bin(BinOp::Add, lhs, rhs);
    let block = b.e(Expr::ConstBlock { stmts: List::EMPTY, tail: Some(sum), scope: ScopeId(0) });
    w.const_block = Some((MAIN, block, record(&3u64.to_le_bytes(), 3)));
    let last = b.index(base, block);
    let base = b.local(a);
    let path = b.path("N");
    let n = b.e(Expr::Path(path));
    let nth = b.index(base, n);
    let value = b.bin(BinOp::Add, last, nth);
    let root = b.block(&[Stmt::Let { pat: a, ty: None, init: Some(array), else_: None }], Some(value));
    for (index, expected) in [(0, 9), (2, 12)] {
        let mut ground = PortableTys::new_in(blaze_own::testing::heap().alloc());
        let arg = fixture_ok(ground.usize_value(index), "index interns");
        let built = build_instance(&w, &b, MAIN, root, &[arg], &mut ground).unwrap_or_else(|e| panic!("{e}"));
        assert!(built.refs.is_empty());
        assert_eq!(one(&built, &[]), expected);
    }
}

/// `fn propagate(x: Result<u8, E>) -> Result<u8, u32 | bool | char> { Ok(x?) }`.
/// Only the residual edge constructs the destination error union.
#[test]
fn question_mark_adjusts_only_the_error_payload() -> Result<(), BuildError> {
    use blaze_typeck::AdjustKind;
    use blaze_typeck::fixture::{Bb, Fx, rung_7c};
    use blaze_typeck::typed_body::{AggregateKind, StmtKind, Value};

    let alloc = blaze_own::testing::heap().alloc();
    for (expected, tags) in [
        (AdjustKind::UnionInject { variant: 2 }, &[2u32][..]),
        (AdjustKind::UnionWiden, &[1u32, 2][..]),
    ] {
        let (mut fx, items) = rung_7c();
        let ok = fx.u8();
        let word = fx.u32();
        let flag = fx.ty(PNode::Bool);
        let letter = fx.ty(PNode::Char);
        let src = if expected == AdjustKind::UnionWiden {
            let members = fx.list(&[flag, letter]);
            fx.ty(PNode::Union(members))
        } else {
            letter
        };
        let members = fx.list(&[word, flag, letter]);
        let dst = fx.ty(PNode::Union(members));
        let input = Fx::adt(&mut fx, items.result, &[ok, src]);
        let output = Fx::adt(&mut fx, items.result, &[ok, dst]);
        let owner = fx.func("propagate", 0, &[input], output, Default::default());
        fx.finish();

        let mut body = Bb::new();
        let x = body.param("x");
        let operand = body.local(x);
        let question = body.try_op(operand);
        let ctor = body.path(&["Result", "Ok"]);
        let root = body.call(ctor, &[question]);
        let view = body.view(owner, root);
        let mut infer = InferCtx::new_in(alloc);
        let Outcome::Done(checked) = fixture_ok(
            blaze_typeck::check(&view, &fx, &mut infer, &Needs::new_in(alloc), alloc),
            "check union propagation",
        ) else { panic!("incomplete try fixture") };
        assert!(checked.diags.is_empty(), "{:?}", checked.diags);
        assert_eq!(checked.try_adjustment_of(question).map(|(kind, _)| kind), Some(expected));
        assert!(!checked.adjusts.column::<0>().contains(&question));

        let Some(sig) = fx.sig_of(owner) else { panic!("missing propagate signature") };
        let adts: Fixture<&Fx> = Fixture {
            adt: |f, key| f.data.adt_of(key),
            abi: |_, _| Some(Abi::Rust),
            nounwind: |_, _| Some(false),
            track_caller: |_, _, _| Ok(Some(false)),
            ..Fixture::new(&fx)
        };
        let mut ground = PortableTys::new_in(alloc);
        let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
        let air = crate::lower_checked_to_air(&view, &checked, &sig, &mut subst, &adts, Global)?;
        let air = blaze_own::LinearGuard::new(air, |air| blaze_own::DropWith::drop_with(air, alloc));
        let verified = fixture_ok(air.body.verify(), "verify propagated AIR");
        let mut actual = Vec::new_in(Global);
        for stmt in verified.view().statements {
            if let StmtKind::Assign {
                value: Value::Aggregate { kind: AggregateKind::Adt(tag), ty, .. }, ..
            } = stmt.kind {
                let Some(&pty) = air.ground_types.get(ty.index()) else { panic!("missing AIR type") };
                if matches!(subst.ground.view().get(pty), Some(PNode::Union(_))) {
                    actual.push(tag);
                }
            }
        }
        assert_eq!(actual.as_slice(), tags);
        let stage = crate::build_air_stage_b(&air, &mut subst, &adts, None, alloc, Global)?;
        assert!(stage.refs.iter().any(|r| r.item == fx.key_of("branch")));
        assert!(stage.refs.iter().all(|r| r.item != fx.key_of("from_residual")));
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum ConstTryRoot {
    Inline(u32),
    Item,
    WrongBreakType,
    WrongCallType,
}

fn build_const_try(root: ConstTryRoot) -> Result<Built<Global>, BuildError> {
    use blaze_typeck::fixture::{Bb, Fx, rung_7c};

    let (mut fx, items) = rung_7c();
    let n = fx.u32();
    let result = Fx::adt(&mut fx, items.result, &[n, n]);
    let ok = fx.func("ok_fn", 0, &[], result, Default::default());
    let owner = fx.func("read_ok", 0, &[], n, Default::default());
    fx.set_const_strict(true);
    for function in [ok, fx.key_of("branch"), fx.key_of("from_residual")] {
        fx.set_const_fn(function);
    }

    let mut world = TestWorld::new();
    world.func(owner.0, "read_ok", &[], U32);
    let mut b = Bb::new();
    let callee = b.path(&["ok_fn"]);
    let operand = b.call(callee, &[]);
    let question = b.try_op(operand);
    let expr = match root {
        ConstTryRoot::Inline(value) => {
            let block = b.e_const_block(&[], Some(question));
            world.const_block = Some((owner, block, record(&value.to_le_bytes(), 2)));
            block
        }
        ConstTryRoot::Item | ConstTryRoot::WrongBreakType | ConstTryRoot::WrongCallType => {
            fx.set_const_initializer(owner);
            question
        }
    };
    fx.finish();
    let view = b.view(owner, expr);
    let alloc = blaze_own::testing::heap().alloc();
    let mut ty = InferCtx::new_in(alloc);
    let outcome = fixture_ok(
        blaze_typeck::check(&view, &fx, &mut ty, &Needs::new_in(alloc), alloc),
        "check const try",
    );
    let Outcome::Done(mut checked) = outcome else { panic!("incomplete const try fixture") };
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);
    let Some(site) = blaze_typeck::const_try::detect_desugared_try_match(&view, question) else {
        panic!("expected a desugared try match");
    };
    assert!(!checked.callees.column::<0>().contains(&site.residual_call));
    let corrupt = match root {
        ConstTryRoot::Inline(_) | ConstTryRoot::Item => None,
        ConstTryRoot::WrongBreakType => Some(site.break_body),
        ConstTryRoot::WrongCallType => Some(site.residual_call),
    };
    if let Some(id) = corrupt {
        let Some(&output) = checked.expr_ty.get(question.ix()) else { panic!("missing try output") };
        let Some(slot) = checked.expr_ty.get_mut(id.ix()) else { panic!("missing residual type") };
        *slot = output;
    }
    let Some(sig) = fx.sig_of(owner) else { panic!("missing read_ok signature") };
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let body = BodyBuf::new();
    crate::build(&view, &checked, &sig, &mut subst, &test_adts(&world, &body), Global)
}

#[test]
fn inline_const_try_uses_only_the_evaluated_record() -> Result<(), BuildError> {
    use blaze_lir::Op;

    let built = build_const_try(ConstTryRoot::Inline(42))?;
    let view = built.func.view();
    fixture_ok(blaze_lir::verify(view), "verify inline const try");
    emits(&built, &[]);
    assert!(built.refs.is_empty());
    for i in 0..view.len() {
        assert!(
            !matches!(
                view.op(i),
                Op::Call | Op::Invoke | Op::TailCall | Op::CallIndirect | Op::InvokeIndirect
                    | Op::TailCallIndirect | Op::Br | Op::Trap | Op::Unreachable
            ),
            "{}", blaze_lir::print(view),
        );
    }
    assert_eq!(one(&built, &[]), 42);
    Ok(())
}

#[test]
fn discharged_try_cannot_enter_runtime_lowering() {
    assert!(matches!(build_const_try(ConstTryRoot::Item), Err(BuildError::Malformed {
        what: "const-context `?` reached runtime lowering without compile-time const evaluation",
    })));
}

#[test]
fn missing_residual_callee_requires_both_never_types() {
    for root in [ConstTryRoot::WrongBreakType, ConstTryRoot::WrongCallType] {
        assert!(matches!(build_const_try(root), Err(BuildError::Malformed {
            what: "missing FromResidual callee without both never types",
        })));
    }
}

#[test]
fn nested_array_indices_keep_the_base_effect() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], U32);
    let mut b = BodyBuf::new();
    let seen = b.bind("seen");
    let zero = b.int(0, SU32);
    let lhs = b.local(seen);
    let rhs = b.int(40, SU32);
    let write = b.e(Expr::Assign { lhs, rhs });
    let rows: [ExprId; 2] = core::array::from_fn(|i| {
        let first = b.int(Cast::<usize, u128>::widen(i) + 1, SU32);
        let second = b.int(9, SU32);
        b.array(&[first, second])
    });
    let array = b.array(&rows);
    let base = b.block(&[Stmt::Expr { expr: write, semi: true }], Some(array));
    let i = b.int(1, None);
    let row = b.index(base, i);
    let j = b.int(0, None);
    let elem = b.index(row, j);
    let value = b.local(seen);
    let sum = b.bin(BinOp::Add, elem, value);
    let root = b.block(&[Stmt::Let { pat: seen, ty: None, init: Some(zero), else_: None }], Some(sum));
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    assert!(built.refs.is_empty());
    let view = built.func.view();
    assert!(!(0..view.len()).any(|i| matches!(view.op(i), blaze_lir::Op::Br | blaze_lir::Op::Mul)));
    assert_eq!(one(&built, &[]), 42);
}

fn assert_one_bounds_check(built: &Built<Global>, bounds: ItemKey) {
    use blaze_lir::Op;
    let view = built.func.view();
    assert_eq!(built.refs.as_slice(), &[Instance { item: bounds, args: List::EMPTY }]);
    assert!(has_call_sig(built, &[Ty::I64, Ty::I64], &[]));
    for op in [Op::Icmp, Op::Br, Op::Call, Op::Unreachable] {
        assert_eq!((0..view.len()).filter(|&i| view.op(i) == op).count(), 1, "{}", blaze_lir::print(view));
    }
}

#[test]
fn a_block_index_with_a_literal_tail_runs_once() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], U32);
    let bounds = w.bounds_fn();
    let mut b = BodyBuf::new();
    let seen = b.bind("seen");
    let initial = b.int(0, SU32);
    let a = b.bind("a");
    let first = b.int(41, SU32);
    let array = b.array(&[first]);
    let base = b.local(a);
    let lhs = b.local(seen);
    let old = b.local(seen);
    let step = b.int(1, SU32);
    let rhs = b.bin(BinOp::Add, old, step);
    let change = b.e(Expr::Assign { lhs, rhs });
    let zero = b.int(0, None);
    let index = b.block(&[Stmt::Expr { expr: change, semi: true }], Some(zero));
    let element = b.index(base, index);
    let count = b.local(seen);
    let result = b.bin(BinOp::Add, element, count);
    let root = b.block(
        &[
            Stmt::Let { pat: seen, ty: None, init: Some(initial), else_: None },
            Stmt::Let { pat: a, ty: None, init: Some(array), else_: None },
        ],
        Some(result),
    );
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    assert_one_bounds_check(&built, bounds);
    assert_eq!(one(&built, &[]), 42);
}

#[test]
fn borrowed_arrays_check_bounds_even_for_zero_sized_elements() {
    for (elem, len, index) in [(U32, 0, 0), (U32, 16, u64::MAX), (UNIT, 0, 0), (UNIT, 16, 5)] {
        let mut w = TestWorld::new();
        let array = w.array(elem, len);
        let borrowed = w.ref_(Mutbl::Not, array);
        w.func(1, "main", &[borrowed], elem);
        let bounds = w.bounds_fn();
        let mut b = BodyBuf::new();
        let a = b.bind("a");
        with alloc = blaze_own::testing::heap().alloc() {
            b.params.0.push(a);
        }
        let base = b.local(a);
        let k = b.int(u128::from(index), Some(IntSuffix::Uint(UintTy::Usize)));
        let root = b.index(base, k);
        let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
        if index < len {
            assert!(built.refs.is_empty());
        } else {
            assert_one_bounds_check(&built, bounds);
        }
    }
}

#[test]
fn past_the_end_of_an_array_and_zero_on_a_slice_keep_the_bounds_check() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], U32);
    let bounds = w.bounds_fn();
    let mut b = BodyBuf::new();
    let elems: [ExprId; 16] = core::array::from_fn(|i| b.int(Cast::<usize, u128>::widen(i), SU32));
    let arr = b.array(&elems);
    let a = b.bind("a");
    let base = b.local(a);
    let past = b.int(16, None);
    let read = b.index(base, past);
    let root = b.block(&[Stmt::Let { pat: a, ty: None, init: Some(arr), else_: None }], Some(read));
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    assert_one_bounds_check(&built, bounds);
    let refused = match run(&built, &[]) {
        Err(err) => err,
        Ok(values) => panic!("index 16 must call the bounds function: got Ok({values:?})"),
    };
    assert!(refused.contains("op: Call"), "{refused}");

    let mut w = TestWorld::new();
    let elem = w.ty(U32);
    let slice = w.ref_(Mutbl::Not, PNode::Slice(elem));
    w.func(1, "main", &[slice], U32);
    let bounds = w.bounds_fn();
    let mut b = BodyBuf::new();
    let s = b.bind("s");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.push(s);
    }
    let base = b.local(s);
    let zero = b.int(0, None);
    let root = b.index(base, zero);
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    assert_one_bounds_check(&built, bounds);
}

/// `fn main(i: usize) -> u32 { let a = [7u32, 8, 9]; a[i] }`: in range the element; out of
/// range the run reaches the call of `panic_bounds_check`, which is the function's one ref.
#[test]
fn an_index_out_of_range_calls_the_bounds_fn() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[USIZE], U32);
    let mut b = BodyBuf::new();
    let i = b.bind("i");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.push(i);
    }
    let a = b.bind("a");
    let e7 = b.int(7, SU32);
    let e8 = b.int(8, None);
    let e9 = b.int(9, None);
    let arr = b.array(&[e7, e8, e9]);
    let a_e = b.local(a);
    let i_e = b.local(i);
    let ai = b.index(a_e, i_e);
    let root = b.block(&[Stmt::Let { pat: a, ty: None, init: Some(arr), else_: None }], Some(ai));
    let refused = build(&w, &b, root).err().unwrap_or_default();
    assert!(refused.contains("panic_bounds_check"), "no lang item fn is refused by name: {refused}");
    let bounds = w.bounds_fn();
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    assert_one_bounds_check(&built, bounds);
    assert_eq!(one(&built, &[Val::Int(2)]), 9);
    assert_eq!(one(&built, &[Val::Int(0)]), 7);
    let refused = match run(&built, &[Val::Int(3)]) {
        Err(err) => err,
        Ok(values) => panic!("an index past the end runs the bounds fn: got Ok({values:?})"),
    };
    assert!(refused.contains("op: Call"), "{refused}");
    let text = blaze_lir::print(built.func.view());
    assert!(text.lines().any(|l| l.contains("call") && l.contains("ref0")), "{text}");
}

/// `let mut p = P { a: 1, b: 2 }; (&mut p).a = 7; *(&mut p.b) += 3; p.a + p.b as i32`, and
/// `fn set(r: &mut P, v: i32) { r.a = v }`, which stores through its pointer parameter.
#[test]
fn a_write_through_a_mutable_reference_is_seen() {
    let mut w = TestWorld::new();
    let p_ty = p_and_mk(&mut w);
    w.func(1, "main", &[], I32);
    let mut b = BodyBuf::new();
    let p = b.bind("p");
    let one_ = b.int(1, None);
    let two = b.int(2, None);
    let lit = p_lit(&mut b, one_, two);
    let p_e = b.local(p);
    let r = b.e(Expr::Ref { mutbl: Mutbl::Mut, operand: p_e });
    let ra = b.field(r, "a");
    let seven = b.int(7, None);
    let set = b.e(Expr::Assign { lhs: ra, rhs: seven });
    let p_e = b.local(p);
    let pb = b.field(p_e, "b");
    let r = b.e(Expr::Ref { mutbl: Mutbl::Mut, operand: pb });
    let star = b.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand: r });
    let three = b.int(3, None);
    let add = b.e(Expr::AssignOp { op: BinOp::Add, lhs: star, rhs: three });
    let p_e = b.local(p);
    let pa = b.field(p_e, "a");
    let p_e = b.local(p);
    let pb = b.field(p_e, "b");
    let i32_ty = fixture_ok(b.types.intern(I32), "a type interns");
    let cast = b.e(Expr::Cast { operand: pb, ty: i32_ty });
    let sum = b.bin(BinOp::Add, pa, cast);
    let root = b.block(
        &[
            Stmt::Let { pat: p, ty: None, init: Some(lit), else_: None },
            Stmt::Expr { expr: set, semi: true },
            Stmt::Expr { expr: add, semi: true },
        ],
        Some(sum),
    );
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(one(&built, &[]), 7 + 5);

    let r_ty = w.ref_(Mutbl::Mut, p_ty);
    w.func(6, "set", &[r_ty, I32], UNIT);
    let mut callee = BodyBuf::new();
    let r = callee.bind("r");
    let v = callee.bind("v");
    with alloc = blaze_own::testing::heap().alloc() {
        callee.params.0.extend_from_slice(&[r, v]);
    }
    let r_e = callee.local(r);
    let ra = callee.field(r_e, "a");
    let v_e = callee.local(v);
    let root = callee.e(Expr::Assign { lhs: ra, rhs: v_e });
    let mut g = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let set = build_instance(&w, &callee, ItemKey(6), root, &[], &mut g).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(set.func.view());
    assert_eq!(own_sig(&set), (vec_of(&[Ty::PTR, Ty::I32]), vec_of(&[])), "{text}");
    // `r` and `v` into their slots, then `v` through `r`.
    assert_eq!(text.lines().filter(|l| l.contains("store")).count(), 3, "{text}");
}

/// `fn stop(index: usize, len: usize) -> ! { loop {} }`: built, and it never returns.
#[test]
fn a_fn_returning_never_loops() {
    let mut w = TestWorld::new();
    w.bounds_fn();
    let mut b = BodyBuf::new();
    let i = b.bind("index");
    let n = b.bind("len");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.extend_from_slice(&[i, n]);
    }
    let lp = b.e(Expr::Missing);
    let body = b.block(&[], None);
    b.set(lp, Expr::Loop { body });
    let root = b.block(&[], Some(lp));
    let mut g = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let built = build_instance(&w, &b, ItemKey(5), root, &[], &mut g).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(own_sig(&built), (vec_of(&[Ty::I64, Ty::I64]), vec_of(&[])));
    let ran = match run(&built, &[Val::Int(1), Val::Int(0)]) {
        Err(err) => err,
        Ok(values) => panic!("it never returns: got Ok({values:?})"),
    };
    assert!(ran.contains("out of fuel"), "{ran}");
}

/// The kinds and exts of signature `sig`'s parameters.
fn param_kinds(built: &Built<Global>, sig: SigId) -> Vec<(u8, u8), Global> {
    let view = built.func.view();
    let mut out = Vec::new_in(Global);
    out.extend(view.sig(sig).params.iter().map(|p| (p.kind, p.ext)));
    out
}

/// lib.rs, "The C ABI": `extern "C" fn mk(a: i32, b: u8) -> P`, `P` 8 bytes, returns P as
/// one `i64` read from its place; its `u8` is zero-extended (Apple). A call of it stores the
/// `i64` back at P's width.
#[test]
fn a_c_struct_of_8_bytes_is_returned_in_one_register() {
    let mut w = TestWorld::new();
    p_and_mk(&mut w);
    with alloc = blaze_own::testing::heap().alloc() {
        w.c_abi.0.push(ItemKey(3));
    }
    let mut callee = BodyBuf::new();
    let a = callee.bind("a");
    let bb = callee.bind("b");
    with alloc = blaze_own::testing::heap().alloc() {
        callee.params.0.extend_from_slice(&[a, bb]);
    }
    let a_e = callee.local(a);
    let b_e = callee.local(bb);
    let root = p_lit(&mut callee, a_e, b_e);
    let mut g = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let mk = build_instance(&w, &callee, ItemKey(3), root, &[], &mut g).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(mk.func.view());
    assert_eq!(own_sig(&mk), (vec_of(&[Ty::I32, Ty::I8]), vec_of(&[Ty::I64])), "{text}");
    let own = SigId(mk.func.view().head.sig);
    assert_eq!(param_kinds(&mk, own).as_slice(), &[(0, 0), (0, 1)], "the u8 is zext: {text}");
    w.func(1, "main", &[], I32);
    let mut b = BodyBuf::new();
    let x = b.int(1, None);
    let y = b.int(2, None);
    let call = b.call("mk", &[x, y]);
    let field = b.field(call, "a");
    let main = build(&w, &b, field).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(main.func.view());
    assert!(has_call_sig(&main, &[Ty::I32, Ty::I8], &[Ty::I64]), "{text}");
}

/// `#[repr(C)] struct Q { a: u32, b: u32, c: u32 }` (12 bytes) and `#[repr(C)] struct Big
/// { a: u64, b: u64, c: u64 }` (24): `extern "C" fn take(q: Q, big: Big) -> Big` takes Q in two
/// `i64`s, the last read as an `i32` inside its 12 bytes, Big by a `byval` pointer, and returns
/// Big through `sret`.
#[test]
fn c_composites_go_in_words_byval_and_sret() {
    let mut w = TestWorld::new();
    let u64_ = PNode::Uint(UintTy::U64);
    w.strukt(9, "Q", &[("a", U32), ("b", U32), ("c", U32)]);
    w.strukt(11, "Big", &[("a", u64_), ("b", u64_), ("c", u64_)]);
    let c = ReprAttrs { c: true, ..ReprAttrs::RUST };
    with alloc = blaze_own::testing::heap().alloc() {
        w.reprs.0.extend_from_slice(&[(ItemKey(9), c), (ItemKey(11), c)]);
    }
    let (q, big) = (PNode::Adt(ItemKey(9), List::EMPTY), PNode::Adt(ItemKey(11), List::EMPTY));
    w.func(3, "take", &[q, big], big);
    with alloc = blaze_own::testing::heap().alloc() {
        w.c_abi.0.push(ItemKey(3));
    }
    let mut callee = BodyBuf::new();
    let qp = callee.bind("q");
    let bp = callee.bind("big");
    with alloc = blaze_own::testing::heap().alloc() {
        callee.params.0.extend_from_slice(&[qp, bp]);
    }
    let root = callee.local(bp);
    let mut g = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let take = build_instance(&w, &callee, ItemKey(3), root, &[], &mut g).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(take.func.view());
    assert_eq!(own_sig(&take), (vec_of(&[Ty::PTR, Ty::I64, Ty::I64, Ty::PTR]), vec_of(&[])), "{text}");
    let own = SigId(take.func.view().head.sig);
    use blaze_lir::func::ParamKind;
    let mut kinds = Vec::new_in(Global);
    kinds.extend(param_kinds(&take, own).iter().map(|&(k, _)| match ParamKind::from_byte(k) {
        Some(kind) => kind,
        None => panic!("parameter kind"),
    }));
    assert_eq!(kinds.as_slice(), &[ParamKind::Sret, ParamKind::Value, ParamKind::Value, ParamKind::Byval], "{text}");
    // Q's second word: its bytes 8..12 as one `i32` store, never an `i64` past its end.
    // Q's slot (`v4`) takes two stores: the first word whole, the second truncated to `i32`.
    assert!(text.contains("v6 = trunc i32 v2") && text.contains("store v6, v4, 8"), "{text}");
    assert_eq!(text.lines().filter(|l| l.contains("store") && l.contains(", v4, ")).count(), 2, "{text}");
}

/// An instance's key is its code identity and its arguments as trees: two ground tables that
/// hold the same arguments at different indices give one key; other arguments, or other code,
/// another.
#[test]
fn instance_keys_follow_the_arguments_not_the_table() {
    let pair = ItemKey(7);
    let code = blaze_ids::ContentId::of("test code", b"fn second");
    let mut first = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let u8_ = fixture_ok(first.intern(PNode::Uint(UintTy::U8)), "intern");
    let inner = fixture_ok(first.intern_list(&[u8_]), "intern");
    let adt = fixture_ok(first.intern(PNode::Adt(pair, inner)), "intern");
    let a = fixture_ok(first.intern_list(&[adt, u8_]), "intern");
    let mut second = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let _unrelated = fixture_ok(second.intern(PNode::Int(IntTy::I64)), "intern");
    let u8_2 = fixture_ok(second.intern(PNode::Uint(UintTy::U8)), "intern");
    let inner2 = fixture_ok(second.intern_list(&[u8_2]), "intern");
    let adt2 = fixture_ok(second.intern(PNode::Adt(pair, inner2)), "intern");
    let b = fixture_ok(second.intern_list(&[adt2, u8_2]), "intern");
    let other = fixture_ok(second.intern_list(&[u8_2, adt2]), "intern");
    let key = |table: &PortableTys<'_>, args, code| {
        fixture_ok(crate::instance_key(code, args, table.view(), blaze_own::testing::heap().alloc()), "a key")
    };
    assert_eq!(key(&first, a, code), key(&second, b, code));
    assert_ne!(key(&second, b, code), key(&second, other, code));
    assert_ne!(key(&first, a, code), key(&first, a, blaze_ids::ContentId::of("test code", b"fn second2")));
}

const DROP_IN_PLACE: ItemKey = ItemKey(20);
const G_DROP: ItemKey = ItemKey(21);
const H_DROP: ItemKey = ItemKey(22);

/// `struct G { x: i32 }` with a `Drop` impl (item 9), `fn consume(g: G)` (item 7) and
/// `#[lang = "drop_in_place"] fn drop_in_place<T>(p: *mut T)`: the type `G`.
fn g_world(w: &mut TestWorld) -> PNode {
    w.strukt(9, "G", &[("x", I32)]);
    let g = PNode::Adt(ItemKey(9), List::EMPTY);
    with alloc = blaze_own::testing::heap().alloc() {
        w.drops.0.push((ItemKey(9), G_DROP));
    }
    w.func(7, "consume", &[g], UNIT);
    let to = w.ty(T);
    w.generic_func(20, "drop_in_place", 1, &[PNode::Ptr(Mutbl::Mut, to)], UNIT);
    w.drop_in_place = Some(DROP_IN_PLACE);
    g
}

/// `G { x: v }`.
fn g_lit(b: &mut BodyBuf, v: u128) -> ExprId {
    let path = b.path("G");
    let x = b.int(v, None);
    let start = fixture_ok(len32(b.field_inits.0.len()), "fixture row fits u32");
    with alloc = blaze_own::testing::heap().alloc() {
        b.field_inits.0.push(FieldInit { name: Name::of("x"), expr: x });
    }
    b.e(Expr::Struct { path, fields: List { start, len: 1 }, base: blaze_typeck::StructBase::None })
}

/// How many calls the function makes of its `n`th reference.
fn calls_of<A: core::alloc::Allocator>(built: &Built<A>, n: usize) -> usize {
    let text = blaze_lir::print(built.func.view());
    let name = format!("ref{n}");
    text.lines().filter(|l| l.contains("call") && l.split(|c: char| !c.is_alphanumeric()).any(|w| w == name)).count()
}

/// `fn main(c: bool) -> i32 { let a = G {..}; let b = G {..}; if c { consume(a); } let d = b; 7 }`:
/// `a` is moved on one path only, so it gets a flag and one guarded drop; `b` is moved
/// unconditionally and never dropped; `d` is dropped once at the block's end (the reference's
/// "Destructors": scopes, moves and drop flags).
#[test]
fn a_value_moved_on_one_path_is_dropped_by_its_flag() {
    let mut w = TestWorld::new();
    g_world(&mut w);
    w.func(1, "main", &[PNode::Bool], I32);
    let mut b = BodyBuf::new();
    let c = b.bind("c");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.push(c);
    }
    let a = b.bind("a");
    let bb = b.bind("b");
    let d = b.bind("d");
    let a_init = g_lit(&mut b, 1);
    let b_init = g_lit(&mut b, 2);
    let a_e = b.local(a);
    let call = b.call("consume", &[a_e]);
    let then = b.block(&[Stmt::Expr { expr: call, semi: true }], None);
    let cond = b.local(c);
    let iff = b.e(Expr::If { cond, then, else_: None });
    let b_e = b.local(bb);
    let seven = b.int(7, None);
    let root = b.block(
        &[
            Stmt::Let { pat: a, ty: None, init: Some(a_init), else_: None },
            Stmt::Let { pat: bb, ty: None, init: Some(b_init), else_: None },
            Stmt::Expr { expr: iff, semi: false },
            Stmt::Let { pat: d, ty: None, init: Some(b_e), else_: None },
        ],
        Some(seven),
    );
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(built.func.view());
    let glue = built.refs.iter().position(|r| r.item == DROP_IN_PLACE).unwrap_or_else(|| panic!("no drop glue is called:\n{text}"));
    assert_eq!(calls_of(&built, glue), 2, "a's guarded drop and d's, never b's:\n{text}");
    let flags = built.func.view().slots.iter().filter(|s| s.size == 1).count();
    assert_eq!(flags, 2, "`c`'s slot and one flag, a's:\n{text}");

    // Without the conditional move, no flag: every state is known statically.
    let mut b2 = BodyBuf::new();
    let a2 = b2.bind("a");
    let c2 = b2.bind("c");
    with alloc = blaze_own::testing::heap().alloc() {
        b2.params.0.push(c2);
    }
    let init = g_lit(&mut b2, 1);
    let seven = b2.int(7, None);
    let root = b2.block(&[Stmt::Let { pat: a2, ty: None, init: Some(init), else_: None }], Some(seven));
    let built = build(&w, &b2, root).unwrap_or_else(|e| panic!("{e}"));
    let Some(glue) = built.refs.iter().position(|r| r.item == DROP_IN_PLACE) else {
        panic!("a's drop");
    };
    assert_eq!(calls_of(&built, glue), 1);
    assert_eq!(built.func.view().slots.iter().filter(|s| s.size == 1).count(), 1, "`c`'s slot only");
}

/// The glue of `struct H { g: G, n: i32, g2: G }` with its own `Drop`: `<H as Drop>::drop`
/// first, then each field that needs drop in declaration order (the reference's
/// "Destructors": the value's own destructor, then its fields).
#[test]
fn drop_glue_runs_the_impl_then_the_fields_in_order() {
    let mut w = TestWorld::new();
    let g = g_world(&mut w);
    w.strukt(10, "H", &[("g", g), ("n", I32), ("g2", g)]);
    with alloc = blaze_own::testing::heap().alloc() {
        w.drops.0.push((ItemKey(10), H_DROP));
    }
    let mut b = BodyBuf::new();
    let p = b.bind("to_drop");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.push(p);
    }
    let root = b.block(&[], None);
    let view = b.view(DROP_IN_PLACE, root);
    let checked = fixture_ok(w.check(&view), "drop_in_place check");
    let mut ground = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let h = fixture_ok(ground.intern(PNode::Adt(ItemKey(10), List::EMPTY)), "intern");
    let Some(sig) = w.sig(DROP_IN_PLACE) else {
        panic!("a signature");
    };
    let mut subst = Subst { args: &[h], ground: &mut ground, scratch: blaze_own::testing::heap().alloc() };
    let mut adts = test_adts(&w, &b);
    adts.target_layout = crate::layout::TargetLayout::new(crate::layout::PtrBytes::B4);
    let narrow = fixture_ok(
        crate::build_drop_glue(&view, &checked, &sig, &mut subst, &adts, Global),
        "32-bit drop glue",
    );
    assert_eq!(narrow.func.view().head.ptr_bits, 32);
    let built = crate::build_drop_glue(&view, &checked, &sig, &mut subst, &test_adts(&w, &b), Global)
        .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(built.func.view().head.ptr_bits, 64);
    let text = blaze_lir::print(built.func.view());
    let g_ty = fixture_ok(ground.intern(PNode::Adt(ItemKey(9), List::EMPTY)), "intern");
    let h_list = fixture_ok(ground.intern_list(&[h]), "intern");
    let g_list = fixture_ok(ground.intern_list(&[g_ty]), "intern");
    assert_eq!(
        built.refs.as_slice(),
        &[Instance { item: H_DROP, args: h_list }, Instance { item: DROP_IN_PLACE, args: g_list }],
        "{text}"
    );
    assert_eq!(calls_of(&built, 0), 1, "{text}");
    assert_eq!(calls_of(&built, 1), 2, "g, then g2:\n{text}");
    // The calls in order: the impl's, then g's at offset 0, then g2's at offset 8.
    let order: Vec<&str, Global> = {
        let mut v = Vec::new_in(Global);
        v.extend(text.lines().filter(|l| l.contains("call")));
        v
    };
    assert!(order[0].contains("ref0"), "{text}");
}

/// Direct calls to `drop_in_place::<T>` when `!needs_drop::<T>()` emit zero LIR call instructions
/// and zero `built.refs` entries (for primitives, plain structs, slices of Copy types, and `str`),
/// while calls to `drop_in_place::<G>` (where `G: Drop`) still emit the call and reference.
#[test]
fn drop_glue_direct_call_elided_when_not_needs_drop_and_preserved_when_drop() {
    let mut w = TestWorld::new();
    let g = g_world(&mut w);
    w.strukt(40, "Plain", &[("a", I32), ("b", PNode::Uint(UintTy::U64))]);
    let plain = PNode::Adt(ItemKey(40), List::EMPTY);
    let t_u8 = w.ty(U8);
    let slice_u8 = w.ty(PNode::Slice(t_u8));
    let t_i32 = w.ty(I32);
    let t_plain = w.ty(plain);
    let t_str = w.ty(PNode::Str);
    let t_g = w.ty(g);

    let noop_fn = ItemKey(50);
    w.func(
        50,
        "elided",
        &[
            PNode::Ptr(Mutbl::Mut, t_i32),
            PNode::Ptr(Mutbl::Mut, t_plain),
            PNode::Ptr(Mutbl::Mut, slice_u8),
            PNode::Ptr(Mutbl::Mut, t_str),
        ],
        UNIT,
    );

    let mut b = BodyBuf::new();
    let p_i32 = b.bind("p_i32");
    let p_plain = b.bind("p_plain");
    let p_slice = b.bind("p_slice");
    let p_str = b.bind("p_str");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.extend_from_slice(&[p_i32, p_plain, p_slice, p_str]);
    }
    let s1 = {
        let a = b.local(p_i32);
        let c = b.call("drop_in_place", &[a]);
        Stmt::Expr { expr: c, semi: true }
    };
    let s2 = {
        let a = b.local(p_plain);
        let c = b.call("drop_in_place", &[a]);
        Stmt::Expr { expr: c, semi: true }
    };
    let s3 = {
        let a = b.local(p_slice);
        let c = b.call("drop_in_place", &[a]);
        Stmt::Expr { expr: c, semi: true }
    };
    let s4 = {
        let a = b.local(p_str);
        let c = b.call("drop_in_place", &[a]);
        Stmt::Expr { expr: c, semi: true }
    };
    let root = b.block(&[s1, s2, s3, s4], None);
    let view = b.view(noop_fn, root);
    let alloc = blaze_own::testing::heap().alloc();
    let checked = fixture_ok(w.check(&view), "elided check");
    let mut ground = PortableTys::new_in(alloc);
    let Some(sig) = w.sig(noop_fn) else {
        panic!("elided sig");
    };
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let built = crate::build(&view, &checked, &sig, &mut subst, &test_adts(&w, &b), alloc)
        .unwrap_or_else(|e| panic!("elided build failed: {e}"));
    let text = blaze_lir::print(built.func.view());
    assert!(
        built.refs.is_empty(),
        "direct drop_in_place calls for !needs_drop types (i32, Plain, [u8], str) must emit ZERO refs:\n{text}"
    );
    assert!(
        !text.contains("call"),
        "direct drop_in_place calls for !needs_drop types must emit ZERO call instructions:\n{text}"
    );

    // Control: `drop_in_place::<G>` (where `G: Drop`) MUST still emit the call and ref.
    let drop_fn = ItemKey(51);
    w.func(51, "kept", &[PNode::Ptr(Mutbl::Mut, t_g)], UNIT);
    let mut b2 = BodyBuf::new();
    let pg = b2.bind("pg");
    with alloc = blaze_own::testing::heap().alloc() {
        b2.params.0.push(pg);
    }
    let s = {
        let a = b2.local(pg);
        let c = b2.call("drop_in_place", &[a]);
        Stmt::Expr { expr: c, semi: true }
    };
    let root2 = b2.block(&[s], None);
    let view2 = b2.view(drop_fn, root2);
    let checked2 = fixture_ok(w.check(&view2), "kept check");
    let Some(sig2) = w.sig(drop_fn) else {
        panic!("kept sig");
    };
    let mut subst2 = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let built2 = crate::build(&view2, &checked2, &sig2, &mut subst2, &test_adts(&w, &b2), alloc)
        .unwrap_or_else(|e| panic!("kept build failed: {e}"));
    let text2 = blaze_lir::print(built2.func.view());
    assert_eq!(built2.refs.len(), 1, "drop_in_place::<G> must emit 1 ref:\n{text2}");
    assert_eq!(built2.refs[0].item, DROP_IN_PLACE, "ref must be drop_in_place:\n{text2}");
    assert_eq!(calls_of(&built2, 0), 1, "drop_in_place::<G> must emit 1 call:\n{text2}");
}

/// `enum E { A, B(i32, u8), C(u8) }` (key 30; variants 31, 32, 33).
fn e_world(w: &mut TestWorld) -> PNode {
    w.enum_(
        30,
        &[("A", CtorKind::Unit, &[]), ("B", CtorKind::Tuple, &[("0", I32), ("1", U8)]), ("C", CtorKind::Tuple, &[("0", U8)])],
    );
    PNode::Adt(ItemKey(30), List::EMPTY)
}

/// lib.rs, "Enums": `fn main(k: i32) -> i32 { let e = match k { 0 => A, 1 => B(40, 2), _ => C(9) };
/// let f = e; match f { A => 1, B(a, b) => a + b as i32, C(c) => c as i32 + 100 } }`: each
/// variant built (tag, then its fields), copied by its tag, and taken apart by a switch on it.
#[test]
fn an_enum_is_built_copied_and_matched() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[I32], I32);
    e_world(&mut w);
    let mut b = BodyBuf::new();
    let k = b.bind("k");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.push(k);
    }
    let e = b.bind("e");
    let f = b.bind("f");
    // match k { 0 => A, 1 => B(40, 2), _ => C(9) }
    let p0 = b.pat_int(0);
    let p1 = b.pat_int(1);
    let wild = b.pat(Pat::Wild);
    let a_path = b.path("A");
    let a_val = b.e(Expr::Path(a_path));
    let forty = b.int(40, None);
    let two = b.int(2, None);
    let b_val = b.call("B", &[forty, two]);
    let nine = b.int(9, None);
    let c_val = b.call("C", &[nine]);
    let start = fixture_ok(len32(b.arms.0.len()), "fixture row fits u32");
    with alloc = blaze_own::testing::heap().alloc() {
        b.arms.0.push(Arm { pat: p0, guard: None, body: a_val });
        b.arms.0.push(Arm { pat: p1, guard: None, body: b_val });
        b.arms.0.push(Arm { pat: wild, guard: None, body: c_val });
    }
    let k_e = b.local(k);
    let make = b.e(Expr::Match { scrutinee: k_e, arms: List { start, len: 3 } });
    // match f { A => 1, B(a, b) => a + b as i32, C(c) => c as i32 + 100 }
    let pa_path = b.path("A");
    let pa = b.pat(Pat::Path(pa_path));
    let x = b.bind("a");
    let y = b.bind("b");
    let pb_path = b.path("B");
    let elems = b.pats_list(&[x, y]);
    let pb = b.pat(Pat::TupleStruct { path: pb_path, elems, rest: None });
    let z = b.bind("c");
    let pc_path = b.path("C");
    let elems = b.pats_list(&[z]);
    let pc = b.pat(Pat::TupleStruct { path: pc_path, elems, rest: None });
    let i32_ty = fixture_ok(b.types.intern(I32), "a type interns");
    let one_ = b.int(1, None);
    let x_e = b.local(x);
    let y_e = b.local(y);
    let y_i = b.e(Expr::Cast { operand: y_e, ty: i32_ty });
    let sum = b.bin(BinOp::Add, x_e, y_i);
    let z_e = b.local(z);
    let z_i = b.e(Expr::Cast { operand: z_e, ty: i32_ty });
    let hundred = b.int(100, None);
    let plus = b.bin(BinOp::Add, z_i, hundred);
    let start = fixture_ok(len32(b.arms.0.len()), "fixture row fits u32");
    with alloc = blaze_own::testing::heap().alloc() {
        b.arms.0.push(Arm { pat: pa, guard: None, body: one_ });
        b.arms.0.push(Arm { pat: pb, guard: None, body: sum });
        b.arms.0.push(Arm { pat: pc, guard: None, body: plus });
    }
    let f_e = b.local(f);
    let take = b.e(Expr::Match { scrutinee: f_e, arms: List { start, len: 3 } });
    let e_e = b.local(e);
    let root = b.block(
        &[Stmt::Let { pat: e, ty: None, init: Some(make), else_: None }, Stmt::Let { pat: f, ty: None, init: Some(e_e), else_: None }],
        Some(take),
    );
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    // Copying `let f = e` emits a single bulk `memcpy` (not a per-variant switch tree): only
    // the two source `match` expressions (`match k` and `match f`) emit `switch`.
    let text = blaze_lir::print(built.func.view());
    assert_eq!(text.lines().filter(|l| l.trim_start().starts_with("switch ")).count(), 2, "{text}");
    assert!(text.contains("memcpy "), "{text}");
    assert_eq!(one(&built, &[Val::Int(0)]), 1);
    assert_eq!(one(&built, &[Val::Int(1)]), 42);
    assert_eq!(one(&built, &[Val::Int(2)]), 109);
}

/// lib.rs, "Intrinsics": `transmute::<(u32, u32), [u32; 2]>((40, 2))` read back as an array,
/// and `transmute::<u32, i32>(7)` keeping the bits.
#[test]
fn transmute_keeps_the_bytes() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], U32);
    w.bounds_fn();
    w.generic_func(6, "transmute", 2, &[PNode::Param(0)], PNode::Param(1));
    with alloc = blaze_own::testing::heap().alloc() {
        w.intrinsics.0.push((ItemKey(6), Intrinsic::Table(crate::intrinsics::Which::Transmute)));
    }
    let mut b = BodyBuf::new();
    let a = b.bind("a");
    let forty = b.int(40, SU32);
    let two = b.int(2, SU32);
    let pair = b.tuple(&[forty, two]);
    let call = b.call("transmute", &[pair]);
    let u32_ty = fixture_ok(b.types.intern(U32), "a type interns");
    let arr_ty = fixture_ok(b.types.array_n(u32_ty, 2), "a type interns");
    let a0 = b.local(a);
    let i0 = b.int(0, None);
    let x0 = b.index(a0, i0);
    let a1 = b.local(a);
    let i1 = b.int(1, None);
    let x1 = b.index(a1, i1);
    let sum = b.bin(BinOp::Add, x0, x1);
    let root = b.block(&[Stmt::Let { pat: a, ty: Some(arr_ty), init: Some(call), else_: None }], Some(sum));
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(one(&built, &[]), 42);
}

/// core's `ub_checks()` reached through the intrinsic table (core ub_checks.rs
/// `check_language_ub`'s shape, `.. && intrinsics::ub_checks()` guarding a precondition):
/// ```text
/// fn main(x: u32) -> u32 { if ub_checks() { if x < 10 { 1 } else { 2 } } else { 3 } }
/// ```
/// The answer is the building profile's (`Adts::ub_checks`): with the checks on the
/// precondition is checked (1 for 5, 2 for 12), with them off it is not (3). And
/// `overflow_checks()` answers the overflow setting the same way. A builder that ignored the
/// setting answers one of the two settings wrongly.
/// Prints "ub_checks: on 1 2, off 3 3; overflow_checks: on 1, off 0".
#[test]
fn ub_checks_is_the_building_profiles_answer() {
    let body = |b: &mut BodyBuf| {
        let x = b.bind("x");
        with alloc = blaze_own::testing::heap().alloc() {
            b.params.0.push(x);
        }
        let asked = b.call("ub_checks", &[]);
        let x_e = b.local(x);
        let ten = b.int(10, SU32);
        let cond = b.bin(BinOp::Lt, x_e, ten);
        let one_ = b.int(1, SU32);
        let then_in = b.block(&[], Some(one_));
        let two = b.int(2, SU32);
        let else_in = b.block(&[], Some(two));
        let inner = b.e(Expr::If { cond, then: then_in, else_: Some(else_in) });
        let then = b.block(&[], Some(inner));
        let three = b.int(3, SU32);
        let else_ = b.block(&[], Some(three));
        b.e(Expr::If { cond: asked, then, else_: Some(else_) })
    };
    let mut seen = alloc::vec::Vec::new();
    for ub in [crate::UbChecks::On, crate::UbChecks::Off] {
        let mut w = TestWorld::new();
        w.ub = ub;
        w.func(1, "main", &[U32], U32);
        w.func(6, "ub_checks", &[], PNode::Bool);
        with alloc = blaze_own::testing::heap().alloc() {
            w.intrinsics.0.push((ItemKey(6), Intrinsic::Table(crate::intrinsics::Which::UbChecks)));
        }
        let mut b = BodyBuf::new();
        let root = body(&mut b);
        let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
        seen.push((one(&built, &[Val::Int(5)]), one(&built, &[Val::Int(12)])));
    }
    assert_eq!(seen, [(1, 2), (3, 3)], "ub_checks() under On, then Off");
    let mut flows = alloc::vec::Vec::new();
    for overflow in [crate::OverflowChecks::On, crate::OverflowChecks::Off] {
        let mut w = TestWorld::new();
        w.overflow = overflow;
        w.func(1, "main", &[], PNode::Bool);
        w.func(6, "overflow_checks", &[], PNode::Bool);
        with alloc = blaze_own::testing::heap().alloc() {
            w.intrinsics.0.push((ItemKey(6), Intrinsic::Table(crate::intrinsics::Which::OverflowChecks)));
        }
        let mut b = BodyBuf::new();
        let root = b.call("overflow_checks", &[]);
        let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
        flows.push(one(&built, &[]));
    }
    assert_eq!(flows, [1, 0], "overflow_checks() under On, then Off");
    std::println!("ub_checks: on {} {}, off {} {}; overflow_checks: on {}, off {}", seen[0].0, seen[0].1, seen[1].0, seen[1].1, flows[0], flows[1]);
}

/// Expose a typed host function pointer for an absolute relocation in native test code.
pub(crate) fn host_address<F: core::ops::FnPtr>(entry: F) -> u64 {
    Cast::<usize, u64>::widen(entry.as_ptr().expose_provenance().get())
}

/// `panic_bounds_check` on the host: an index out of bounds stops the test.
#[cfg(target_arch = "aarch64")]
extern "C" fn host_bounds(index: u64, len: u64) {
    panic!("an index out of bounds in emitted code: {index} of {len}");
}

/// Every `panic_const_*` entry point ([`PANIC_CONST`]) on the host: a failed arithmetic check
/// in emitted code stops the test.
#[cfg(target_arch = "aarch64")]
extern "C" fn host_panic_const() {
    panic!("an arithmetic check failed in emitted code");
}

/// `const_eval_select`'s run-time fn on the host: `a * 10 + b`.
#[cfg(target_arch = "aarch64")]
extern "C" fn host_rt(a: u32, b: u32) -> u32 {
    a * 10 + b
}

/// The four pointer intrinsics on the hosted hello's path (`is_null`, `ptr::null`, slice
/// lengths), run:
/// ```text
/// let arr = [1u8, 2, 3]; let s: &[u8] = &arr;
/// let n: usize = ptr_metadata(s);                 // 3
/// let w: &[u8] = aggregate_raw_ptr(&arr, 2usize);  // (arr's address, 2)
/// let m: usize = ptr_metadata(w);                 // 2
/// let x = 7u32; let y = 7u32;
/// let e1: u8 = ptr_guaranteed_cmp(&x, &x);        // 1
/// let e2: u8 = ptr_guaranteed_cmp(&x, &y);        // 0
/// let r: u32 = const_eval_select((4u32, 2u32), cf, rt);   // rt(4, 2) = 42
/// n * 10000 + m * 1000 + e1 * 100 + e2 * 10 + w[1] + r     // 32144 (w[1] through the
/// ```                                                          // slice's own length check)
#[test]
fn pointer_intrinsics_run() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], USIZE);
    w.bounds_fn();
    let p = |i| PNode::Param(i);
    w.generic_func(40, "ptr_metadata", 2, &[p(0)], p(1));
    w.generic_func(41, "aggregate_raw_ptr", 3, &[p(1), p(2)], p(0));
    w.generic_func(42, "ptr_guaranteed_cmp", 1, &[p(0), p(0)], U8);
    w.generic_func(43, "const_eval_select", 4, &[p(0), p(1), p(2)], p(3));
    w.func(44, "cf", &[U32, U32], U32);
    w.func(45, "rt", &[U32, U32], U32);
    for (k, which) in [
        (40, crate::intrinsics::Which::PtrMetadata),
        (41, crate::intrinsics::Which::AggregateRawPtr),
        (42, crate::intrinsics::Which::PtrGuaranteedCmp),
        (43, crate::intrinsics::Which::ConstEvalSelect),
    ] {
        with alloc = blaze_own::testing::heap().alloc() {
            w.intrinsics.0.push((ItemKey(k), Intrinsic::Table(which)));
        }
    }
    let mut b = BodyBuf::new();
    let u8_ty = fixture_ok(b.types.intern(U8), "a type interns");
    let usize_ty = fixture_ok(b.types.intern(USIZE), "a type interns");
    let u32_ty = fixture_ok(b.types.intern(U32), "a type interns");
    let slice = fixture_ok(b.types.intern(PNode::Slice(u8_ty)), "a type interns");
    let slice_ref = fixture_ok(b.types.intern(PNode::Ref(Mutbl::Not, slice)), "a type interns");
    let (arr, s, n, wl, m, x, y, e1, e2, r) =
        (b.bind("arr"), b.bind("s"), b.bind("n"), b.bind("w"), b.bind("m"), b.bind("x"), b.bind("y"), b.bind("e1"), b.bind("e2"), b.bind("r"));
    let su8 = Some(IntSuffix::Uint(UintTy::U8));
    let (one_, two_, three_) = (b.int(1, su8), b.int(2, su8), b.int(3, su8));
    let elems = b.exprs_list(&[one_, two_, three_]);
    let arr_init = b.e(Expr::Array { elems });
    let arr_e = b.local(arr);
    let s_init = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: arr_e });
    let s_e = b.local(s);
    let n_init = b.call("ptr_metadata", &[s_e]);
    let arr_e = b.local(arr);
    let arr_ref = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: arr_e });
    let two_us = b.int(2, Some(IntSuffix::Uint(UintTy::Usize)));
    let w_init = b.call("aggregate_raw_ptr", &[arr_ref, two_us]);
    let w_e = b.local(wl);
    let m_init = b.call("ptr_metadata", &[w_e]);
    let (x_init, y_init) = (b.int(7, SU32), b.int(7, SU32));
    let addr = |b: &mut BodyBuf, l| {
        let e = b.local(l);
        b.e(Expr::Ref { mutbl: Mutbl::Not, operand: e })
    };
    let (ax, ax2) = (addr(&mut b, x), addr(&mut b, x));
    let e1_init = b.call("ptr_guaranteed_cmp", &[ax, ax2]);
    let (ax3, ay) = (addr(&mut b, x), addr(&mut b, y));
    let e2_init = b.call("ptr_guaranteed_cmp", &[ax3, ay]);
    let (four, two) = (b.int(4, SU32), b.int(2, SU32));
    let pair = b.tuple(&[four, two]);
    let cf_path = b.path("cf");
    let cf = b.e(Expr::Path(cf_path));
    let rt_path = b.path("rt");
    let rt = b.e(Expr::Path(rt_path));
    let r_init = b.call("const_eval_select", &[pair, cf, rt]);
    // n * 10000 + m * 1000 + e1 * 100 + e2 * 10 + w[1] + r
    let term = |b: &mut BodyBuf, l, k: u128| {
        let e = b.local(l);
        let c = b.e(Expr::Cast { operand: e, ty: usize_ty });
        let k = b.int(k, None);
        b.bin(BinOp::Mul, c, k)
    };
    let tn = term(&mut b, n, 10000);
    let tm = term(&mut b, m, 1000);
    let t1 = term(&mut b, e1, 100);
    let t2 = term(&mut b, e2, 10);
    let tr = term(&mut b, r, 1);
    let w_e = b.local(wl);
    let i1 = b.int(1, None);
    let w1 = b.index(w_e, i1);
    let tw = b.e(Expr::Cast { operand: w1, ty: usize_ty });
    let mut sum = b.bin(BinOp::Add, tn, tm);
    for t in [t1, t2, tw, tr] {
        sum = b.bin(BinOp::Add, sum, t);
    }
    let let_ = |pat, ty, init| Stmt::Let { pat, ty, init: Some(init), else_: None };
    let root = b.block(
        &[
            let_(arr, None, arr_init),
            let_(s, Some(slice_ref), s_init),
            let_(n, Some(usize_ty), n_init),
            let_(wl, Some(slice_ref), w_init),
            let_(m, Some(usize_ty), m_init),
            let_(x, None, x_init),
            let_(y, None, y_init),
            let_(e1, Some(u8_ty), e1_init),
            let_(e2, Some(u8_ty), e2_init),
            let_(r, Some(u32_ty), r_init),
        ],
        Some(sum),
    );
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(built.func.view());
    // The run-time fn is called directly; the const fn is never referenced.
    assert!(built.refs.iter().any(|r| r.item == ItemKey(45)), "{text}");
    assert!(!built.refs.iter().any(|r| r.item == ItemKey(44)), "{text}");
    #[cfg(target_arch = "aarch64")]
    {
        let host = [(ItemKey(45), host_address::<extern "C" fn(u32, u32) -> u32>(host_rt)), (ItemKey(5), host_address::<extern "C" fn(u64, u64)>(host_bounds))];
        let got = run_native_with(&host, &[(MAIN, None, &built)]);
        assert_eq!(got, 30000 + 2000 + 100 + 0 + 2 + 42, "{text}");
    }
}

/// lib.rs, "Wide pointers": `let s: &str = "hello";` is the bytes as data, then their address
/// at offset 0 and their length, 5, at offset 8 of a 16-byte pair.
#[test]
fn a_string_literal_is_data_and_a_length() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], UNIT);
    let mut b = BodyBuf::new();
    let s = b.bind("s");
    let lit = b.e(Expr::Lit(Lit::Str));
    with alloc = blaze_own::testing::heap().alloc() {
        b.strs.0.push((lit, "hello"));
    }
    let root = b.block(&[Stmt::Let { pat: s, ty: None, init: Some(lit), else_: None }], None);
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(built.func.view());
    assert!(text.contains("bytes \"68656c6c6f\""), "{text}");
    assert!(text.contains("data_addr"), "{text}");
    assert!(text.lines().any(|l| l.contains("iconst") && l.ends_with(" 5")), "{text}");
}

/// lib.rs, "Statics": `static mut N: u32` (item 20) and `#[thread_local] static T: u32`
/// (item 21); `fn main() -> u32 { N = N + T; N }` reaches N by `data_addr` of a `Static`
/// reference and T by `tls_addr` of a `Tls` one, each listed once in `Built`.
#[test]
fn a_static_and_a_thread_local_are_places() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], U32);
    w.func(20, "N", &[], U32);
    w.func(21, "T", &[], U32);
    with alloc = blaze_own::testing::heap().alloc() {
        w.statics.0.push((ItemKey(20), StaticItem { thread_local: false, mutable: true, extern_weak: false }));
        w.statics.0.push((ItemKey(21), StaticItem { thread_local: true, mutable: false, extern_weak: false }));
    }
    let mut b = BodyBuf::new();
    let n_path = b.path("N");
    let n_lhs = b.e(Expr::Path(n_path));
    let n_path = b.path("N");
    let n_read = b.e(Expr::Path(n_path));
    let t_path = b.path("T");
    let t_read = b.e(Expr::Path(t_path));
    let sum = b.bin(BinOp::Add, n_read, t_read);
    let assign = b.e(Expr::Assign { lhs: n_lhs, rhs: sum });
    let n_path = b.path("N");
    let n_tail = b.e(Expr::Path(n_path));
    let root = b.block(&[Stmt::Expr { expr: assign, semi: true }], Some(n_tail));
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(built.func.view());
    assert!(text.contains("data_addr"), "{text}");
    assert!(text.contains("tls_addr"), "{text}");
    assert_eq!(built.statics.as_slice(), &[ItemKey(20)]);
    assert_eq!(built.thread_locals.as_slice(), &[ItemKey(21)]);
    // N is written once, through its address.
    assert_eq!(text.lines().filter(|l| l.contains("store")).count(), 1, "{text}");
}

/// The record of one allocation of `bytes`, aligned to `2^align`, with no relocation.
fn record(bytes: &[u8], align: u8) -> DataRecord<Global> {
    let mut record = DataRecord::literal(bytes, Global);
    let [root] = record.allocs.as_mut_slice() else { panic!("a literal has one allocation") };
    root.align = align;
    record
}

/// The same relocated function word is read directly and through a promoted borrow.
fn function_constant() -> (TestWorld, Instance, impl Fn() -> DataRecord<Global>) {
    use crate::data::{DataReloc, DataTarget};

    let mut w = TestWorld::new();
    let u32_ = w.ty(U32);
    let io = fixture_ok(w.types.intern_list(&[u32_]), "a list interns");
    let fn_ptr = PNode::FnPtr(io, blaze_typeck::FnPtrHeader::RUST);
    w.func(1, "main", &[], fn_ptr);
    w.func(40, "seven", &[], U32);
    w.func(41, "F", &[], fn_ptr);
    let key = crate::InstanceKey(blaze_ids::ContentId::of("test fn", b"seven"));
    let word = move || {
        let mut word = record(&[0; 8], 3);
        let [root] = word.allocs.as_mut_slice() else { panic!("a function pointer occupies one allocation") };
        root.relocs.push(DataReloc { offset: 0, target: DataTarget::Fn(key) });
        word
    };
    w.consts.push((ItemKey(41), Some(word())));
    let seven = Instance { item: ItemKey(40), args: List::EMPTY };
    with alloc = blaze_own::testing::heap().alloc() {
        w.const_fns.0.push((key, seven));
    }
    (w, seven, word)
}

/// lib.rs, "Consts": `const OK: u32 = 7` is a constant of its bytes; `fn main() -> u32 {
/// OK + 1 }` runs to 8. `const PAIR: (u8, u32) = (3, 9)`, laid out u32 first (repr(Rust)
/// orders by alignment: bytes 9 0 0 0 3 0 0 0), is a data row copied into a temporary;
/// `PAIR.0 as u32 + PAIR.1` is built from it. A const with no value is refused by name.
#[test]
fn consts_are_built_from_their_records() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], U32);
    w.func(30, "OK", &[], U32);
    w.consts.push((ItemKey(30), Some(record(&[7, 0, 0, 0], 2))));
    let mut b = BodyBuf::new();
    let ok = b.path("OK");
    let ok = b.e(Expr::Path(ok));
    let one_ = b.int(1, None);
    let root = b.bin(BinOp::Add, ok, one_);
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(one(&built, &[]), 8);

    let pair = w.tuple(&[U8, U32]);
    w.func(31, "PAIR", &[], pair);
    w.consts.push((ItemKey(31), Some(record(&[9, 0, 0, 0, 3, 0, 0, 0], 2))));
    let mut b = BodyBuf::new();
    let p0 = b.path("PAIR");
    let p0 = b.e(Expr::Path(p0));
    let x0 = b.tfield(p0, 0);
    let u32_ty = fixture_ok(b.types.intern(U32), "a type interns");
    let x0 = b.e(Expr::Cast { operand: x0, ty: u32_ty });
    let p1 = b.path("PAIR");
    let p1 = b.e(Expr::Path(p1));
    let x1 = b.tfield(p1, 1);
    let root = b.bin(BinOp::Add, x0, x1);
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(built.func.view());
    assert!(text.contains("bytes \"0900000003000000\""), "{text}");
    assert!(text.contains("data_addr"), "{text}");

    w.consts[0].1 = None;
    let mut b = BodyBuf::new();
    let ok = b.path("OK");
    let root = b.e(Expr::Path(ok));
    let refused = build(&w, &b, root).err().unwrap_or_default();
    assert!(refused.contains("const item 0x1e"), "{refused}");
}

#[test]
fn inline_struct_field_defaults_and_inferred_record_lower_exact_values() {
    let mut w = TestWorld::new();
    let u16_ = PNode::Uint(UintTy::U16);
    let opts_key = ItemKey(70);
    let port_default = ItemKey(71);
    let tls_default = ItemKey(72);

    w.func(1, "main", &[], U32);
    w.strukt(opts_key.0, "ConnectOpts", &[("host", U32), ("port", u16_), ("tls", PNode::Bool)]);
    w.func(port_default.0, "ConnectOpts::port::default", &[], u16_);
    w.func(tls_default.0, "ConnectOpts::tls::default", &[], PNode::Bool);
    w.consts.push((port_default, Some(record(&443u16.to_le_bytes(), 1))));
    w.consts.push((tls_default, Some(record(&[1u8], 0))));
    let mut defaults = Vec::new_in(Global);
    defaults.extend_from_slice(&[None, Some(port_default), Some(tls_default)]);
    w.field_defaults.push((opts_key, defaults));

    // Helper: `let o: ConnectOpts = <lit>; o.host + o.port as u32 + o.tls as u32`
    let build_and_eval = |make_lit: &dyn Fn(&mut BodyBuf) -> ExprId| -> u128 {
        let mut b = BodyBuf::new();
        b.blaze_edition = Some(blaze_typeck::BlazeEdition::Blaze2026_11);
        let opts_ty = fixture_ok(b.types.intern(PNode::Adt(opts_key, List::EMPTY)), "intern ConnectOpts");
        let o = b.bind("o");
        let lit = make_lit(&mut b);
        let let_o = Stmt::Let { pat: o, ty: Some(opts_ty), init: Some(lit), else_: None };

        let o_host = b.local(o);
        let host = b.field(o_host, "host");
        let o_port = b.local(o);
        let port = b.field(o_port, "port");
        let u32_ty = fixture_ok(b.types.intern(U32), "intern u32");
        let port_u32 = b.e(Expr::Cast { operand: port, ty: u32_ty });
        let o_tls = b.local(o);
        let tls = b.field(o_tls, "tls");
        let tls_u32 = b.e(Expr::Cast { operand: tls, ty: u32_ty });

        let sum1 = b.bin(BinOp::Add, host, port_u32);
        let sum2 = b.bin(BinOp::Add, sum1, tls_u32);
        let root = b.block(&[let_o], Some(sum2));
        let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
        one(&built, &[])
    };

    // 1. `ConnectOpts { host: 10 }` (no `..`) -> `10 + 443 + 1 = 454`
    let res_nominal = build_and_eval(&|b| {
        let path = b.path("ConnectOpts");
        let host = b.int(10, Some(IntSuffix::Uint(UintTy::U32)));
        let start = fixture_ok(len32(b.field_inits.0.len()), "fixture row fits u32");
        with alloc = blaze_own::testing::heap().alloc() {
            b.field_inits.0.push(FieldInit { name: Name::of("host"), expr: host });
        }
        b.e(Expr::Struct { path, fields: List { start, len: 1 }, base: blaze_typeck::StructBase::None })
    });
    assert_eq!(res_nominal, 454);

    // 2. `.{ host: 20 }` against expected `ConnectOpts` -> `20 + 443 + 1 = 464`
    let res_inferred = build_and_eval(&|b| {
        let host = b.int(20, Some(IntSuffix::Uint(UintTy::U32)));
        let start = fixture_ok(len32(b.field_inits.0.len()), "fixture row fits u32");
        with alloc = blaze_own::testing::heap().alloc() {
            b.field_inits.0.push(FieldInit { name: Name::of("host"), expr: host });
        }
        b.e(Expr::Record { fields: List { start, len: 1 }, base: blaze_typeck::StructBase::None })
    });
    assert_eq!(res_inferred, 464);

    // 3. `ConnectOpts { host: 30, port: 8443 }` (override `port`, auto-fill `tls = true`) -> `30 + 8443 + 1 = 8474`
    let res_override = build_and_eval(&|b| {
        let path = b.path("ConnectOpts");
        let host = b.int(30, Some(IntSuffix::Uint(UintTy::U32)));
        let port = b.int(8443, Some(IntSuffix::Uint(UintTy::U16)));
        let start = fixture_ok(len32(b.field_inits.0.len()), "fixture row fits u32");
        with alloc = blaze_own::testing::heap().alloc() {
            b.field_inits.0.push(FieldInit { name: Name::of("host"), expr: host });
            b.field_inits.0.push(FieldInit { name: Name::of("port"), expr: port });
        }
        b.e(Expr::Struct { path, fields: List { start, len: 2 }, base: blaze_typeck::StructBase::None })
    });
    assert_eq!(res_override, 8474);
}

/// lib.rs, "Fn pointers": `#[repr(C)] struct Answer { code: u32, value: u64 }` (16 bytes) and
/// `struct Table { write: extern "C" fn(*mut u8, u32, usize, usize) -> Answer }`; `fn main(table:
/// Table, host: *mut u8, n: usize) -> u32 { (table.write)(host, 1, 0, n).code }` is a
/// `call_indirect` of the C signature, its result two `i64`s stored at 0 and 8.
#[test]
fn a_c_fn_pointer_returns_16_bytes_in_two_registers() {
    let mut w = TestWorld::new();
    let u64_ = PNode::Uint(UintTy::U64);
    w.strukt(9, "Answer", &[("code", U32), ("value", u64_)]);
    with alloc = blaze_own::testing::heap().alloc() {
        w.reprs.0.push((ItemKey(9), ReprAttrs { c: true, ..ReprAttrs::RUST }));
    }
    let answer = PNode::Adt(ItemKey(9), List::EMPTY);
    let u8_ = w.ty(U8);
    let ptr = PNode::Ptr(Mutbl::Mut, u8_);
    let mut sig = Vec::new_in(Global);
    for n in [ptr, U32, USIZE, USIZE, answer] {
        sig.push(w.ty(n));
    }
    let list = fixture_ok(w.types.intern_list(&sig), "a list interns");
    let header = blaze_typeck::FnPtrHeader { abi: blaze_typeck::Abi::C, safety: blaze_typeck::Safety::Safe, c_variadic: false };
    let write = PNode::FnPtr(list, header);
    w.strukt(11, "Table", &[("write", write)]);
    let table = PNode::Adt(ItemKey(11), List::EMPTY);
    w.func(1, "main", &[table, ptr, USIZE], U32);
    let mut b = BodyBuf::new();
    let t = b.bind("table");
    let h = b.bind("host");
    let n = b.bind("n");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.extend_from_slice(&[t, h, n]);
    }
    let t_e = b.local(t);
    let f = b.field(t_e, "write");
    let callee = b.e(Expr::Paren(f));
    let h_e = b.local(h);
    let one_ = b.int(1, None);
    let zero = b.int(0, None);
    let n_e = b.local(n);
    let args = b.exprs_list(&[h_e, one_, zero, n_e]);
    let call = b.e(Expr::Call { callee, args });
    let root = b.field(call, "code");
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(built.func.view());
    assert!(text.contains("call_indirect"), "{text}");
    assert!(has_call_sig(&built, &[Ty::PTR, Ty::I32, Ty::I64, Ty::I64], &[Ty::I64, Ty::I64]), "{text}");
    assert_eq!(text.lines().filter(|l| l.contains("project")).count(), 2, "{text}");
}

/// Regression for Bug 1: a C-variadic `extern "C" fn(i32, ...) -> i32` pointer call reads its
/// signature list from `self.ground.view()`, not `self.types` (`walk.rs` `call`). When `ground`
/// already holds more lists than the body's `checked.types`, reading `self.types.list(sig_list)`
/// previously failed with `"a fn pointer past the record's types"`.
#[test]
fn a_c_variadic_fn_pointer_reads_signature_from_ground_table() {
    let mut w = TestWorld::new();
    let i32_ = w.ty(I32);
    let sig = fixture_ok(w.types.intern_list(&[i32_, i32_]), "a list interns");
    let header = blaze_typeck::FnPtrHeader { abi: blaze_typeck::Abi::C, safety: blaze_typeck::Safety::Unsafe, c_variadic: true };
    let fp_node = PNode::FnPtr(sig, header);
    w.func(1, "main", &[fp_node, I32], I32);

    let mut b = BodyBuf::new();
    let fp = b.bind("fp");
    let x = b.bind("x");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.extend_from_slice(&[fp, x]);
    }
    let fp_e = b.local(fp);
    let x_e = b.local(x);
    let extra = b.int(42, Some(IntSuffix::Int(IntTy::I32)));
    let args = b.exprs_list(&[x_e, extra]);
    let root = b.e(Expr::Call { callee: fp_e, args });

    // Pre-populate `ground` with extra lists so the grounded `FnPtr`'s `sig_list` offset is
    // strictly past `checked.types.lists.len()`.
    let mut ground = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let g_i32 = fixture_ok(ground.intern(I32), "intern i32");
    for n in 1..=16usize {
        let mut dummy: Vec<PTy, Global> = Vec::new_in(Global);
        dummy.resize(n, g_i32);
        if let Err(err) = ground.intern_list(&dummy) {
            panic!("intern dummy list: {err:?}");
        }
    }

    let built = build_instance(&w, &b, MAIN, root, &[], &mut ground).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(built.func.view());
    assert!(text.contains("call_indirect"), "{text}");
    assert!(text.contains("variadic"), "{text}");
    assert!(has_call_sig(&built, &[Ty::I32], &[Ty::I32]), "{text}");
}

/// lib.rs, "Fn pointers": `fn id(x: u32) -> u32` reified, `let f: fn(u32) -> u32 = id; f(5)`:
/// `func_addr` of id's reference, then a `call_indirect` of the Rust signature.
#[test]
fn a_fn_item_reified_is_called_through_its_address() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], U32);
    w.func(3, "id", &[U32], U32);
    let mut b = BodyBuf::new();
    let u32_ty = fixture_ok(b.types.intern(U32), "a type interns");
    let fl = fixture_ok(b.types.intern_list(&[u32_ty, u32_ty]), "a list interns");
    let fn_ty = fixture_ok(b.types.intern(PNode::FnPtr(fl, blaze_typeck::FnPtrHeader::RUST)), "a type interns");
    let f = b.bind("f");
    let id_path = b.path("id");
    let id = b.e(Expr::Path(id_path));
    let f_e = b.local(f);
    let five = b.int(5, None);
    let args = b.exprs_list(&[five]);
    let call = b.e(Expr::Call { callee: f_e, args });
    let root = b.block(&[Stmt::Let { pat: f, ty: Some(fn_ty), init: Some(id), else_: None }], Some(call));
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(built.func.view());
    assert!(text.contains("func_addr"), "{text}");
    assert!(text.contains("call_indirect"), "{text}");
    assert!(has_call_sig(&built, &[Ty::I32], &[Ty::I32]), "{text}");
    // Run for real: `fn id(x: u32) -> u32 { x }` placed first, then main through the pointer.
    let mut callee = BodyBuf::new();
    let x = callee.bind("x");
    with alloc = blaze_own::testing::heap().alloc() {
        callee.params.0.push(x);
    }
    let x_e = callee.local(x);
    let root = callee.block(&[], Some(x_e));
    let mut g = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let id = build_instance(&w, &callee, ItemKey(3), root, &[], &mut g).unwrap_or_else(|e| panic!("{e}"));
    #[cfg(target_arch = "aarch64")]
    assert_eq!(Cast::<u64, u32>::truncate(run_native(&[(ItemKey(3), &id), (MAIN, &built)])), 5);
}

/// `extern "rust-call" fn f(a: u32, t: (u32, u32, (u32, u32))) -> u32 { t.2.1 * 1000 + t.1 *
/// 100 + t.0 * 10 + a }`, `extern "rust-call" fn g(a: u32, t: ()) -> u32 { a }`, and `main` =
/// `f(1, (2, 3, (4, 5))) + g(7, ()) * 10000`: 75321.
///
/// The rule: core's library/core/src/ops/function.rs declares `extern "rust-call" fn
/// call_once(self, args: Args) -> Self::Output`; the convention of "rust-call" is the
/// compiler's own (not a stable ABI), and blaze's (codegen.md, "Closures and the Fn traits")
/// passes the last tuple's fields as separate parameters after the others, so a call through
/// `Fn*` (its arguments written apart) and a call with the tuple written whole agree. Both the
/// callee and the caller spread: `f`'s own signature is five registers (the inner pair by
/// address), `g`'s one (the empty tuple is nothing).
#[test]
fn a_rust_call_fn_takes_its_tuples_fields_as_parameters() {
    let mut w = TestWorld::new();
    let inner = w.tuple(&[U32, U32]);
    let t = w.tuple(&[U32, U32, inner]);
    let unit = w.tuple(&[]);
    w.func(1, "main", &[], U32);
    w.func(3, "f", &[U32, t], U32);
    w.func(4, "g", &[U32, unit], U32);
    with alloc = blaze_own::testing::heap().alloc() {
        w.rust_call.0.extend_from_iter([ItemKey(3), ItemKey(4)]);
    }
    let mut f = BodyBuf::new();
    let a = f.bind("a");
    let tp = f.bind("t");
    with alloc = blaze_own::testing::heap().alloc() {
        f.params.0.extend_from_iter([a, tp]);
    }
    let term = |f: &mut BodyBuf, path: &[u32], scale: u128| {
        let mut x = f.local(tp);
        for &i in path {
            x = f.tfield(x, i);
        }
        let k = f.int(scale, None);
        f.bin(BinOp::Mul, x, k)
    };
    let t21 = term(&mut f, &[2, 1], 1000);
    let t1 = term(&mut f, &[1], 100);
    let t0 = term(&mut f, &[0], 10);
    let a_e = f.local(a);
    let s = f.bin(BinOp::Add, t21, t1);
    let s = f.bin(BinOp::Add, s, t0);
    let s = f.bin(BinOp::Add, s, a_e);
    let root = f.block(&[], Some(s));
    let mut ground = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let fb = build_instance(&w, &f, ItemKey(3), root, &[], &mut ground).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(fb.func.view());
    assert_eq!(own_sig(&fb), (vec_of(&[Ty::I32, Ty::I32, Ty::I32, Ty::PTR]), vec_of(&[Ty::I32])), "{text}");

    let mut g = BodyBuf::new();
    let a = g.bind("a");
    let up = g.bind("t");
    with alloc = blaze_own::testing::heap().alloc() {
        g.params.0.extend_from_iter([a, up]);
    }
    let a_e = g.local(a);
    let root = g.block(&[], Some(a_e));
    let gb = build_instance(&w, &g, ItemKey(4), root, &[], &mut ground).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(gb.func.view());
    assert_eq!(own_sig(&gb), (vec_of(&[Ty::I32]), vec_of(&[Ty::I32])), "{text}");

    let mut b = BodyBuf::new();
    let n: [ExprId; 5] = core::array::from_fn(|i| b.int(Cast::<usize, u128>::widen(i) + 1, None));
    let inner_e = b.tuple(&[n[3], n[4]]);
    let tuple_e = b.tuple(&[n[1], n[2], inner_e]);
    let call_f = b.call("f", &[n[0], tuple_e]);
    let seven = b.int(7, None);
    let unit_e = b.tuple(&[]);
    let call_g = b.call("g", &[seven, unit_e]);
    let k = b.int(10000, None);
    let scaled = b.bin(BinOp::Mul, call_g, k);
    let sum = b.bin(BinOp::Add, call_f, scaled);
    let root = b.block(&[], Some(sum));
    let main = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(main.func.view());
    assert!(has_call_sig(&main, &[Ty::I32, Ty::I32, Ty::I32, Ty::PTR], &[Ty::I32]), "the caller spreads too\n{text}");
    #[cfg(target_arch = "aarch64")]
    assert_eq!(Cast::<u64, u32>::truncate(run_native(&[(ItemKey(3), &fb), (ItemKey(4), &gb), (MAIN, &main)])), 75321, "{text}");
}

/// Emits each built fn (`Via::Address`), maps it, and calls the last: a native run on this
/// machine. `fns` lists callees before their callers; a call names its callee by item (a
/// trait method's instance stands for its one impl here, as placement resolves it).
#[cfg(target_arch = "aarch64")]
fn run_native(fns: &[(ItemKey, &Built<Global>)]) -> u64 {
    let mut all = Vec::new_in(Global);
    all.extend(fns.iter().map(|&(k, b)| (k, None, b)));
    run_native_with(&[], &all)
}

/// `run_native` with host functions (`extern "C"` fns of this test binary, by item) and fns
/// named by instance: an entry with arguments is the callee only of a reference at exactly
/// those arguments (one ground table for all), one with `None` of any.
#[cfg(target_arch = "aarch64")]
fn run_native_with(host: &[(ItemKey, u64)], fns: &[(ItemKey, Option<List>, &Built<Global>)]) -> u64 {
    run_native_vt(host, fns, None)
}

/// What the native run needs to place the vtables a built fn names (`Built::vtables`): the
/// trait facts, the impl fn of each (trait method, concrete type), and each concrete type's
/// size, alignment and drop glue (a placed fn's item). Tables are placed once, as the program's
/// placement does, their method words the placed impl fns' entries.
#[cfg(target_arch = "aarch64")]
struct Tables<'a> {
    facts: &'a dyn Fn(ItemKey) -> Option<crate::vtable::ObjectTrait<'a>>,
    impls: &'a [(ItemKey, PTy, ItemKey)],
    sizes: &'a [(PTy, u64, u64, Option<ItemKey>)],
    ground: &'a mut PortableTys<'static>,
    placed: Vec<(crate::vtable::VtableRef, u64), Global>,
}

#[cfg(target_arch = "aarch64")]
impl Tables<'_> {
    /// The address of `want`'s table, placed (leaked) on first use; the tables of supertraits
    /// off the first chain first, by a stack.
    fn place(&mut self, want: crate::vtable::VtableRef, fn_addr: &dyn Fn(ItemKey, Option<List>) -> u64) -> u64 {
        use crate::vtable::{Shape, VtableTarget};
        let alloc = blaze_own::testing::heap().alloc();
        let facts = self.facts;
        let world = Fixture::missing(());
        let mut stack = Vec::new_in(Global);
        stack.push(want);
        while let Some(&t) = stack.last() {
            if self.placed.iter().any(|(r, _)| *r == t) {
                stack.pop();
                continue;
            }
            let shape = fixture_ok(Shape::of(t.principal, facts, alloc), "the test's trait facts");
            let Some(&(_, size, align, glue)) = self.sizes.iter().find(|s| s.0 == t.concrete) else {
                panic!("the concrete type's size in the test");
            };
            let args = fixture_ok(self.ground.view().list(t.args), "the table's arguments").to_vec();
            // Word 0: `drop_in_place::<T>`, the glue instance at the concrete type.
            let glue_args = fixture_ok(self.ground.intern_list(&[t.concrete]), "the glue's arguments");
            let drop = glue.map(|item| Instance { item, args: glue_args });
            assert!(t.slot_mask.is_none(), "trait object fixture requires a trait object table");
            let table = fixture_ok(
                crate::vtable::Vtable::build(&shape, t.concrete, &args, size, align, drop, None, self.ground, &world, alloc, Global),
                "the table",
            );
            let mut pushed_super = false;
            for &(_, to) in table.relocs.iter() {
                if let VtableTarget::Super(sup) = to {
                    if !self.placed.iter().any(|(r, _)| *r == sup) && !stack.contains(&sup) {
                        stack.push(sup);
                        pushed_super = true;
                    }
                }
            }
            if pushed_super {
                continue;
            }
            let words: alloc::vec::Vec<u64> = table.bytes.chunks(8)
                .map(|c| u64::from_le_bytes(fixture_ok(c.try_into(), "a word")))
                .collect();
            let words: &'static mut [u64] = alloc::vec::Vec::leak(words);
            for &(offset, to) in table.relocs.iter() {
                words[idx(offset) / 8] = match to {
                    VtableTarget::Fn(i) if Some(i.item) == glue => fn_addr(i.item, Some(i.args)),
                    VtableTarget::Fn(i) | VtableTarget::ByValueShim(i) => {
                        let &(_, _, f) = self
                            .impls
                            .iter()
                            .find(|&&(m, c, _)| m == i.item && c == t.concrete)
                            .unwrap_or_else(|| panic!("no impl fn of {:?} for the table's type in the test", i.item));
                        fn_addr(f, None)
                    }
                    VtableTarget::Super(sup) => {
                        let Some((_, address)) = self.placed.iter().find(|(r, _)| *r == sup) else {
                            panic!("placed above");
                        };
                        *address
                    }
                };
            }
            self.placed.push((t, Cast::<usize, u64>::widen(words.as_ptr().expose_provenance())));
            stack.pop();
        }
        let Some((_, address)) = self.placed.iter().find(|(r, _)| *r == want) else {
            panic!("placed");
        };
        *address
    }
}

#[cfg(target_arch = "aarch64")]
type PlacedFns<A> = blaze_own::Vec<(ItemKey, Option<List>, blaze_launch_rt::exec::Executable), A>;

/// [`run_native_with`], placing the vtables each fn names from `tables`.
#[cfg(target_arch = "aarch64")]
#[expect(unsafe_code, reason = "invoke the mapped no-argument entry with its integer return ABI")]
fn run_native_vt(host: &[(ItemKey, u64)], fns: &[(ItemKey, Option<List>, &Built<Global>)], tables: Option<&mut Tables<'_>>) -> u64 {
    let placed = place_native_vt(host, fns, tables, Global);
    let Some((_, _, entry)) = placed.last() else {
        panic!("one fn to run");
    };
    // SAFETY: the entry is an emitted function of no parameters returning one integer in x0;
    // every callee it names is mapped and held in `placed` until it returns.
    let f: extern "C" fn() -> u64 = unsafe { entry.as_fn() };
    f()
}

/// Emits and maps each built fn without calling it yet (so callers that `fork()` before calling
/// the entry perform zero heap allocations in the child).
#[cfg(target_arch = "aarch64")]
fn place_native_with<A: core::alloc::Allocator + Copy>(host: &[(ItemKey, u64)], fns: &[(ItemKey, Option<List>, &Built<A>)], alloc: A) -> PlacedFns<A> {
    place_native_vt(host, fns, None, alloc)
}

#[cfg(target_arch = "aarch64")]
fn place_native_vt<A: core::alloc::Allocator + Copy>(
    host: &[(ItemKey, u64)],
    fns: &[(ItemKey, Option<List>, &Built<A>)],
    mut tables: Option<&mut Tables<'_>>,
    alloc: A,
) -> PlacedFns<A> {
    use blaze_emit::RelocTo;
    use blaze_launch_rt::exec::Executable;
    let mut placed: PlacedFns<A> = PlacedFns::new_in(alloc);
    for &(key, key_args, built) in fns {
        let mut vias = Vec::new_in(alloc);
        vias.resize(built.refs.len(), blaze_emit::Via::Address);
        let mut code = blaze_emit::Code::new_in(alloc);
        let os = if cfg!(target_os = "macos") { blaze_emit::Os::MacOs } else { blaze_emit::Os::Linux };
        let isa = blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, lse: true, os };
        blaze_emit::emit(built.func.verified(), &vias, isa, &mut code).unwrap_or_else(|e| panic!("{e}"));
        let mut table_at: Vec<(u32, u64), A> = Vec::new_in(alloc);
        for r in code.relocs.iter() {
            if let RelocTo::Vtable(p) = r.to {
                let fn_addr = |item: ItemKey, args: Option<List>| -> u64 {
                    placed
                        .iter()
                        .find(|(k, a, _)| *k == item && (args.is_none() || *a == args))
                        .unwrap_or_else(|| panic!("{item:?} at {args:?} is not placed before the table naming it"))
                        .2
                        .code_address()
                };
                let Some(t) = tables.as_deref_mut() else {
                    panic!("a fn names a vtable and the run was given no tables");
                };
                table_at.push((p, t.place(built.vtables[idx(p)], &fn_addr)));
            }
        }
        let callee = |place: u32| -> u64 {
            let Instance { item, args } = built.refs[idx(place)];
            if let Some(&(_, at)) = host.iter().find(|(k, _)| *k == item) {
                return at;
            }
            let (_, _, exec) = placed
                .iter()
                .find(|(k, a, _)| *k == item && a.map_or(true, |a| a == args))
                .unwrap_or_else(|| panic!("callee {item:?} at {args:?} is not placed before its caller"));
            exec.code_address()
        };
        let mapping = Executable::written(code.bytes.len(), 0, |out, _| {
            let base = Cast::<usize, u64>::widen(out.as_ptr().expose_provenance());
            out.copy_from_slice(&code.bytes);
            for f in code.fixups.iter() {
                let at = idx(f.at);
                out[at..at + 8].copy_from_slice(&callee(f.place).to_le_bytes());
            }
            for r in code.relocs.iter() {
                let to = match r.to {
                    RelocTo::Code(off) => base + u64::from(off),
                    RelocTo::Func(p) => callee(p),
                    RelocTo::Vtable(p) => {
                        let Some((_, address)) = table_at.iter().find(|&&(q, _)| q == p) else {
                            panic!("the table placed above");
                        };
                        *address
                    }
                    RelocTo::Routine(routine) => wide::routine_at(routine),
                    RelocTo::Static(_) | RelocTo::SlotStub(_) | RelocTo::TlsDesc
                    | RelocTo::TlsGetter | RelocTo::TlsIndex(_) => panic!("the native run places no {:?}", r.to),
                };
                let at = idx(r.at);
                out[at..at + 8].copy_from_slice(&to.wrapping_add_signed(r.addend).to_le_bytes());
            }
        });
        let exec = fixture_ok(mapping, "the code maps");
        placed.push((key, key_args, exec));
    }
    placed
}

/// lib.rs, "Adjustments": `&[u8; 3]` to `&[u8]` (s1-layout's `let wide: &[u8] = &bytes;`), and
/// its `&mut` and raw-pointer forms, each the pair of the array's own address (never a copy)
/// and 3:
/// ```text
/// fn main() -> usize {
///     let mut a: [u8; 3] = [7, 2, 3];
///     let s: &mut [u8] = &mut a; let t: (*mut u8, usize) = transmute(s); *t.0 = 9;
///     let r: *const [u8] = &a;   let u: (*const u8, usize) = transmute(r);
///     let w: &[u8] = &a;         let v: (*const u8, usize) = transmute(w);
///     (*v.0 as usize) * 10000 + t.1 * 100 + u.1 * 10 + v.1      // 90333
/// }
/// ```
#[test]
fn an_array_reference_unsizes_to_a_slice_pair() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], USIZE);
    w.bounds_fn();
    w.generic_func(6, "transmute", 2, &[PNode::Param(0)], PNode::Param(1));
    with alloc = blaze_own::testing::heap().alloc() {
        w.intrinsics.0.push((ItemKey(6), Intrinsic::Table(crate::intrinsics::Which::Transmute)));
    }
    let mut b = BodyBuf::new();
    let u8_ty = fixture_ok(b.types.intern(U8), "a type interns");
    let usize_ty = fixture_ok(b.types.intern(USIZE), "a type interns");
    let arr_ty = fixture_ok(b.types.array_n(u8_ty, 3), "a type interns");
    let slice = fixture_ok(b.types.intern(PNode::Slice(u8_ty)), "a type interns");
    let mut_slice = fixture_ok(b.types.intern(PNode::Ref(Mutbl::Mut, slice)), "a type interns");
    let raw_slice = fixture_ok(b.types.intern(PNode::Ptr(Mutbl::Not, slice)), "a type interns");
    let ref_slice = fixture_ok(b.types.intern(PNode::Ref(Mutbl::Not, slice)), "a type interns");
    let pair = |b: &mut BodyBuf, m: Mutbl| {
        let p = fixture_ok(b.types.intern(PNode::Ptr(m, u8_ty)), "a type interns");
        let l = fixture_ok(b.types.intern_list(&[p, usize_ty]), "a list interns");
        fixture_ok(b.types.intern(PNode::Tuple(l)), "a type interns")
    };
    let mut_pair = pair(&mut b, Mutbl::Mut);
    let const_pair = pair(&mut b, Mutbl::Not);
    let (a, s, t, r, u, sw, v) = (b.bind("a"), b.bind("s"), b.bind("t"), b.bind("r"), b.bind("u"), b.bind("w"), b.bind("v"));
    let e7 = b.int(7, None);
    let e2 = b.int(2, None);
    let e3 = b.int(3, None);
    let arr = b.array(&[e7, e2, e3]);
    let a_e = b.local(a);
    let s_init = b.e(Expr::Ref { mutbl: Mutbl::Mut, operand: a_e });
    let s_e = b.local(s);
    let t_init = b.call("transmute", &[s_e]);
    let t_e = b.local(t);
    let t0 = b.tfield(t_e, 0);
    let star = b.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand: t0 });
    let nine = b.int(9, None);
    let write = b.e(Expr::Assign { lhs: star, rhs: nine });
    let a_e = b.local(a);
    let r_init = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: a_e });
    let r_e = b.local(r);
    let u_init = b.call("transmute", &[r_e]);
    let a_e = b.local(a);
    let w_init = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: a_e });
    let w_e = b.local(sw);
    let v_init = b.call("transmute", &[w_e]);
    let v_e = b.local(v);
    let v0 = b.tfield(v_e, 0);
    let first = b.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand: v0 });
    let first = b.e(Expr::Cast { operand: first, ty: usize_ty });
    let k = b.int(10000, None);
    let x = b.bin(BinOp::Mul, first, k);
    let t_e = b.local(t);
    let t1 = b.tfield(t_e, 1);
    let k = b.int(100, None);
    let y = b.bin(BinOp::Mul, t1, k);
    let u_e = b.local(u);
    let u1 = b.tfield(u_e, 1);
    let k = b.int(10, None);
    let z = b.bin(BinOp::Mul, u1, k);
    let v_e = b.local(v);
    let v1 = b.tfield(v_e, 1);
    let sum = b.bin(BinOp::Add, x, y);
    let sum = b.bin(BinOp::Add, sum, z);
    let sum = b.bin(BinOp::Add, sum, v1);
    let root = b.block(
        &[
            Stmt::Let { pat: a, ty: Some(arr_ty), init: Some(arr), else_: None },
            Stmt::Let { pat: s, ty: Some(mut_slice), init: Some(s_init), else_: None },
            Stmt::Let { pat: t, ty: Some(mut_pair), init: Some(t_init), else_: None },
            Stmt::Expr { expr: write, semi: true },
            Stmt::Let { pat: r, ty: Some(raw_slice), init: Some(r_init), else_: None },
            Stmt::Let { pat: u, ty: Some(const_pair), init: Some(u_init), else_: None },
            Stmt::Let { pat: sw, ty: Some(ref_slice), init: Some(w_init), else_: None },
            Stmt::Let { pat: v, ty: Some(const_pair), init: Some(v_init), else_: None },
        ],
        Some(sum),
    );
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(built.func.view());
    // The LIR: no call (an unsizing is two stores), three lengths of 3 written beside the
    // address, each pair a 16-byte temporary of its own.
    assert!(!text.contains("call"), "{text}");
    assert_eq!(text.lines().filter(|l| l.contains("iconst") && l.ends_with(" 3")).count(), 4, "{text}");
    // Native only: the evaluator stores no pointer in memory.
    #[cfg(target_arch = "aarch64")]
    assert_eq!(run_native(&[(MAIN, &built)]), 90333);
}

/// lib.rs, "Adjustments": overloaded dereferences through `impl Deref for Wrap { type Target
/// = Foo; }`, whose `deref` is `fn wrap_deref(w: &Wrap) -> &Foo { &w.inner }`:
/// ```text
/// fn main() -> u32 {
///     let w = Wrap { inner: Foo { n: 40 } };
///     let r: &Foo = &w;          // deref, deref (overloaded), borrow: a reborrow of the call
///     r.n + (*w).n + w.n + 2     // `*w` overloaded as a place; `w.n` an autoderef of the base
/// }
/// ```
/// Each overloaded step calls `deref` with `&w` borrowed in place: three calls, 122.
#[test]
fn an_overloaded_deref_calls_deref_with_the_place() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], U32);
    w.strukt(10, "Foo", &[("n", U32)]);
    let foo = PNode::Adt(ItemKey(10), List::EMPTY);
    w.strukt(11, "Wrap", &[("inner", foo)]);
    let wrap = PNode::Adt(ItemKey(11), List::EMPTY);
    let r_wrap = w.ref_(Mutbl::Not, wrap);
    let r_foo = w.ref_(Mutbl::Not, foo);
    w.func(12, "wrap_deref", &[r_wrap], r_foo);
    w.deref_impl(wrap, foo, ItemKey(12));

    let mut callee = BodyBuf::new();
    let p = callee.bind("w");
    with alloc = blaze_own::testing::heap().alloc() {
        callee.params.0.push(p);
    }
    let p_e = callee.local(p);
    let inner = callee.field(p_e, "inner");
    let r = callee.e(Expr::Ref { mutbl: Mutbl::Not, operand: inner });
    let root = callee.block(&[], Some(r));
    let mut g = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let deref = build_instance(&w, &callee, ItemKey(12), root, &[], &mut g).unwrap_or_else(|e| panic!("{e}"));

    let mut b = BodyBuf::new();
    let foo_ty = fixture_ok(b.types.intern(foo), "a type interns");
    let ref_foo = fixture_ok(b.types.intern(PNode::Ref(Mutbl::Not, foo_ty)), "a type interns");
    let wv = b.bind("w");
    let rv = b.bind("r");
    let forty = b.int(40, None);
    let foo_path = b.path("Foo");
    let start = fixture_ok(len32(b.field_inits.0.len()), "fixture row fits u32");
    with alloc = blaze_own::testing::heap().alloc() {
        b.field_inits.0.push(FieldInit { name: Name::of("n"), expr: forty });
    }
    let foo_lit = b.e(Expr::Struct { path: foo_path, fields: List { start, len: 1 }, base: blaze_typeck::StructBase::None });
    let wrap_path = b.path("Wrap");
    let start = fixture_ok(len32(b.field_inits.0.len()), "fixture row fits u32");
    with alloc = blaze_own::testing::heap().alloc() {
        b.field_inits.0.push(FieldInit { name: Name::of("inner"), expr: foo_lit });
    }
    let wrap_lit = b.e(Expr::Struct { path: wrap_path, fields: List { start, len: 1 }, base: blaze_typeck::StructBase::None });
    let w_e = b.local(wv);
    let r_init = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: w_e });
    let r_e = b.local(rv);
    let rn = b.field(r_e, "n");
    let w_e = b.local(wv);
    let star = b.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand: w_e });
    let paren = b.e(Expr::Paren(star));
    let sn = b.field(paren, "n");
    let w_e = b.local(wv);
    let wn = b.field(w_e, "n");
    let two = b.int(2, None);
    let sum = b.bin(BinOp::Add, rn, sn);
    let sum = b.bin(BinOp::Add, sum, wn);
    let sum = b.bin(BinOp::Add, sum, two);
    let root = b.block(
        &[
            Stmt::Let { pat: wv, ty: None, init: Some(wrap_lit), else_: None },
            Stmt::Let { pat: rv, ty: Some(ref_foo), init: Some(r_init), else_: None },
        ],
        Some(sum),
    );
    let mut g = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let built = build_instance(&w, &b, MAIN, root, &[], &mut g).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(built.func.view());
    // The LIR: one reference, to `deref` at `[Wrap]`, called three times with a pointer.
    assert_eq!(built.refs.len(), 1, "{text}");
    assert_eq!(built.refs[0].item, ItemKey(12));
    assert_eq!(text.lines().filter(|l| l.contains(" call ")).count(), 3, "{text}");
    assert!(has_call_sig(&built, &[Ty::PTR], &[Ty::PTR]), "{text}");
    #[cfg(target_arch = "aarch64")]
    assert_eq!(Cast::<u64, u32>::truncate(run_native(&[(ItemKey(12), &deref), (MAIN, &built)])), 122);
}

/// lib.rs, "Adjustments": a `&mut` borrow through a dereference the check recorded as
/// `Deref::deref` is refused by name, never built through a shared reference.
#[test]
fn a_mut_borrow_through_deref_not_deref_mut_is_refused() {
    let mut w = TestWorld::new();
    w.strukt(10, "Foo", &[("n", U32)]);
    let foo = PNode::Adt(ItemKey(10), List::EMPTY);
    w.strukt(11, "Wrap", &[("inner", foo)]);
    let wrap = PNode::Adt(ItemKey(11), List::EMPTY);
    let r_wrap = w.ref_(Mutbl::Not, wrap);
    let r_foo = w.ref_(Mutbl::Not, foo);
    w.func(12, "wrap_deref", &[r_wrap], r_foo);
    w.deref_impl(wrap, foo, ItemKey(12));
    // `fn main(m: &mut Wrap) { let f: &mut Foo = m; }`
    let m_wrap = w.ref_(Mutbl::Mut, wrap);
    w.func(1, "main", &[m_wrap], UNIT);
    let mut b = BodyBuf::new();
    let foo_ty = fixture_ok(b.types.intern(foo), "a type interns");
    let mut_foo = fixture_ok(b.types.intern(PNode::Ref(Mutbl::Mut, foo_ty)), "a type interns");
    let m = b.bind("m");
    let f = b.bind("f");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.push(m);
    }
    let m_e = b.local(m);
    let root = b.block(&[Stmt::Let { pat: f, ty: Some(mut_foo), init: Some(m_e), else_: None }], None);
    let Err(error) = build(&w, &b, root) else {
        panic!("the build refuses");
    };
    assert!(error.contains("`DerefMut::deref_mut`"), "{error}");
}

/// Rung 7a's shape, run: four locals whose types need drop, one of them a struct holding a `G`,
/// one moved into another local. `let a = G{1}; let b = B { n: 7, g: G{2} }; let c = G{3};
/// let d = G{4}; let e = d;` drops e (4), c (3), b's g (2), a (1), each once, in that order.
#[cfg(target_arch = "aarch64")]
#[test]
fn four_locals_drop_in_reverse_order_when_run() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], UNIT);
    let g = g_world(&mut w);
    w.strukt(80, "B", &[("n", I32), ("g", g)]);
    let bt = PNode::Adt(ItemKey(80), List::EMPTY);
    let mut b = BodyBuf::new();
    let (a, bb, c, d, e) = (b.bind("a"), b.bind("b"), b.bind("c"), b.bind("d"), b.bind("e"));
    let a_init = g_lit(&mut b, 1);
    let seven = b.int(7, None);
    let g2 = g_lit(&mut b, 2);
    let b_path = b.path("B");
    let start = fixture_ok(len32(b.field_inits.0.len()), "fixture row fits u32");
    with alloc = blaze_own::testing::heap().alloc() {
        b.field_inits.0.push(FieldInit { name: Name::of("n"), expr: seven });
        b.field_inits.0.push(FieldInit { name: Name::of("g"), expr: g2 });
    }
    let b_init = b.e(Expr::Struct { path: b_path, fields: List { start, len: 2 }, base: blaze_typeck::StructBase::None });
    let c_init = g_lit(&mut b, 3);
    let d_init = g_lit(&mut b, 4);
    let e_init = b.local(d);
    let root = b.block(
        &[
            Stmt::Let { pat: a, ty: None, init: Some(a_init), else_: None },
            Stmt::Let { pat: bb, ty: None, init: Some(b_init), else_: None },
            Stmt::Let { pat: c, ty: None, init: Some(c_init), else_: None },
            Stmt::Let { pat: d, ty: None, init: Some(d_init), else_: None },
            Stmt::Let { pat: e, ty: None, init: Some(e_init), else_: None },
        ],
        None,
    );
    let mut ground = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let main = build_instance(&w, &b, MAIN, root, &[], &mut ground).unwrap_or_else(|e| panic!("{e}"));

    let mut gb = BodyBuf::new();
    let p = gb.bind("to_drop");
    with alloc = blaze_own::testing::heap().alloc() {
        gb.params.0.push(p);
    }
    let groot = gb.block(&[], None);
    let view = gb.view(DROP_IN_PLACE, groot);
    let checked = fixture_ok(w.check(&view), "drop_in_place check");
    let Some(sig) = w.sig(DROP_IN_PLACE) else {
        panic!("a signature");
    };
    let mut glue = |t: PNode| -> (List, Built<Global>) {
        let ty = fixture_ok(ground.intern(t), "intern");
        let args = fixture_ok(ground.intern_list(&[ty]), "intern");
        let mut subst = Subst { args: &[ty], ground: &mut ground, scratch: blaze_own::testing::heap().alloc() };
        let built = crate::build_drop_glue(&view, &checked, &sig, &mut subst, &test_adts(&w, &gb), Global)
            .unwrap_or_else(|e| panic!("{e}"));
        (args, built)
    };
    let (g_args, g_glue) = glue(g);
    let (b_args, b_glue) = glue(bt);
    DROPPED.with(|d| d.borrow_mut().clear());
    run_native_with(
        &[(G_DROP, host_address::<extern "C" fn(*mut i32)>(host_g_drop))],
        &[(DROP_IN_PLACE, Some(g_args), &g_glue), (DROP_IN_PLACE, Some(b_args), &b_glue), (MAIN, None, &main)],
    );
    let seen = DROPPED.with(|d| d.borrow().clone());
    assert_eq!(seen.as_slice(), &[4, 3, 2, 1], "{}", blaze_lir::print(main.func.view()));
}

/// bstd's `match &self.cancel { Some(c) => .., None => .. }` on an enum that needs drop: the
/// match goes through the reference (the default binding mode is `ref`), `c` is the field's
/// address, nothing is moved or dropped by the match. With `enum O3 { N, S(G) }`:
/// `let a = S(G{5}); let b = N; let ra = &a;
///  (match ra { S(c) => c.x, N => 0 }) + match &b { S(c) => c.x + 100, N => 1000 }` is 1005,
/// and `a` alone is dropped, once, at the end (its glue sees `x == 5`).
#[test]
fn a_match_through_a_reference_binds_by_reference() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], I32);
    let g = g_world(&mut w);
    w.enum_(85, &[("N", CtorKind::Unit, &[]), ("S", CtorKind::Tuple, &[("0", g)])]);
    let o3 = PNode::Adt(ItemKey(85), List::EMPTY);
    let mut b = BodyBuf::new();
    let (a, bl, ra) = (b.bind("a"), b.bind("b"), b.bind("ra"));
    let g5 = g_lit(&mut b, 5);
    let a_init = b.call("S", &[g5]);
    let n_path = b.path("N");
    let b_init = b.e(Expr::Path(n_path));
    let a_e = b.local(a);
    let ra_init = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: a_e });
    // Each match: `S(c) => c.x + plus, N => none`.
    let arms = |b: &mut BodyBuf, plus: u128, none: u128| -> List {
        // A plain `c`: edition 2024 refuses `mut` where the default binding mode is `ref`.
        let c = b.pat(Pat::Bind { ann: BindAnn { by_ref: None, mutable: false }, name: Name::of("c"), sub: None, ty: None });
        let s_path = b.path("S");
        let elems = b.pats_list(&[c]);
        let ps = b.pat(Pat::TupleStruct { path: s_path, elems, rest: None });
        let pn_path = b.path("N");
        let pn = b.pat(Pat::Path(pn_path));
        let c_e = b.local(c);
        let cx = b.field(c_e, "x");
        let k = b.int(plus, None);
        let some = b.bin(BinOp::Add, cx, k);
        let none = b.int(none, None);
        let start = fixture_ok(len32(b.arms.0.len()), "fixture row fits u32");
        with alloc = blaze_own::testing::heap().alloc() {
            b.arms.0.push(Arm { pat: ps, guard: None, body: some });
            b.arms.0.push(Arm { pat: pn, guard: None, body: none });
        }
        List { start, len: 2 }
    };
    let first = arms(&mut b, 0, 0);
    let ra_e = b.local(ra);
    let m1 = b.e(Expr::Match { scrutinee: ra_e, arms: first });
    let second = arms(&mut b, 100, 1000);
    let b_e = b.local(bl);
    let rb = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: b_e });
    let m2 = b.e(Expr::Match { scrutinee: rb, arms: second });
    let sum = b.bin(BinOp::Add, m1, m2);
    let o3_ty = fixture_ok(b.types.intern(o3), "a type interns");
    let root = b.block(
        &[
            Stmt::Let { pat: a, ty: None, init: Some(a_init), else_: None },
            Stmt::Let { pat: bl, ty: Some(o3_ty), init: Some(b_init), else_: None },
            Stmt::Let { pat: ra, ty: None, init: Some(ra_init), else_: None },
        ],
        Some(sum),
    );
    let mut ground = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let main = build_instance(&w, &b, MAIN, root, &[], &mut ground).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(main.func.view());
    // Two drops, a's and b's (O3 needs drop as a type), and no others.
    let glue_calls: usize =
        main.refs.iter().enumerate().filter(|(_, r)| r.item == DROP_IN_PLACE).map(|(i, _)| calls_of(&main, i)).sum();
    assert_eq!(glue_calls, 2, "{text}");

    #[cfg(target_arch = "aarch64")]
    {
        let mut gb = BodyBuf::new();
        let p = gb.bind("to_drop");
        with alloc = blaze_own::testing::heap().alloc() {
            gb.params.0.push(p);
        }
        let groot = gb.block(&[], None);
        let view = gb.view(DROP_IN_PLACE, groot);
        let checked = fixture_ok(w.check(&view), "drop_in_place check");
        let Some(sig) = w.sig(DROP_IN_PLACE) else {
            panic!("a signature");
        };
        let mut glue = |t: PNode| -> (List, Built<Global>) {
            let ty = fixture_ok(ground.intern(t), "intern");
            let args = fixture_ok(ground.intern_list(&[ty]), "intern");
            let mut subst = Subst { args: &[ty], ground: &mut ground, scratch: blaze_own::testing::heap().alloc() };
            let built = crate::build_drop_glue(&view, &checked, &sig, &mut subst, &test_adts(&w, &gb), Global)
                .unwrap_or_else(|e| panic!("{e}"));
            (args, built)
        };
        let (g_args, g_glue) = glue(g);
        let (o_args, o_glue) = glue(o3);
        DROPPED.with(|d| d.borrow_mut().clear());
        let got = run_native_with(
            &[(G_DROP, host_address::<extern "C" fn(*mut i32)>(host_g_drop))],
            &[(DROP_IN_PLACE, Some(g_args), &g_glue), (DROP_IN_PLACE, Some(o_args), &o_glue), (MAIN, None, &main)],
        );
        assert_eq!(Cast::<u64, u32>::truncate(got), 1005, "{text}");
        let seen = DROPPED.with(|d| d.borrow().clone());
        assert_eq!(seen.as_slice(), &[5]);
    }
}

/// `struct M { g: G }` answered as `ManuallyDrop`: `let m = M { g: G { x: 1 } }; let k = G { x: 2 };`
/// drops `k` only. Without the answer, `m`'s glue is called too (the control).
#[test]
fn a_manually_drop_field_is_never_dropped() {
    let glue_calls = |lang: bool| {
        let mut w = TestWorld::new();
        w.func(1, "main", &[], UNIT);
        let g = g_world(&mut w);
        w.strukt(70, "M", &[("g", g)]);
        if lang {
            w.manually_drop = Some(ItemKey(70));
        }
        let mut b = BodyBuf::new();
        let (m, k) = (b.bind("m"), b.bind("k"));
        let g1 = g_lit(&mut b, 1);
        let m_path = b.path("M");
        let start = fixture_ok(len32(b.field_inits.0.len()), "fixture row fits u32");
        with alloc = blaze_own::testing::heap().alloc() {
            b.field_inits.0.push(FieldInit { name: Name::of("g"), expr: g1 });
        }
        let m_init = b.e(Expr::Struct { path: m_path, fields: List { start, len: 1 }, base: blaze_typeck::StructBase::None });
        let k_init = g_lit(&mut b, 2);
        let root = b.block(
            &[
                Stmt::Let { pat: m, ty: None, init: Some(m_init), else_: None },
                Stmt::Let { pat: k, ty: None, init: Some(k_init), else_: None },
            ],
            None,
        );
        let mut ground = PortableTys::new_in(blaze_own::testing::heap().alloc());
        let main = build_instance(&w, &b, MAIN, root, &[], &mut ground).unwrap_or_else(|e| panic!("{e}"));
        main.refs.iter().enumerate().filter(|(_, r)| r.item == DROP_IN_PLACE).map(|(i, _)| calls_of(&main, i)).sum::<usize>()
    };
    assert_eq!(glue_calls(true), 1, "k only");
    assert_eq!(glue_calls(false), 2, "the control: m and k");
}

#[cfg(target_arch = "aarch64")]
std::thread_local! {
    /// What the host `Drop` fns of `enum_glue_drops_the_live_variant` saw, in order.
    static DROPPED: core::cell::RefCell<Vec<i32, Global>> = core::cell::RefCell::new(Vec::new_in(Global));
}

/// `<G as Drop>::drop(&mut self)` on the host: logs `self.x` (G's only field, at offset 0).
#[cfg(target_arch = "aarch64")]
#[expect(unsafe_code, reason = "read the live G passed by drop glue")]
extern "C" fn host_g_drop(g: *mut i32) {
    // SAFETY: the emitted glue passes the address of a live `G`, whose `x: i32` is at 0.
    let x = unsafe { *g };
    DROPPED.with(|d| d.borrow_mut().push(x));
}

/// `<R as Drop>::drop(&mut self)` on the host: logs `*self.r` (R's only field, `&i32`).
#[cfg(target_arch = "aarch64")]
#[expect(unsafe_code, reason = "follow the live reference passed by drop glue")]
extern "C" fn host_r_drop(r: *mut *const i32) {
    // SAFETY: the emitted glue passes the address of a live `R`, whose `r: &i32` is at 0 and
    // points to a local of `main`, alive until `main` returns.
    let x = unsafe { **r };
    DROPPED.with(|d| d.borrow_mut().push(x + 1000));
}

/// Class M (hello-1116 stops-3-briefs.md): a union's bytes are copied whole, never field by
/// field. The Reference, "Unions": "Unions have no notion of an 'active field'. Instead, every
/// union access just interprets the storage as the type of the field used for the access", so a
/// copy may not read any field's tag: the bytes past the written field are uninitialised.
/// ```text
/// enum E { A(u64), B(u32) }   union U { a: u8, b: E }
/// fn main() -> u8 { let u = U { a: 7 }; let v = u; v.a }   // 7
/// ```
/// A copy that walked `b` switches on E's tag, read from bytes `U { a: 7 }` never wrote (the
/// run's trap in a built `MaybeUninit::<Later>::uninit`): it fails here with the evaluator's
/// refusal or the `unreachable` default. Prints "union copy: 7, no switch".
#[test]
fn a_union_copies_its_bytes_not_a_field() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], U8);
    w.enum_(40, &[("A", CtorKind::Tuple, &[("0", PNode::Uint(UintTy::U64))]), ("B", CtorKind::Tuple, &[("0", PNode::Uint(UintTy::U32))])]);
    let e = PNode::Adt(ItemKey(40), List::EMPTY);
    w.strukt(60, "U", &[("a", U8), ("b", e)]);
    let Some(union_def) = w.structs.0.last_mut() else { panic!("U") };
    union_def.kind = AdtKind::Union;
    let mut b = BodyBuf::new();
    let (u, v) = (b.bind("u"), b.bind("v"));
    let u_path = b.path("U");
    let seven = b.int(7, None);
    let start = fixture_ok(len32(b.field_inits.0.len()), "fixture row fits u32");
    with alloc = blaze_own::testing::heap().alloc() {
        b.field_inits.0.push(FieldInit { name: Name::of("a"), expr: seven });
    }
    let u_init = b.e(Expr::Struct { path: u_path, fields: List { start, len: 1 }, base: blaze_typeck::StructBase::None });
    let u_e = b.local(u);
    let v_e = b.local(v);
    let va = b.field(v_e, "a");
    let root = b.block(
        &[
            Stmt::Let { pat: u, ty: None, init: Some(u_init), else_: None },
            Stmt::Let { pat: v, ty: None, init: Some(u_e), else_: None },
        ],
        Some(va),
    );
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(built.func.view());
    assert!(!text.contains("switch") && !text.contains("unreachable"), "the copy switched on a tag:\n{text}");
    assert_eq!(one(&built, &[]), 7, "{text}");
    println!("union copy: 7, no switch");
}

/// lib.rs, "Drops": the glue of an enum drops its live variant's fields, in declaration order;
/// a variant with nothing to drop (and a niche's empty variant) drops nothing; a union drops no
/// field. With `G { x: i32 }` and `R { r: &i32 }` each with a host `Drop`:
/// ```text
/// enum E2 { A, B(G, i32, G), C(G) }   enum O { N, S(R) }   // O's `N` is R's null niche
/// union U { g: G, n: i32 }
/// fn main() {
///     let seven = 7;
///     let a = B(G { x: 1 }, 5, G { x: 2 }); let c = C(G { x: 3 }); let n = A;
///     let s = S(R { r: &seven }); let o = N;
///     let u = U { n: 4 };
/// }   // dropped in reverse: u (nothing), o (nothing), s (1007), n (nothing), c (3), a (1, 2)
/// ```
#[test]
fn enum_glue_drops_the_live_variant() {
    let mut w = TestWorld::new();
    w.func(1, "main", &[], UNIT);
    let g = g_world(&mut w);
    let r_i32 = w.ref_(Mutbl::Not, I32);
    w.strukt(55, "R", &[("r", r_i32)]);
    let r = PNode::Adt(ItemKey(55), List::EMPTY);
    with alloc = blaze_own::testing::heap().alloc() {
        w.drops.0.push((ItemKey(55), ItemKey(56)));
    }
    w.enum_(40, &[("A", CtorKind::Unit, &[]), ("B", CtorKind::Tuple, &[("0", g), ("1", I32), ("2", g)]), ("C", CtorKind::Tuple, &[("0", g)])]);
    w.enum_(50, &[("N", CtorKind::Unit, &[]), ("S", CtorKind::Tuple, &[("0", r)])]);
    w.strukt(60, "U", &[("g", g), ("n", I32)]);
    let Some(union_def) = w.structs.0.last_mut() else { panic!("U") };
    union_def.kind = AdtKind::Union;
    let e2 = PNode::Adt(ItemKey(40), List::EMPTY);
    let o = PNode::Adt(ItemKey(50), List::EMPTY);
    let u = PNode::Adt(ItemKey(60), List::EMPTY);

    let mut b = BodyBuf::new();
    let o_ty = fixture_ok(b.types.intern(o), "a type interns");
    let (seven, a, c, n, s, on, un) = (b.bind("seven"), b.bind("a"), b.bind("c"), b.bind("n"), b.bind("s"), b.bind("o"), b.bind("u"));
    let seven_lit = b.int(7, None);
    let g1 = g_lit(&mut b, 1);
    let five = b.int(5, None);
    let g2 = g_lit(&mut b, 2);
    let a_init = b.call("B", &[g1, five, g2]);
    let g3 = g_lit(&mut b, 3);
    let c_init = b.call("C", &[g3]);
    let a_path = b.path("A");
    let n_init = b.e(Expr::Path(a_path));
    let seven_e = b.local(seven);
    let r_ref = b.e(Expr::Ref { mutbl: Mutbl::Not, operand: seven_e });
    let r_path = b.path("R");
    let start = fixture_ok(len32(b.field_inits.0.len()), "fixture row fits u32");
    with alloc = blaze_own::testing::heap().alloc() {
        b.field_inits.0.push(FieldInit { name: Name::of("r"), expr: r_ref });
    }
    let r_lit = b.e(Expr::Struct { path: r_path, fields: List { start, len: 1 }, base: blaze_typeck::StructBase::None });
    let s_init = b.call("S", &[r_lit]);
    let n_path = b.path("N");
    let o_init = b.e(Expr::Path(n_path));
    let u_path = b.path("U");
    let four = b.int(4, None);
    let start = fixture_ok(len32(b.field_inits.0.len()), "fixture row fits u32");
    with alloc = blaze_own::testing::heap().alloc() {
        b.field_inits.0.push(FieldInit { name: Name::of("n"), expr: four });
    }
    let u_init = b.e(Expr::Struct { path: u_path, fields: List { start, len: 1 }, base: blaze_typeck::StructBase::None });
    let root = b.block(
        &[
            Stmt::Let { pat: seven, ty: None, init: Some(seven_lit), else_: None },
            Stmt::Let { pat: a, ty: None, init: Some(a_init), else_: None },
            Stmt::Let { pat: c, ty: None, init: Some(c_init), else_: None },
            Stmt::Let { pat: n, ty: None, init: Some(n_init), else_: None },
            Stmt::Let { pat: s, ty: None, init: Some(s_init), else_: None },
            Stmt::Let { pat: on, ty: Some(o_ty), init: Some(o_init), else_: None },
            Stmt::Let { pat: un, ty: None, init: Some(u_init), else_: None },
        ],
        None,
    );
    let mut ground = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let main = build_instance(&w, &b, MAIN, root, &[], &mut ground).unwrap_or_else(|e| panic!("{e}"));
    let text = blaze_lir::print(main.func.view());
    // a, c and s are dropped (their glue called); n, o and u are not: E2 and O need drop as
    // types, so n's and o's glue is called too, and drops nothing at run time.
    let glue_calls: usize =
        main.refs.iter().enumerate().filter(|(_, r)| r.item == DROP_IN_PLACE).map(|(i, _)| calls_of(&main, i)).sum();
    assert_eq!(glue_calls, 5, "{text}");

    // The glue of each type, its instance at that type, in the one ground table.
    let mut gb = BodyBuf::new();
    let p = gb.bind("to_drop");
    with alloc = blaze_own::testing::heap().alloc() {
        gb.params.0.push(p);
    }
    let groot = gb.block(&[], None);
    let view = gb.view(DROP_IN_PLACE, groot);
    let checked = fixture_ok(w.check(&view), "drop_in_place check");
    let Some(sig) = w.sig(DROP_IN_PLACE) else {
        panic!("a signature");
    };
    let mut glue = |t: PNode| -> (List, Built<Global>) {
        let ty = fixture_ok(ground.intern(t), "intern");
        let args = fixture_ok(ground.intern_list(&[ty]), "intern");
        let mut subst = Subst { args: &[ty], ground: &mut ground, scratch: blaze_own::testing::heap().alloc() };
        let built = crate::build_drop_glue(&view, &checked, &sig, &mut subst, &test_adts(&w, &gb), Global)
            .unwrap_or_else(|e| panic!("{e}"));
        emits(&built, &[]);
        (args, built)
    };
    let (g_args, g_glue) = glue(g);
    let (r_args, r_glue) = glue(r);
    let (e2_args, e2_glue) = glue(e2);
    let (o_args, o_glue) = glue(o);
    let (u_args, u_glue) = glue(u);
    // The LIR: E2's glue switches on the discriminant to B's two drops and C's one; U's glue
    // is empty.
    let e2_text = blaze_lir::print(e2_glue.func.view());
    assert!(e2_text.contains("switch"), "{e2_text}");
    assert_eq!(calls_of(&e2_glue, 0), 3, "{e2_text}");
    assert!(!blaze_lir::print(u_glue.func.view()).contains("call"));

    #[cfg(target_arch = "aarch64")]
    {
        let host = [(G_DROP, host_address::<extern "C" fn(*mut i32)>(host_g_drop)), (ItemKey(56), host_address::<extern "C" fn(*mut *const i32)>(host_r_drop))];
        DROPPED.with(|d| d.borrow_mut().clear());
        run_native_with(
            &host,
            &[
                (DROP_IN_PLACE, Some(g_args), &g_glue),
                (DROP_IN_PLACE, Some(r_args), &r_glue),
                (DROP_IN_PLACE, Some(e2_args), &e2_glue),
                (DROP_IN_PLACE, Some(o_args), &o_glue),
                (DROP_IN_PLACE, Some(u_args), &u_glue),
                (MAIN, None, &main),
            ],
        );
        let seen = DROPPED.with(|d| d.borrow().clone());
        assert_eq!(seen.as_slice(), &[1007, 3, 1, 2]);
    }
}

/// The world of the by-value match tests (codegen.md, "A `match` by value on an enum that
/// needs drop"): `G` (its host `Drop` logs `x`), `enum N { P(G), Q }` and
/// `enum E { A(G, G), B(G), C, W(N, G) }`; returns `G`, `N` and `E`.
fn match_world(w: &mut TestWorld) -> (PNode, PNode, PNode) {
    w.func(1, "main", &[], UNIT);
    let g = g_world(w);
    // (`enum_` keys variant `i` as the enum's key + 1 + i.)
    w.enum_(110, &[("P", CtorKind::Tuple, &[("0", g)]), ("Q", CtorKind::Unit, &[])]);
    let n = PNode::Adt(ItemKey(110), List::EMPTY);
    w.enum_(
        100,
        &[
            ("A", CtorKind::Tuple, &[("0", g), ("1", g)]),
            ("B", CtorKind::Tuple, &[("0", g)]),
            ("C", CtorKind::Unit, &[]),
            ("W", CtorKind::Tuple, &[("0", n), ("1", g)]),
        ],
    );
    (g, n, PNode::Adt(ItemKey(100), List::EMPTY))
}

/// The scrutinee's value: `A(G{1}, G{2})`, `B(G{3})`, `C` or `W(P(G{5}), G{6})`.
#[derive(Clone, Copy, Debug)]
enum Scrut {
    A,
    B,
    C,
    W,
}

/// The arms: `Each` is `A(a, _) | B(b) | C | W(_, g)`, each `=> {}`; `Whole` is
/// `A(_, b) | C | y`; `Wild` is `W(n, _) | _`; `Return` is `A(a, _) => return, _ => {}`;
/// `Deep` is `W(P(s), _) | _`; `Guard(t)` is `A(a, _) if 1 == 1 | _` (`t`), else with
/// `1 == 2`; `DeepGuard(t)` is `W(P(s), _)` guarded alike `| _`; `Or` is
/// `A(_, s) | B(s) => {}, _ => {}`, `OrGuard` the same with `if 1 == 1` on the first arm.
#[derive(Clone, Copy, Debug)]
enum Arms {
    Or,
    OrGuard(bool),
    Each,
    Whole,
    Wild,
    Return,
    Deep,
    Guard(bool),
    DeepGuard(bool),
}

/// `name(subs..)` as a pattern.
fn variant_pat(b: &mut BodyBuf, name: &str, subs: &[PatId]) -> PatId {
    let path = b.path(name);
    let elems = b.pats_list(subs);
    b.pat(Pat::TupleStruct { path, elems, rest: None })
}

fn scrut_value(b: &mut BodyBuf, s: Scrut) -> ExprId {
    match s {
        Scrut::A => {
            let (g1, g2) = (g_lit(b, 1), g_lit(b, 2));
            b.call("A", &[g1, g2])
        }
        Scrut::B => {
            let g3 = g_lit(b, 3);
            b.call("B", &[g3])
        }
        Scrut::C => {
            let path = b.path("C");
            b.e(Expr::Path(path))
        }
        Scrut::W => {
            let g5 = g_lit(b, 5);
            let p = b.call("P", &[g5]);
            let g6 = g_lit(b, 6);
            b.call("W", &[p, g6])
        }
    }
}

fn arm_list(b: &mut BodyBuf, arms: Arms) -> List {
    let mut list: Vec<Arm, Global> = Vec::new_in(Global);
    let mut push = |b: &mut BodyBuf, pat: PatId, ret: bool| {
        let body = if ret { b.e(Expr::Return { value: None }) } else { b.block(&[], None) };
        list.push(Arm { pat, guard: None, body });
    };
    match arms {
        Arms::Or | Arms::OrGuard(_) => {
            let (w0, s) = (b.pat(Pat::Wild), b.bind("s"));
            let pa = variant_pat(b, "A", &[w0, s]);
            let s2 = b.bind("s");
            let pb = variant_pat(b, "B", &[s2]);
            let alts = b.pats_list(&[pa, pb]);
            let or = b.pat(Pat::Or { alts });
            push(b, or, false);
            let w1 = b.pat(Pat::Wild);
            push(b, w1, false);
            if let Arms::OrGuard(pass) = arms {
                let (one, other) = (b.int(1, None), b.int(if pass { 1 } else { 2 }, None));
                list[0].guard = Some(b.bin(BinOp::Eq, one, other));
            }
        }
        Arms::Each => {
            let (a, w0) = (b.bind("a"), b.pat(Pat::Wild));
            let pa = variant_pat(b, "A", &[a, w0]);
            push(b, pa, false);
            let bb = b.bind("b");
            let pb = variant_pat(b, "B", &[bb]);
            push(b, pb, false);
            let c = b.path("C");
            let pc = b.pat(Pat::Path(c));
            push(b, pc, false);
            let (w1, g) = (b.pat(Pat::Wild), b.bind("g"));
            let pw = variant_pat(b, "W", &[w1, g]);
            push(b, pw, false);
        }
        Arms::Whole => {
            let (w0, bb) = (b.pat(Pat::Wild), b.bind("b"));
            let pa = variant_pat(b, "A", &[w0, bb]);
            push(b, pa, false);
            let c = b.path("C");
            let pc = b.pat(Pat::Path(c));
            push(b, pc, false);
            let y = b.bind("y");
            push(b, y, false);
        }
        Arms::Wild | Arms::Deep | Arms::DeepGuard(_) => {
            let (first, w0) = if let Arms::Wild = arms {
                (b.bind("n"), b.pat(Pat::Wild))
            } else {
                let s = b.bind("s");
                (variant_pat(b, "P", &[s]), b.pat(Pat::Wild))
            };
            let pw = variant_pat(b, "W", &[first, w0]);
            push(b, pw, false);
            let w1 = b.pat(Pat::Wild);
            push(b, w1, false);
        }
        Arms::Return | Arms::Guard(_) => {
            let (a, w0) = (b.bind("a"), b.pat(Pat::Wild));
            let pa = variant_pat(b, "A", &[a, w0]);
            push(b, pa, matches!(arms, Arms::Return));
            let w1 = b.pat(Pat::Wild);
            push(b, w1, false);
        }
    }
    if let Arms::Guard(passes) | Arms::DeepGuard(passes) = arms {
        let (one, other) = (b.int(1, None), b.int(if passes { 1 } else { 2 }, None));
        list[0].guard = Some(b.bin(BinOp::Eq, one, other));
    }
    let start = fixture_ok(len32(b.arms.0.len()), "fixture row fits u32");
    with alloc = blaze_own::testing::heap().alloc() {
        b.arms.0.extend_from_iter(list.iter().copied());
    }
    List { start, len: fixture_ok(len32(list.len()), "fixture row fits u32") }
}

/// `fn main() { let x = s; match x { arms }; let k = G { x: 9 }; }`, or with `temp`
/// `match s { arms }; ..`: built, and with its glue run natively, the order of the drops.
fn match_drops(s: Scrut, arms: Arms, temp: bool) -> Result<Vec<i32, Global>, String> {
    let mut w = TestWorld::new();
    let (g, n, e) = match_world(&mut w);
    let mut b = BodyBuf::new();
    let e_ty = fixture_ok(b.types.intern(e), "a type interns");
    let value = scrut_value(&mut b, s);
    let list = arm_list(&mut b, arms);
    let mut stmts: Vec<Stmt, Global> = Vec::new_in(Global);
    let scrutinee = if temp {
        value
    } else {
        let x = b.bind("x");
        stmts.push(Stmt::Let { pat: x, ty: Some(e_ty), init: Some(value), else_: None });
        b.local(x)
    };
    let m = b.e(Expr::Match { scrutinee, arms: list });
    stmts.push(Stmt::Expr { expr: m, semi: true });
    let k = b.bind("k");
    let k_init = g_lit(&mut b, 9);
    stmts.push(Stmt::Let { pat: k, ty: None, init: Some(k_init), else_: None });
    let root = b.block(&stmts, None);
    let seen = g_drops(&w, &b, root, [g, n, e])?;
    if std::env::var_os("BLAZE_TEST_PRINT").is_some() {
        println!("{s:?} {arms:?} temp={temp}: {seen:?}");
    }
    Ok(seen)
}

/// `main` (body `b` from `root`, in `match_world`'s world `w`) built, and run natively with
/// the drop glue of `types` (`G`, `N`, `E`): the order the `G`s were dropped in (each `G`'s
/// `x`). Off aarch64: built only, and nothing seen.
fn g_drops(w: &TestWorld, b: &BodyBuf, root: ExprId, types: [PNode; 3]) -> Result<Vec<i32, Global>, String> {
    let mut ground = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let main = build_instance(w, b, MAIN, root, &[], &mut ground)?;
    #[cfg(not(target_arch = "aarch64"))]
    {
        let _ = (main, types);
        Ok(Vec::new_in(Global))
    }
    #[cfg(target_arch = "aarch64")]
    {
        let [g, n, e] = types;
        let text = blaze_lir::print(main.func.view());
        let mut gb = BodyBuf::new();
        let p = gb.bind("to_drop");
        with alloc = blaze_own::testing::heap().alloc() {
            gb.params.0.push(p);
        }
        let groot = gb.block(&[], None);
        let view = gb.view(DROP_IN_PLACE, groot);
        let checked = fixture_ok(w.check(&view), "drop_in_place check");
        let Some(sig) = w.sig(DROP_IN_PLACE) else {
            panic!("a signature");
        };
        // Every other type whose glue `main` names (a tuple of `G`s an `if let`'s failure edge
        // drops whole, lets.rs `link_fail`, though an irrefutable pattern never takes it): its
        // glue is built and placed too, so the run places every callee the code names.
        let mut more: Vec<PNode, Global> = Vec::new_in(Global);
        {
            let v = ground.view();
            for r in main.refs.iter().filter(|r| r.item == DROP_IN_PLACE) {
                let node = v.list(r.args).ok().and_then(|l| l.first().copied()).and_then(|t| v.get(t).copied());
                let Some(node) = node else { return Err(format!("`main` drops at arguments {:?} the table does not hold:\n{text}", r.args)) };
                if ![g, n, e].contains(&node) && !more.contains(&node) {
                    more.push(node);
                }
            }
        }
        let mut glue = |t: PNode| -> (List, Built<Global>) {
            let ty = fixture_ok(ground.intern(t), "intern");
            let args = fixture_ok(ground.intern_list(&[ty]), "intern");
            let mut subst = Subst { args: &[ty], ground: &mut ground, scratch: blaze_own::testing::heap().alloc() };
            let built = crate::build_drop_glue(&view, &checked, &sig, &mut subst, &test_adts(w, &gb), Global)
                .unwrap_or_else(|e| panic!("{e}"));
            (args, built)
        };
        let (g_args, g_glue) = glue(g);
        let (n_args, n_glue) = glue(n);
        let (e_args, e_glue) = glue(e);
        let more: Vec<(List, Built<Global>), Global> = {
            let mut out = Vec::new_in(Global);
            for &t in more.iter() {
                out.push(glue(t));
            }
            out
        };
        // The three first: a glue of another type calls theirs, and is placed before `main`.
        let mut fns: Vec<(ItemKey, Option<List>, &Built<Global>), Global> = Vec::new_in(Global);
        fns.push((DROP_IN_PLACE, Some(g_args), &g_glue));
        fns.push((DROP_IN_PLACE, Some(n_args), &n_glue));
        fns.push((DROP_IN_PLACE, Some(e_args), &e_glue));
        for (args, built) in more.iter() {
            fns.push((DROP_IN_PLACE, Some(*args), built));
        }
        fns.push((MAIN, None, &main));
        DROPPED.with(|d| d.borrow_mut().clear());
        run_native_with(&[(G_DROP, host_address::<extern "C" fn(*mut i32)>(host_g_drop))], &fns);
        let seen = DROPPED.with(|d| d.borrow().clone());
        if std::env::var_os("BLAZE_TEST_PRINT").is_some() {
            println!("{seen:?}\n{text}");
        }
        Ok(seen)
    }
}

/// codegen.md, "A `match` by value on an enum that needs drop": every field is dropped exactly
/// once, in the Reference's order. A local's arm bindings drop at the arm's end and its rest at
/// its scope's end (after `k`, declared later), by its field flags; a temporary's rest drops
/// at the arm's end, after the arm's bindings (before `k`). Each case: the scrutinee, the arms,
/// local or temporary, and the drops seen (`G`'s `x`; 9 is `k`).
#[test]
fn a_match_by_value_drops_every_field_once() {
    use Arms::{Each, Return, Whole, Wild};
    use Scrut::{A, B, C, W};
    let cases: &[(Scrut, Arms, bool, &[i32])] = &[
        // Each arm, a binding moved out, the rest at x's end.
        (A, Each, false, &[1, 9, 2]),
        (B, Each, false, &[3, 9]),
        (C, Each, false, &[9]),
        // A nested enum: `W(_, g)` leaves `N`, whose glue drops `P`'s G at x's end.
        (W, Each, false, &[6, 9, 5]),
        // `_` leaves a field; `y` moves the whole value (x's drop flag), dropped at the arm's end.
        (A, Whole, false, &[2, 9, 1]),
        (B, Whole, false, &[3, 9]),
        (W, Whole, false, &[5, 6, 9]),
        // The nested enum moved out whole; the `_` arm moves nothing, x drops all after k.
        (W, Wild, false, &[5, 9, 6]),
        (A, Wild, false, &[9, 1, 2]),
        // An early `return` from an arm drops its binding, then x's rest; k is never made.
        (A, Return, false, &[1, 2]),
        (B, Return, false, &[9, 3]),
        // A temporary: its rest drops at the arm's end, after the arm's bindings.
        (A, Each, true, &[1, 2, 9]),
        (W, Each, true, &[6, 5, 9]),
        (C, Each, true, &[9]),
        (B, Wild, true, &[3, 9]),
        (W, Whole, true, &[5, 6, 9]),
        (A, Return, true, &[1, 2]),
    ];
    let mut failed = String::new();
    for &(s, arms, temp, want) in cases {
        match match_drops(s, arms, temp) {
            Ok(seen) if cfg!(not(target_arch = "aarch64")) || seen.as_slice() == want => {}
            Ok(seen) => failed.push_str(&format!("{s:?} {arms:?} temp={temp}: dropped {seen:?}, want {want:?}\n")),
            Err(e) => failed.push_str(&format!("{s:?} {arms:?} temp={temp}: {e}\n")),
        }
    }
    assert!(failed.is_empty(), "{failed}");
}

/// The by-value match's E0509 refusal (`Drop`-impl enum) and wide-enum (>64 fields) partial moves:
/// a move out of an enum that implements `Drop` is refused by name; an enum variant with >64
/// fields (e.g. 65) or a multi-variant enum with >64 total fields across variants (like
/// `blaze_core::Effect`) now builds and drops every remaining field in order via the multi-word
/// field-flags bitset (256 bits), while a variant moving a field past bit 255 is refused by name.
#[test]
fn a_match_by_value_refuses_drop_impl_enums_and_handles_wide_enums() {
    // `enum E { A(G, G), .. }` with its own `Drop`: `match x { A(a, _) => {}, _ => {} }`.
    let refusal = |w: &mut TestWorld, b: &mut BodyBuf, value: ExprId, pat: PatId, e: PNode| -> String {
        let e_ty = fixture_ok(b.types.intern(e), "a type interns");
        let x = b.bind("x");
        let w1 = b.pat(Pat::Wild);
        let (u0, u1) = (b.block(&[], None), b.block(&[], None));
        let start = fixture_ok(len32(b.arms.0.len()), "fixture row fits u32");
        with alloc = blaze_own::testing::heap().alloc() {
            b.arms.0.push(Arm { pat, guard: None, body: u0 });
            b.arms.0.push(Arm { pat: w1, guard: None, body: u1 });
        }
        let xe = b.local(x);
        let m = b.e(Expr::Match { scrutinee: xe, arms: List { start, len: 2 } });
        let root = b.block(&[Stmt::Let { pat: x, ty: Some(e_ty), init: Some(value), else_: None }, Stmt::Expr { expr: m, semi: true }], None);
        let mut ground = PortableTys::new_in(blaze_own::testing::heap().alloc());
        match build_instance(w, b, MAIN, root, &[], &mut ground) {
            Err(e) => e,
            Ok(_) => panic!("the move is refused"),
        }
    };
    let mut w = TestWorld::new();
    let (_, _, e) = match_world(&mut w);
    with alloc = blaze_own::testing::heap().alloc() {
        w.drops.0.push((ItemKey(100), ItemKey(120)));
    }
    let mut b = BodyBuf::new();
    let value = scrut_value(&mut b, Scrut::A);
    let (a, w0) = (b.bind("a"), b.pat(Pat::Wild));
    let pa = variant_pat(&mut b, "A", &[a, w0]);
    let e0509 = refusal(&mut w, &mut b, value, pa, e);
    assert!(e0509.contains("a move out of a type that implements `Drop` (E0509)"), "{e0509}");

    // `enum V { M(G, G, .. 65 of them) }`: `M(_, .., _, g)` moves the 65th (bit 64, word 1),
    // drops `g` (64) at the arm's end, then drops the remaining 64 fields (0..64) at `x`'s scope end.
    let mut w = TestWorld::new();
    w.func(1, "main", &[], UNIT);
    let g = g_world(&mut w);
    let names: Vec<String, Global> = {
        let mut v = Vec::new_in(Global);
        v.extend((0..65).map(|i| i.to_string()));
        v
    };
    let mut fields: Vec<(&str, PNode), Global> = Vec::new_in(Global);
    fields.extend(names.iter().map(|n| (n.as_str(), g)));
    w.enum_(130, &[("M", CtorKind::Tuple, &fields)]);
    let v = PNode::Adt(ItemKey(130), List::EMPTY);
    let mut b = BodyBuf::new();
    let mut args: Vec<ExprId, Global> = Vec::new_in(Global);
    for i in 0..65 {
        args.push(g_lit(&mut b, i));
    }
    let value = b.call("M", &args);
    let mut subs: Vec<PatId, Global> = Vec::new_in(Global);
    for _ in 0..64 {
        subs.push(b.pat(Pat::Wild));
    }
    subs.push(b.bind("g"));
    let pm = variant_pat(&mut b, "M", &subs);
    let v_ty = fixture_ok(b.types.intern(v), "a type interns");
    let x = b.bind("x");
    let w1 = b.pat(Pat::Wild);
    let (u0, u1) = (b.block(&[], None), b.block(&[], None));
    let start = fixture_ok(len32(b.arms.0.len()), "fixture row fits u32");
    with alloc = blaze_own::testing::heap().alloc() {
        b.arms.0.push(Arm { pat: pm, guard: None, body: u0 });
        b.arms.0.push(Arm { pat: w1, guard: None, body: u1 });
    }
    let xe = b.local(x);
    let m = b.e(Expr::Match { scrutinee: xe, arms: List { start, len: 2 } });
    let root = b.block(&[Stmt::Let { pat: x, ty: Some(v_ty), init: Some(value), else_: None }, Stmt::Expr { expr: m, semi: true }], None);
    let mut ground = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let main = build_instance(&w, &b, MAIN, root, &[], &mut ground).unwrap_or_else(|e| panic!("65-field enum move failed: {e}"));
    #[cfg(target_arch = "aarch64")]
    {
        let mut gb = BodyBuf::new();
        let gp = gb.bind("to_drop");
        with alloc = blaze_own::testing::heap().alloc() {
            gb.params.0.push(gp);
        }
        let groot = gb.block(&[], None);
        let view = gb.view(DROP_IN_PLACE, groot);
        let checked = fixture_ok(w.check(&view), "drop_in_place check");
        let Some(sig) = w.sig(DROP_IN_PLACE) else {
            panic!("sig");
        };
        let gg = fixture_ok(ground.intern(PNode::Adt(ItemKey(9), List::EMPTY)), "intern G");
        let g_args = fixture_ok(ground.intern_list(&[gg]), "intern [G]");
        let mut subst = Subst { args: &[gg], ground: &mut ground, scratch: blaze_own::testing::heap().alloc() };
        let g_glue = crate::build_drop_glue(&view, &checked, &sig, &mut subst, &test_adts(&w, &gb), Global)
            .unwrap_or_else(|e| panic!("G glue: {e}"));
        DROPPED.with(|d| d.borrow_mut().clear());
        run_native_with(&[(G_DROP, host_address::<extern "C" fn(*mut i32)>(host_g_drop))], &[(DROP_IN_PLACE, Some(g_args), &g_glue), (MAIN, None, &main)]);
        let seen = DROPPED.with(|d| d.borrow().clone());
        let mut want: Vec<i32, Global> = Vec::new_in(Global);
        want.push(64);
        want.extend(0..64);
        assert_eq!(seen.as_slice(), want.as_slice(), "65-field enum drops moved 64 first, then remaining 0..64");
    }

    // Multi-variant wide enum (20 variants × 4 fields = 80 total fields across variants, like
    // `blaze_core::Effect`): moving out of the last variant builds and runs cleanly.
    let mut w = TestWorld::new();
    w.func(1, "main", &[], UNIT);
    let g = g_world(&mut w);
    let vnames: Vec<String, Global> = {
        let mut s = Vec::new_in(Global);
        s.extend((0..20).map(|i| format!("V{i}")));
        s
    };
    let four = [("0", g), ("1", g), ("2", g), ("3", g)];
    let mut vdefs: Vec<(&str, CtorKind, &[(&str, PNode)]), Global> = Vec::new_in(Global);
    for vn in vnames.iter() {
        vdefs.push((vn.as_str(), CtorKind::Tuple, &four));
    }
    w.enum_(131, &vdefs);
    let wide_enum = PNode::Adt(ItemKey(131), List::EMPTY);
    let mut b = BodyBuf::new();
    let args = [g_lit(&mut b, 10), g_lit(&mut b, 11), g_lit(&mut b, 12), g_lit(&mut b, 13)];
    let value = b.call("V19", &args);
    let (w0, a1, w2, w3) = (b.pat(Pat::Wild), b.bind("a1"), b.pat(Pat::Wild), b.pat(Pat::Wild));
    let p19 = variant_pat(&mut b, "V19", &[w0, a1, w2, w3]);
    let we_ty = fixture_ok(b.types.intern(wide_enum), "intern");
    let x = b.bind("x");
    let w_other = b.pat(Pat::Wild);
    let (u0, u1) = (b.block(&[], None), b.block(&[], None));
    let start = fixture_ok(len32(b.arms.0.len()), "fixture row fits u32");
    with alloc = blaze_own::testing::heap().alloc() {
        b.arms.0.push(Arm { pat: p19, guard: None, body: u0 });
        b.arms.0.push(Arm { pat: w_other, guard: None, body: u1 });
    }
    let xe = b.local(x);
    let m = b.e(Expr::Match { scrutinee: xe, arms: List { start, len: 2 } });
    let root = b.block(&[Stmt::Let { pat: x, ty: Some(we_ty), init: Some(value), else_: None }, Stmt::Expr { expr: m, semi: true }], None);
    let mut ground = PortableTys::new_in(blaze_own::testing::heap().alloc());
    let main = build_instance(&w, &b, MAIN, root, &[], &mut ground).unwrap_or_else(|e| panic!("80-field multi-variant enum failed: {e}"));
    #[cfg(target_arch = "aarch64")]
    {
        let mut gb = BodyBuf::new();
        let gp = gb.bind("to_drop");
        with alloc = blaze_own::testing::heap().alloc() {
            gb.params.0.push(gp);
        }
        let groot = gb.block(&[], None);
        let view = gb.view(DROP_IN_PLACE, groot);
        let checked = fixture_ok(w.check(&view), "drop_in_place check");
        let Some(sig) = w.sig(DROP_IN_PLACE) else {
            panic!("sig");
        };
        let gg = fixture_ok(ground.intern(PNode::Adt(ItemKey(9), List::EMPTY)), "intern G");
        let g_args = fixture_ok(ground.intern_list(&[gg]), "intern [G]");
        let mut subst = Subst { args: &[gg], ground: &mut ground, scratch: blaze_own::testing::heap().alloc() };
        let g_glue = crate::build_drop_glue(&view, &checked, &sig, &mut subst, &test_adts(&w, &gb), Global)
            .unwrap_or_else(|e| panic!("G glue: {e}"));
        DROPPED.with(|d| d.borrow_mut().clear());
        run_native_with(&[(G_DROP, host_address::<extern "C" fn(*mut i32)>(host_g_drop))], &[(DROP_IN_PLACE, Some(g_args), &g_glue), (MAIN, None, &main)]);
        let seen = DROPPED.with(|d| d.borrow().clone());
        assert_eq!(seen.as_slice(), &[11, 10, 12, 13], "20-variant enum drops moved field 11 first, then 10, 12, 13");
    }

    // Moving a field past bit 255 in one variant is still refused cleanly by name.
    let mut w = TestWorld::new();
    w.func(1, "main", &[], UNIT);
    let g = g_world(&mut w);
    let names: Vec<String, Global> = {
        let mut v = Vec::new_in(Global);
        v.extend((0..257).map(|i| i.to_string()));
        v
    };
    let mut fields: Vec<(&str, PNode), Global> = Vec::new_in(Global);
    fields.extend(names.iter().map(|n| (n.as_str(), g)));
    w.enum_(132, &[("M", CtorKind::Tuple, &fields)]);
    let v257 = PNode::Adt(ItemKey(132), List::EMPTY);
    let mut b = BodyBuf::new();
    let mut args: Vec<ExprId, Global> = Vec::new_in(Global);
    for i in 0..257 {
        args.push(g_lit(&mut b, i));
    }
    let value = b.call("M", &args);
    let mut subs: Vec<PatId, Global> = Vec::new_in(Global);
    for _ in 0..256 {
        subs.push(b.pat(Pat::Wild));
    }
    subs.push(b.bind("g"));
    let pm = variant_pat(&mut b, "M", &subs);
    let wide = refusal(&mut w, &mut b, value, pm, v257);
    assert!(wide.contains("a move out of a field past an enum variant's 256th"), "{wide}");
}

/// What the by-value match does not build is refused by name: a move below a field (`W(P(s),
/// _)`) and a guard on a moving arm.
#[test]
fn a_match_by_value_refuses_what_it_does_not_build() {
    // CHANGED ON PURPOSE (walk/moves.rs): `W(P(s), _)` was refused ("a binding by value of a
    // part that needs drop, in a match by tests (a move out)") and is now built. A nested
    // variant pattern goes to the match by tests, which moves `G{5}` into `s` (dropped at the
    // arm's end) and leaves `G{6}`: a local's rest drops at its scope's end, after `k`
    // (declared later); a temporary's at its statement's end, before `k`.
    let deep = match_drops(Scrut::W, Arms::Deep, false).unwrap_or_else(|e| panic!("{e}"));
    let deep_temp = match_drops(Scrut::W, Arms::Deep, true).unwrap_or_else(|e| panic!("{e}"));
    #[cfg(target_arch = "aarch64")]
    {
        assert_eq!(deep.as_slice(), &[5, 9, 6]);
        assert_eq!(deep_temp.as_slice(), &[5, 6, 9]);
    }
    let _ = (deep, deep_temp);
    // CHANGED ON PURPOSE (walk/moves.rs `Pending`): a guard on a moving arm was refused here
    // ("a guard on an arm that moves out of its scrutinee") and is now built:
    // `guarded_arms_move_only_after_the_guard_passes` below.
    // CHANGED ON PURPOSE (2026-11-16): a temporary scrutinee inside a larger expression was
    // refused here ("inside a larger expression") and is now built: tests/temp_drops.rs.
}

/// The Reference, "Match guards": "Moreover, by holding a shared reference while evaluating
/// the guard, mutation inside guards is also prevented"; a by-value binding of a guarded arm
/// moves its part only once the guard is true. A guard that passes moves as an unguarded arm
/// does; one that fails leaves the scrutinee whole for the next arm (`_`), and the binding's
/// copy is dropped by no one. Each case: the scrutinee, the arms, local or temporary, the
/// drops seen (`G`'s `x`; 9 is `k`). A move made before the guard (the bit cleared, the
/// binding not owned when the guard fails) loses a drop: `A, Guard(false)` gives `[9, 2]`.
#[test]
fn guarded_arms_move_only_after_the_guard_passes() {
    use Arms::{DeepGuard, Guard};
    use Scrut::{A, W};
    let cases: &[(Scrut, Arms, bool, &[i32])] = &[
        // The switch (a local enum): `A(a, _) if g`.
        (A, Guard(true), false, &[1, 9, 2]),
        (A, Guard(false), false, &[9, 1, 2]),
        // The match by tests (a temporary): its rest at the statement's end.
        (A, Guard(true), true, &[1, 2, 9]),
        (A, Guard(false), true, &[1, 2, 9]),
        // A move below a field (`W(P(s), _) if g`), by tests, local and temporary.
        (W, DeepGuard(true), false, &[5, 9, 6]),
        (W, DeepGuard(false), false, &[9, 5, 6]),
        (W, DeepGuard(true), true, &[5, 6, 9]),
        (W, DeepGuard(false), true, &[5, 6, 9]),
    ];
    let mut failed = String::new();
    for &(s, arms, temp, want) in cases {
        match match_drops(s, arms, temp) {
            Ok(seen) if cfg!(not(target_arch = "aarch64")) || seen.as_slice() == want => {}
            Ok(seen) => failed.push_str(&format!("{s:?} {arms:?} temp={temp}: dropped {seen:?}, want {want:?}\n")),
            Err(e) => failed.push_str(&format!("{s:?} {arms:?} temp={temp}: {e}\n")),
        }
    }
    assert!(failed.is_empty(), "{failed}");
}

/// Builds `fn main() { let a = [elem; len]; }` and `fn main(i: usize) -> T { let a = [elem; len]; a[i] }`,
/// passes the bare body's LIR view to `check_bare`, and returns `(a[0], a[len - 1])`.
fn run_repeat_bodies(
    elem_node: PNode,
    make_elem: impl Fn(&mut BodyBuf) -> ExprId,
    len: u64,
    check_bare: impl FnOnce(blaze_lir::View<'_>),
) -> (u128, u128) {
    let mut w_bare = TestWorld::new();
    w_bare.func(1, "main", &[], UNIT);
    let mut b_bare = BodyBuf::new();
    let a = b_bare.bind("a");
    let elem = make_elem(&mut b_bare);
    let len_ty = fixture_ok(b_bare.types.usize_value(len), "a length interns");
    let arr = b_bare.e(Expr::Repeat { elem, len: len_ty, count: None });
    let root = b_bare.block(&[Stmt::Let { pat: a, ty: None, init: Some(arr), else_: None }], None);
    let bare = build(&w_bare, &b_bare, root).unwrap_or_else(|e| panic!("{e}"));
    check_bare(bare.func.view());

    let mut w_idx = TestWorld::new();
    w_idx.func(1, "main", &[USIZE], elem_node);
    w_idx.bounds_fn();
    let mut b_idx = BodyBuf::new();
    let i = b_idx.bind("i");
    with alloc = blaze_own::testing::heap().alloc() {
        b_idx.params.0.push(i);
    }
    let a = b_idx.bind("a");
    let elem = make_elem(&mut b_idx);
    let len_ty = fixture_ok(b_idx.types.usize_value(len), "a length interns");
    let arr = b_idx.e(Expr::Repeat { elem, len: len_ty, count: None });
    let a_e = b_idx.local(a);
    let i_e = b_idx.local(i);
    let at = b_idx.index(a_e, i_e);
    let root = b_idx.block(&[Stmt::Let { pat: a, ty: None, init: Some(arr), else_: None }], Some(at));
    let indexed = build(&w_idx, &b_idx, root).unwrap_or_else(|e| panic!("{e}"));

    let first = one(&indexed, &[Val::Int(0)]);
    let last = one(&indexed, &[Val::Int(u128::from(len - 1))]);
    (first, last)
}

/// Uniform-byte scalar constant repeats `[c; N]` past `UNROLL_LEAVES` lower directly to one
/// `Op::Memset` in a single block (no `array_loop`) and preserve the exact element bits.
#[test]
fn uniform_byte_const_repeats_lower_to_memset() {
    let f32_node = PNode::Float(blaze_typeck::FloatTy::F32);
    let cases: &[(&str, PNode, u64, u8, u32, u128, fn(&mut BodyBuf) -> ExprId)] = &[
        ("[0u32; 256]", U32, 256, 0x00, 256 * 4, 0, |b| b.int(0, SU32)),
        (
            "[0u16; 256]",
            PNode::Uint(UintTy::U16),
            256,
            0x00,
            256 * 2,
            0,
            |b| b.int(0, Some(IntSuffix::Uint(UintTy::U16))),
        ),
        (
            "[0x5Au8; 64]",
            U8,
            64,
            0x5A,
            64,
            0x5A,
            |b| b.int(0x5A, Some(IntSuffix::Uint(UintTy::U8))),
        ),
        (
            "[u32::MAX; 64]",
            U32,
            64,
            0xFF,
            64 * 4,
            u128::from(u32::MAX),
            |b| b.int(u128::from(u32::MAX), SU32),
        ),
        ("[0.0f32; 64]", f32_node, 64, 0x00, 64 * 4, 0, |b| {
            let e = b.e(Expr::Lit(Lit::Float(Some(blaze_typeck::FloatTy::F32))));
            with alloc = blaze_own::testing::heap().alloc() {
                b.lits.0.push((e, u128::from(0.0f32.to_bits())));
            }
            e
        }),
    ];

    for &(name, elem_node, len, want_byte, want_bytes, want_bits, make_elem) in cases {
        let (first, last) = run_repeat_bodies(elem_node, make_elem, len, |view| {
            let text = blaze_lir::print(view);
            assert_eq!(view.blocks(), 1, "{name}: expected single block (no array_loop):\n{text}");
            let mut memset_count = 0usize;
            let mut memset_inst = 0usize;
            for inst in 0..view.len() {
                if view.op(inst) == blaze_lir::Op::Memset {
                    memset_count += 1;
                    memset_inst = inst;
                }
            }
            assert_eq!(memset_count, 1, "{name}: expected exactly one Op::Memset:\n{text}");
            let mut o = view.operands(memset_inst);
            let (_dst, fill, bytes) = (o.value(), o.value(), o.value());
            assert_eq!(view.op(fill.index()), blaze_lir::Op::Iconst, "{name}: fill op:\n{text}");
            assert_eq!(view.ty(fill), Ty::I8, "{name}: fill ty:\n{text}");
            assert_eq!(view.data[fill.index()], u32::from(want_byte), "{name}: fill byte:\n{text}");
            assert_eq!(view.op(bytes.index()), blaze_lir::Op::Iconst, "{name}: length op:\n{text}");
            assert_eq!(view.ty(bytes), Ty::I64, "{name}: length ty:\n{text}");
            assert_eq!(view.data[bytes.index()], want_bytes, "{name}: total bytes:\n{text}");
        });

        assert_eq!(first, want_bits, "{name}: a[0]");
        assert_eq!(last, want_bits, "{name}: a[len - 1]");
    }
}

/// Non-uniform-byte scalar constant repeats (`[1u32; 64]`, `[-0.0f32; 64]`) must not lower to
/// `Op::Memset`; they keep `array_loop` and preserve exact element bit patterns.
#[test]
fn non_uniform_const_repeats_keep_array_loop() {
    let f32_node = PNode::Float(blaze_typeck::FloatTy::F32);
    let neg_zero_bits = u128::from((-0.0f32).to_bits());
    let cases: &[(&str, PNode, u64, u128, fn(&mut BodyBuf) -> ExprId)] = &[
        ("[1u32; 64]", U32, 64, 1, |b| b.int(1, SU32)),
        ("[-0.0f32; 64]", f32_node, 64, neg_zero_bits, |b| {
            let e = b.e(Expr::Lit(Lit::Float(Some(blaze_typeck::FloatTy::F32))));
            with alloc = blaze_own::testing::heap().alloc() {
                b.lits.0.push((e, u128::from((-0.0f32).to_bits())));
            }
            e
        }),
    ];

    for &(name, elem_node, len, want_bits, make_elem) in cases {
        let (first, last) = run_repeat_bodies(elem_node, make_elem, len, |view| {
            let text = blaze_lir::print(view);
            let has_memset = (0..view.len()).any(|inst| view.op(inst) == blaze_lir::Op::Memset);
            assert!(!has_memset, "{name}: must not lower to Op::Memset:\n{text}");
            assert_eq!(view.blocks(), 4, "{name}: expected 4-block array_loop:\n{text}");
        });

        assert_eq!(first, want_bits, "{name}: a[0]");
        assert_eq!(last, want_bits, "{name}: a[len - 1]");
    }
}

/// Counts `(slot_live, memset, memcpy, memmove)` instructions in `view` and returns the first
/// instruction index of `SlotLive` and `Memset` (if any).
fn count_dest_pass_ops(view: blaze_lir::View<'_>) -> (usize, usize, usize, usize, Option<usize>, Option<usize>) {
    let (mut slot_live, mut memset, mut memcpy, mut memmove) = (0usize, 0usize, 0usize, 0usize);
    let (mut first_live, mut first_memset) = (None, None);
    for inst in 0..view.len() {
        let op = view.op(inst);
        if op == blaze_lir::Op::SlotLive {
            slot_live += 1;
            first_live.get_or_insert(inst);
        } else if op == blaze_lir::Op::Memset {
            memset += 1;
            first_memset.get_or_insert(inst);
        } else if op == blaze_lir::Op::Memcpy {
            memcpy += 1;
        } else if op == blaze_lir::Op::Memmove {
            memmove += 1;
        }
    }
    (slot_live, memset, memcpy, memmove, first_live, first_memset)
}

/// Destination-passing lowering for `fn zero_arr() -> u8 { let a = [0u8; 512]; a[7] }`:
/// lowers in `walk.rs` (before any LIR optimization) to 1 named stack slot (for `a`),
/// 1 `Op::SlotLive` before 1 `Op::Memset`, and zero `Op::Memcpy`/`Op::Memmove`.
#[test]
fn destination_passing_zero_arr_u8_uses_one_named_slot_and_no_memcpy() {
    let mut w = TestWorld::new();
    w.func(1, "zero_arr", &[], U8);
    w.bounds_fn();
    let mut b = BodyBuf::new();
    let a = b.bind("a");
    let elem = b.int(0, Some(IntSuffix::Uint(UintTy::U8)));
    let len_ty = fixture_ok(b.types.usize_value(512), "a length interns");
    let arr = b.e(Expr::Repeat { elem, len: len_ty, count: None });
    let a_e = b.local(a);
    let idx = b.int(7, None);
    let at = b.index(a_e, idx);
    let root = b.block(&[Stmt::Let { pat: a, ty: None, init: Some(arr), else_: None }], Some(at));
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    let view = built.func.view();
    let text = blaze_lir::print(view);
    assert_eq!(view.slots.len(), 1, "expected 1 stack slot for `a`:\n{text}");
    assert_eq!(
        blaze_lir::func::SlotKind::from_byte(view.slots[0].kind),
        Some(blaze_lir::func::SlotKind::Named),
        "expected Named slot for `a`:\n{text}",
    );
    assert_eq!(view.slots[0].size, 512, "expected 512-byte slot for `a`:\n{text}");
    let (slot_live, memset, memcpy, memmove, first_live, first_memset) = count_dest_pass_ops(view);
    assert_eq!(slot_live, 1, "expected 1 Op::SlotLive:\n{text}");
    assert_eq!(memset, 1, "expected 1 Op::Memset:\n{text}");
    assert_eq!(memcpy, 0, "expected 0 Op::Memcpy:\n{text}");
    assert_eq!(memmove, 0, "expected 0 Op::Memmove:\n{text}");
    assert!(first_live < first_memset, "Op::SlotLive must precede Op::Memset:\n{text}");
    assert_eq!(one(&built, &[]), 0);
}

/// Destination-passing lowering for `let mut buf = [0u16; 256]; buf[7] = 42u16; buf[7]`:
/// lowers in `walk.rs` to 1 named stack slot, 1 `Op::Memset`, and zero `Op::Memcpy`.
#[test]
fn destination_passing_mut_u16_repeat_uses_one_named_slot_and_no_memcpy() {
    let u16_node = PNode::Uint(UintTy::U16);
    let su16 = Some(IntSuffix::Uint(UintTy::U16));
    let mut w = TestWorld::new();
    w.func(1, "mut_buf", &[], u16_node);
    w.bounds_fn();
    let mut b = BodyBuf::new();
    let buf = b.bind("buf");
    let elem = b.int(0, su16);
    let len_ty = fixture_ok(b.types.usize_value(256), "a length interns");
    let arr = b.e(Expr::Repeat { elem, len: len_ty, count: None });
    let buf_w = b.local(buf);
    let idx_w = b.int(7, None);
    let slot_w = b.index(buf_w, idx_w);
    let val = b.int(42, su16);
    let set = b.e(Expr::Assign { lhs: slot_w, rhs: val });
    let buf_r = b.local(buf);
    let idx_r = b.int(7, None);
    let at = b.index(buf_r, idx_r);
    let root = b.block(
        &[
            Stmt::Let { pat: buf, ty: None, init: Some(arr), else_: None },
            Stmt::Expr { expr: set, semi: true },
        ],
        Some(at),
    );
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    let view = built.func.view();
    let text = blaze_lir::print(view);
    assert_eq!(view.slots.len(), 1, "expected 1 stack slot for `buf`:\n{text}");
    assert_eq!(
        blaze_lir::func::SlotKind::from_byte(view.slots[0].kind),
        Some(blaze_lir::func::SlotKind::Named),
        "expected Named slot for `buf`:\n{text}",
    );
    assert_eq!(view.slots[0].size, 512, "expected 512-byte slot for `buf`:\n{text}");
    let (slot_live, memset, memcpy, memmove, first_live, first_memset) = count_dest_pass_ops(view);
    assert_eq!(slot_live, 1, "expected 1 Op::SlotLive:\n{text}");
    assert_eq!(memset, 1, "expected 1 Op::Memset:\n{text}");
    assert_eq!(memcpy, 0, "expected 0 Op::Memcpy:\n{text}");
    assert_eq!(memmove, 0, "expected 0 Op::Memmove:\n{text}");
    assert!(first_live < first_memset, "Op::SlotLive must precede Op::Memset:\n{text}");
    assert_eq!(one(&built, &[]), 42);
}

/// Negative control (aliasing): `a = [a[0]; 64]` MUST keep using a temporary slot so reading
/// `a[0]` is never clobbered by overwriting `a`.
#[test]
fn assign_aliasing_repeat_does_not_clobber_lhs_before_reading_elem() {
    // 1. Parameter-aliasing form: `fn reassign(mut a: [u8; 64]) -> u8 { a = [a[0]; 64]; a[1] }`.
    let mut w_param = TestWorld::new();
    let arr64 = w_param.array(U8, 64);
    w_param.func(1, "reassign", &[arr64], U8);
    w_param.bounds_fn();
    let mut b_param = BodyBuf::new();
    let a = b_param.bind("a");
    with alloc = blaze_own::testing::heap().alloc() {
        b_param.params.0.push(a);
    }
    let a_lhs = b_param.local(a);
    let a_read = b_param.local(a);
    let zero = b_param.int(0, None);
    let a0 = b_param.index(a_read, zero);
    let len_ty = fixture_ok(b_param.types.usize_value(64), "a length interns");
    let rep = b_param.e(Expr::Repeat { elem: a0, len: len_ty, count: None });
    let assign = b_param.e(Expr::Assign { lhs: a_lhs, rhs: rep });
    let a_ret = b_param.local(a);
    let one_idx = b_param.int(1, None);
    let a1 = b_param.index(a_ret, one_idx);
    let root = b_param.block(&[Stmt::Expr { expr: assign, semi: true }], Some(a1));
    let built_param = build(&w_param, &b_param, root).unwrap_or_else(|e| panic!("{e}"));
    let pview = built_param.func.view();
    let ptext = blaze_lir::print(pview);
    assert_eq!(pview.slots.len(), 1, "expected 1 temp slot for `a = [a[0]; 64]`:\n{ptext}");
    assert_eq!(
        blaze_lir::func::SlotKind::from_byte(pview.slots[0].kind),
        Some(blaze_lir::func::SlotKind::Temp),
        "assignment RHS must use a Temp slot:\n{ptext}",
    );
    let (_, _, p_memcpy, p_memmove, _, _) = count_dest_pass_ops(pview);
    assert!(p_memcpy + p_memmove >= 1, "expected bulk copy from temp into `a`:\n{ptext}");

    // 2. Executable eval form: `fn main(x: u8) -> u8 { let mut a = [0x2Au8; 64]; a[0] = x; a = [a[0]; 64]; a[1] }`.
    let mut w = TestWorld::new();
    w.func(1, "main", &[U8], U8);
    w.bounds_fn();
    let mut b = BodyBuf::new();
    let x = b.bind("x");
    with alloc = blaze_own::testing::heap().alloc() {
        b.params.0.push(x);
    }
    let a = b.bind("a");
    let init_byte = b.int(0x2A, Some(IntSuffix::Uint(UintTy::U8)));
    let len_init = fixture_ok(b.types.usize_value(64), "a length interns");
    let init_arr = b.e(Expr::Repeat { elem: init_byte, len: len_init, count: None });
    let a_w = b.local(a);
    let idx0_w = b.int(0, None);
    let a0_w = b.index(a_w, idx0_w);
    let x_e = b.local(x);
    let set0 = b.e(Expr::Assign { lhs: a0_w, rhs: x_e });
    let a_lhs = b.local(a);
    let a_r = b.local(a);
    let idx0_r = b.int(0, None);
    let a0_r = b.index(a_r, idx0_r);
    let len_rep = fixture_ok(b.types.usize_value(64), "a length interns");
    let rep = b.e(Expr::Repeat { elem: a0_r, len: len_rep, count: None });
    let reassign = b.e(Expr::Assign { lhs: a_lhs, rhs: rep });
    let a_out = b.local(a);
    let idx1 = b.int(1, None);
    let a1 = b.index(a_out, idx1);
    let root = b.block(
        &[
            Stmt::Let { pat: a, ty: None, init: Some(init_arr), else_: None },
            Stmt::Expr { expr: set0, semi: true },
            Stmt::Expr { expr: reassign, semi: true },
        ],
        Some(a1),
    );
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(one(&built, &[Val::Int(0x7B)]), 0x7B);
    assert_eq!(one(&built, &[Val::Int(0x00)]), 0x00);
    assert_eq!(one(&built, &[Val::Int(0xFF)]), 0xFF);
}

/// Destination-passing lowering for a non-dropping struct literal whose fields are array repeats:
/// `struct Pair { a: [u8; 128], b: [u8; 128] }; let p = Pair { a: [0u8; 128], b: [0x33u8; 128] }; p.a[3] + p.b[5]`
/// lowers to 1 named stack slot (256 bytes), 2 `Op::Memset`, and zero `Op::Memcpy`/`Op::Memmove`.
#[test]
fn destination_passing_nested_struct_repeats_use_one_slot_and_no_memcpy() {
    let mut w = TestWorld::new();
    let arr128 = w.array(U8, 128);
    w.strukt(10, "Pair", &[("a", arr128), ("b", arr128)]);
    w.func(1, "main", &[], U8);
    w.bounds_fn();
    let mut b = BodyBuf::new();
    let p = b.bind("p");
    let z = b.int(0, Some(IntSuffix::Uint(UintTy::U8)));
    let len_a = fixture_ok(b.types.usize_value(128), "a length interns");
    let rep_a = b.e(Expr::Repeat { elem: z, len: len_a, count: None });
    let c33 = b.int(0x33, Some(IntSuffix::Uint(UintTy::U8)));
    let len_b = fixture_ok(b.types.usize_value(128), "a length interns");
    let rep_b = b.e(Expr::Repeat { elem: c33, len: len_b, count: None });
    let path = b.path("Pair");
    let start = fixture_ok(u32::try_from(b.field_inits.0.len()), "field_inits len fits in u32");
    with alloc = blaze_own::testing::heap().alloc() {
        b.field_inits.0.push(FieldInit { name: Name::of("a"), expr: rep_a });
        b.field_inits.0.push(FieldInit { name: Name::of("b"), expr: rep_b });
    }
    let lit = b.e(Expr::Struct { path, fields: List { start, len: 2 }, base: blaze_typeck::StructBase::None });
    let p_a = b.local(p);
    let fa = b.field(p_a, "a");
    let i3 = b.int(3, None);
    let a3 = b.index(fa, i3);
    let p_b = b.local(p);
    let fb = b.field(p_b, "b");
    let i5 = b.int(5, None);
    let b5 = b.index(fb, i5);
    let sum = b.bin(BinOp::Add, a3, b5);
    let root = b.block(&[Stmt::Let { pat: p, ty: None, init: Some(lit), else_: None }], Some(sum));
    let built = build(&w, &b, root).unwrap_or_else(|e| panic!("{e}"));
    let view = built.func.view();
    let text = blaze_lir::print(view);
    assert_eq!(view.slots.len(), 1, "expected 1 stack slot for `p`:\n{text}");
    assert_eq!(
        blaze_lir::func::SlotKind::from_byte(view.slots[0].kind),
        Some(blaze_lir::func::SlotKind::Named),
        "expected Named slot for `p`:\n{text}",
    );
    assert_eq!(view.slots[0].size, 256, "expected 256-byte slot for `p`:\n{text}");
    let (slot_live, memset, memcpy, memmove, first_live, first_memset) = count_dest_pass_ops(view);
    assert_eq!(slot_live, 1, "expected 1 Op::SlotLive:\n{text}");
    assert_eq!(memset, 2, "expected 2 Op::Memset (one per field):\n{text}");
    assert_eq!(memcpy, 0, "expected 0 Op::Memcpy:\n{text}");
    assert_eq!(memmove, 0, "expected 0 Op::Memmove:\n{text}");
    assert!(first_live < first_memset, "Op::SlotLive must precede Op::Memset:\n{text}");
    assert_eq!(one(&built, &[]), 0x33);
}

#[cfg(target_arch = "aarch64")]
mod objects;

#[cfg(target_arch = "aarch64")]
mod box_moves;

#[cfg(target_arch = "aarch64")]
mod closures;
/// A closure environment's layout alone, per place (stage 2 of captures as places).
mod capture_env;

mod direct_lir;
mod forms;
mod projections;
mod places;
mod casts;
mod matches;
mod match_shapes;
mod guards;
mod promote;
mod const_paths;
mod target_intr;
#[cfg(target_arch = "aarch64")]
mod tbi;
#[cfg(target_arch = "aarch64")]
mod operators;
#[cfg(target_arch = "aarch64")]
mod arith_panics;
mod moves;
mod moves_places;
mod struct_update;
mod nounwind;
mod unwind;
mod unwind_ladder;
mod operand_cleanup_edges;
#[cfg(target_arch = "aarch64")]
mod temps;
#[cfg(target_arch = "aarch64")]
mod super_let;
#[cfg(target_arch = "aarch64")]
mod zst_drops;
#[cfg(target_arch = "aarch64")]
mod temp_drops;
#[cfg(target_arch = "aarch64")]
mod if_let_temps;
#[cfg(target_arch = "aarch64")]
mod discard;
mod lets;
#[cfg(target_arch = "aarch64")]
mod irrefutable;
#[cfg(target_arch = "aarch64")]
mod peeled_let;
#[cfg(target_arch = "aarch64")]
mod ref_bind;
#[cfg(target_arch = "aarch64")]
mod drop_patterns;
mod wide;
mod halfquad;
mod index;
mod fmt;
mod expr_shapes;
mod asm;
mod coroutines;
mod coroutine_held;
mod coroutine_id_agree;
#[cfg(target_arch = "aarch64")]
mod coroutines_emit;
mod become_refusals;
mod never_reads;
mod track_caller;
mod do_defer;
mod mono_outline;
mod comptime_body;
