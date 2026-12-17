//! A world for the tests and `examples/cost.rs`: items declared by hand into the checker's own
//! test world (`blaze_typeck::fixture::Fx`), their bodies written as Rust text, lowered by
//! blaze-zir, converted (`to_typeck`) and checked by blaze-typeck's `check`, exactly the
//! pipeline the driver runs; then evaluated with a [`Settle`] loop over a store of records.
//!
//! A constant is filed as a fn with no inputs whose output is its type (the checker types a
//! `Def::Const` path by its item's `fn_sig` output). Layout is blaze-build's, one
//! [`Layouts`](crate::Layouts) and ground table kept for every evaluation of the world.

use blaze_air::const_eval_seam::{ConstUsingCaps, evaluate_const_call_purity};
use blaze_ids::{ContentId, Hasher};
use blaze_ty::effect_ty::EffectRow;
use blaze_typeck::{BlazeEdition, LangItem};
use blaze_own::{DropWith, LenIdx, cap, format_in, replace_linear};
use blaze_zir::body::form::{
    ExprId as LExprId, Field as LField, Param, SegKind, Segment, SelfKind, Shape, TypeId, TypeRef, Variant as LVariant,
};
use blaze_typeck::zir::{Guarded, Refused, TypeckBody, Types, to_typeck};
use blaze_zir::body::{Cfg, CfgAnswer, Edition, Range as ZirRange, ZirBodyView as View, head, lower_body};
use blaze_own::Alloc;
use blaze_typeck::fixture::Fx;
use blaze_typeck::{
    Adt, AdtKind, Checked, CtorKind, Def, FloatTy, Field, Fetch, InferCtx, IntTy, ItemKey, List, Missing, Mutbl, Name,
    Needs, PNode, PTy, PortableTys, UintTy, Variant, check, ExprId, PatId, Range,
};

use crate::machine::{Answer, Codes, Need, NeedKind, Settle, scratch_vec};
use crate::record::{ConstRecord, RecordKey};
use crate::{ConstError, Refusal, ConstWorld, FnKind, FnTraitMethod, IntRepr, Intrinsic, LayoutFacts, Layouts, Limits, ReprAttrs, Typed, ValidRange};
use blaze_build::instance_key;
use blaze_typeck::PTys;

type String = blaze_own::String<Alloc<'static>>;

#[cfg(test)]
#[derive(Debug)]
pub enum ReadBackFailure {
    Eval(ConstError<'static>),
    MissingUnit,
    Ground(blaze_build::BuildError),
    MissingRecord(RecordKey),
    Read(blaze_build::read_back::ReadBackError),
}

/// The test heap every table of the fixture lives in.
fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// Owned fixture rows in declaration order, independent of the world that produced them.
pub struct FixtureIter<T>(cap::Vec<T>);

impl<T> FixtureIter<T> {
    fn new(#[blaze::consumes] mut rows: cap::Vec<T>) -> Self {
        rows.reverse();
        Self(rows)
    }
}

impl<T> Iterator for FixtureIter<T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        self.0.pop()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.0.len();
        (remaining, Some(remaining))
    }
}

impl<T> Drop for FixtureIter<T> {
    fn drop(&mut self) {
        replace_linear(&mut self.0, cap::Vec::new()).drop_with(heap());
    }
}

#[cfg(test)]
#[test]
fn fixture_iterator_drops_only_unconsumed_rows() {
    use alloc::rc::Rc;

    let token = Rc::new(());
    let mut rows = cap::Vec::new();
    with alloc = heap() {
        rows.push(Rc::clone(&token));
        rows.push(Rc::clone(&token));
    }
    let mut iter = FixtureIter::new(rows);
    let first = iter.next();
    drop(iter);
    assert_eq!(Rc::strong_count(&token), 2);
    drop(first);
    assert_eq!(Rc::strong_count(&token), 1);
}

/// No where-clauses: the clause list `Fx::func` takes (blaze-typeck's fixture holds std's
/// `Vec` there, its own crate's form), empty.
fn no_clauses<T: Default>() -> T {
    T::default()
}

struct NoCfg;

impl Cfg for NoCfg {
    fn atom(&mut self, _: &str, _: Option<&str>) -> CfgAnswer {
        CfgAnswer::No
    }
}

/// Written types by name: the primitives and the world's non-generic ADTs; an array's length
/// is an integer literal.
struct Names<'n> {
    adts: &'n [(String, ItemKey)],
}

fn refuse(what: &'static str) -> Refused {
    Refused::Form { what, range: ZirRange::default() }
}

fn prim(name: &str) -> Option<PNode> {
    Some(match name {
        "bool" => PNode::Bool,
        "char" => PNode::Char,
        "str" => PNode::Str,
        "i8" => PNode::Int(IntTy::I8),
        "i16" => PNode::Int(IntTy::I16),
        "i32" => PNode::Int(IntTy::I32),
        "i64" => PNode::Int(IntTy::I64),
        "i128" => PNode::Int(IntTy::I128),
        "isize" => PNode::Int(IntTy::Isize),
        "u8" => PNode::Uint(UintTy::U8),
        "u16" => PNode::Uint(UintTy::U16),
        "u32" => PNode::Uint(UintTy::U32),
        "u64" => PNode::Uint(UintTy::U64),
        "u128" => PNode::Uint(UintTy::U128),
        "usize" => PNode::Uint(UintTy::Usize),
        "f32" => PNode::Float(FloatTy::F32),
        "f64" => PNode::Float(FloatTy::F64),
        "f16" => PNode::Float(FloatTy::F16),
        "f128" => PNode::Float(FloatTy::F128),
        _ => return None,
    })
}

fn integer_repr(name: &str) -> Result<IntRepr, Skip> {
    let node = prim(name);
    if let Some(PNode::Int(i)) = node {
        return Ok(IntRepr::Signed(i));
    }
    if let Some(PNode::Uint(u)) = node {
        return Ok(IntRepr::Unsigned(u));
    }
    Err(Skip::Signature("a `repr` that is not one integer type"))
}

fn int_text(s: &str) -> Option<u64> {
    let mut digits = String::new_in(heap());
    digits.extend(s.trim().chars().filter(|&c| c != '_'));
    let s = digits.trim_end_matches("usize");
    s.parse().ok()
}

impl Types for Names<'_> {
    fn ty(&mut self, v: &View<'_>, t: TypeId, tys: &mut PortableTys<'_>) -> Result<PTy, Refused> {
        enum Step {
            Visit(TypeId),
            FinishRef(Mutbl),
            FinishOutRef,
            FinishPtr(Mutbl),
            FinishTuple(usize),
            FinishArray(u64),
            FinishSlice,
            FinishFnPtr { count: usize, has_ret: bool, header: blaze_typeck::FnPtrHeader },
        }
        let mut work = crate::machine::scratch_vec::<Step>(heap());
        let mut vals = crate::machine::scratch_vec::<PTy>(heap());
        // Charge visits when scheduled so a cycle cannot grow the pending stack.
        // A lowered type tree has at most one visit per type row.
        let mut remaining = v.types.len();
        let mut charge = |n: usize| -> Result<(), Refused> {
            remaining = remaining.checked_sub(n).ok_or(refuse("cyclic or oversized fixture type"))?;
            Ok(())
        };
        charge(1)?;
        with alloc = heap() { work.push(Step::Visit(t)); }
        while let Some(step) = work.pop() {
            match step {
                Step::Visit(cur) => {
                    let leaf = match v.ty(cur)? {
                        TypeRef::Path(p) => {
                            let path = v.path(p)?;
                            let segs = v.segments(path)?;
                            let last = Segment::decode(*segs.last().ok_or(refuse("an empty type path"))?)?;
                            if last.kind != SegKind::Ident {
                                return Err(refuse("a type path segment that is not a name"));
                            }
                            let name = v.name_text(last.name.ok_or(refuse("a nameless segment"))?)?;
                            match prim(name) {
                                Some(n) => n,
                                None => match self.adts.iter().find(|(n, _)| n == name) {
                                    Some(&(_, k)) => PNode::Adt(k, List::EMPTY),
                                    None => return Err(refuse("a type name the fixture does not know")),
                                },
                            }
                        }
                        TypeRef::Ref { mutbl, inner, .. } => {
                            charge(1)?;
                            with alloc = heap() { work.push(Step::FinishRef(mutbl)); }
                            with alloc = heap() { work.push(Step::Visit(inner)); }
                            continue;
                        }
                        TypeRef::OutRef { inner, .. } => {
                            charge(1)?;
                            with alloc = heap() { work.push(Step::FinishOutRef); }
                            with alloc = heap() { work.push(Step::Visit(inner)); }
                            continue;
                        }
                        TypeRef::Ptr { mutbl, inner } => {
                            charge(1)?;
                            with alloc = heap() { work.push(Step::FinishPtr(mutbl)); }
                            with alloc = heap() { work.push(Step::Visit(inner)); }
                            continue;
                        }
                        TypeRef::Tuple(l) => {
                            let ids = v.ids(l)?;
                            charge(ids.len())?;
                            with alloc = heap() { work.push(Step::FinishTuple(ids.len())); }
                            for &i in ids.iter().rev() {
                                with alloc = heap() { work.push(Step::Visit(TypeId(i))); }
                            }
                            continue;
                        }
                        TypeRef::Array { elem, len } => {
                            let r = v.const_range(len)?;
                            let n = int_text(v.text_at(r)?).ok_or(refuse("an array length that is not a literal"))?;
                            charge(1)?;
                            with alloc = heap() { work.push(Step::FinishArray(n)); }
                            with alloc = heap() { work.push(Step::Visit(elem)); }
                            continue;
                        }
                        TypeRef::Slice(e) => {
                            charge(1)?;
                            with alloc = heap() { work.push(Step::FinishSlice); }
                            with alloc = heap() { work.push(Step::Visit(e)); }
                            continue;
                        }
                        TypeRef::Never => PNode::Never,
                        // `[unsafe] [extern "abi"] fn(A, B) -> R`: the inputs, then the output last (unit when none is
                        // written), as blaze-ladder's front reads one (`front2/types.rs`).
                        TypeRef::FnPtr { params, ret, abi, unsafety, extern_, variadic, .. } => {
                            let abi = match (abi, extern_) {
                                (None, false) => blaze_typeck::Abi::Rust,
                                (None, true) => blaze_typeck::Abi::C,
                                (Some(at), true | false) => {
                                    let written = v.text_at(at)?;
                                    let name = written
                                        .trim()
                                        .strip_prefix('"')
                                        .and_then(|t| t.strip_suffix('"'))
                                        .ok_or(refuse("an ABI that is no plain string"))?;
                                    blaze_typeck::Abi::of_name(name).ok_or(refuse("an unknown fn pointer ABI"))?
                                }
                            };
                            let safety = if unsafety { blaze_typeck::Safety::Unsafe } else { blaze_typeck::Safety::Safe };
                            let header = blaze_typeck::FnPtrHeader { abi, safety, c_variadic: variadic };
                            let rows = v.rows(params)?;
                            // The parameter rows are nonzero-sized nodes, so both the
                            // named count and that count plus one return slot fit usize.
                            let mut named = 0usize;
                            for &n in rows {
                                let p = Param::decode(n)?;
                                if p.variadic {
                                    continue;
                                }
                                if p.ty.is_none() {
                                    return Err(refuse("a fn pointer parameter with no type"));
                                }
                                named += 1;
                            }
                            let count = named + usize::from(ret.is_some());
                            charge(count)?;
                            with alloc = heap() { work.push(Step::FinishFnPtr { count, has_ret: ret.is_some(), header }); }
                            if let Some(r) = ret {
                                with alloc = heap() { work.push(Step::Visit(r)); }
                            }
                            for &n in rows.iter().rev() {
                                let p = Param::decode(n)?;
                                if p.variadic {
                                    continue;
                                }
                                let pt = p.ty.ok_or(refuse("a fn pointer parameter with no type"))?;
                                with alloc = heap() { work.push(Step::Visit(pt)); }
                            }
                            continue;
                        }
                        TypeRef::Dyn(_) | TypeRef::Impl(_) | TypeRef::Infer | TypeRef::Macro(_)
                        | TypeRef::For { .. } | TypeRef::Pat { .. } | TypeRef::Record(_)
                        | TypeRef::Union(_) | TypeRef::InRegion { .. } | TypeRef::Refined { .. }
                        | TypeRef::Error => return Err(refuse("a written type the fixture does not resolve")),
                    };
                    with alloc = heap() { vals.push(tys.intern(leaf)?); }
                }
                Step::FinishRef(mutbl) => {
                    let inner = vals.pop().ok_or(refuse("type stack underflow"))?;
                    with alloc = heap() { vals.push(tys.intern(PNode::Ref(mutbl, inner))?); }
                }
                Step::FinishOutRef => {
                    let inner = vals.pop().ok_or(refuse("type stack underflow"))?;
                    with alloc = heap() { vals.push(tys.intern(PNode::OutRef(inner))?); }
                }
                Step::FinishPtr(mutbl) => {
                    let inner = vals.pop().ok_or(refuse("type stack underflow"))?;
                    with alloc = heap() { vals.push(tys.intern(PNode::Ptr(mutbl, inner))?); }
                }
                Step::FinishTuple(len) => {
                    let start = vals.len().checked_sub(len).ok_or(refuse("type stack underflow"))?;
                    let slice = vals.get(start..).ok_or(refuse("type stack underflow"))?;
                    let list = tys.intern_list(slice)?;
                    vals.truncate(start);
                    with alloc = heap() { vals.push(tys.intern(PNode::Tuple(list))?); }
                }
                Step::FinishArray(n) => {
                    let elem = vals.pop().ok_or(refuse("type stack underflow"))?;
                    let len = tys.usize_value(n)?;
                    with alloc = heap() { vals.push(tys.intern(PNode::Array(elem, len))?); }
                }
                Step::FinishSlice => {
                    let elem = vals.pop().ok_or(refuse("type stack underflow"))?;
                    with alloc = heap() { vals.push(tys.intern(PNode::Slice(elem))?); }
                }
                Step::FinishFnPtr { count, has_ret, header } => {
                    if !has_ret {
                        let unit = tys.intern(PNode::Tuple(List::EMPTY))?;
                        with alloc = heap() { vals.push(unit); }
                    }
                    let total = count + usize::from(!has_ret);
                    let start = vals.len().checked_sub(total).ok_or(refuse("type stack underflow"))?;
                    let slice = vals.get(start..).ok_or(refuse("type stack underflow"))?;
                    let list = tys.intern_list(slice)?;
                    vals.truncate(start);
                    with alloc = heap() { vals.push(tys.intern(PNode::FnPtr(list, header))?); }
                }
            }
        }
        vals.pop().ok_or(refuse("type stack underflow"))
    }

    fn repeat_len(&mut self, v: &View<'_>, len: LExprId) -> Result<u64, Refused> {
        int_text(v.text_at(v.expr_range(len)?)?).ok_or(refuse("a repeat length that is not a literal"))
    }

    fn const_arg(&mut self, v: &View<'_>, c: blaze_zir::body::ConstIdx, _: &mut PortableTys<'_>) -> Result<PTy, Refused> {
        Err(blaze_typeck::zir::no_const_arg(v, c))
    }
}

/// A checked body and what it borrows.
struct Body {
    key: ItemKey,
    blaze_edition: Option<BlazeEdition>,
    text: String,
    hash: ContentId,
    body: Guarded<'static, TypeckBody>,
    tys: PortableTys<'static>,
    checked: Checked<'static>,
    lits: LitTable,
}

#[cfg(test)]
#[test]
fn build_retains_failures_until_taken() {
    let mut world = World::new();
    world.konst("GOOD", "u32", "7");
    world.invalid_declaration(Skip::Duplicate);
    world.invalid_declaration(Skip::Generic);
    assert!(matches!(world.build(), Err((ItemKey(0), Skip::Duplicate))));
    assert!(matches!(world.eval("GOOD"), Err(ConstError {
        refusal: Refusal::Malformed { what: "fixture declarations failed" }, ..
    })));

    let mut failed = world.try_build();
    assert!(matches!(failed.next(), Some((ItemKey(0), Skip::Duplicate))));
    assert!(matches!(failed.next(), Some((ItemKey(0), Skip::Generic))));
    assert!(failed.next().is_none());
    assert!(world.eval("GOOD").is_ok());
}

#[cfg(test)]
#[test]
fn constant_range_bound_requests_its_checked_instance() -> Result<(), alloc::string::String> {
    let mut world = World::new();
    let bound = world.konst("LIMIT", "u32", "7");
    let item = world.konst("MATCH", "u32", "match 3u32 { 0..=LIMIT => 1, _ => 0 }");
    world.build().map_err(|(key, why)| alloc::format!("body {:#x}: {why:?}", key.0))?;
    // The fixture declares free constants. Supply the row an inherent constant
    // on a generic impl would have, then inspect the request before settlement.
    let checked = &mut world.tables.bodies.iter_mut().find(|b| b.key == item).ok_or("missing MATCH body")?.checked;
    let &[pat] = checked.pat_defs.column::<0>() else { return Err("expected one constant bound".into()) };
    let type_error = |e: blaze_typeck::CheckError| alloc::format!("{e:?}");
    let arg = checked.types.intern(PNode::Bool).map_err(type_error)?;
    let args = checked.types.intern_list(&[arg]).map_err(type_error)?;
    checked.pat_const_args.push((pat, args));

    let alloc = heap();
    let mut ground = PortableTys::new_in(alloc);
    let mut layouts = Layouts::new_in(alloc);
    let mut codes = Codes::new_in(alloc);
    let result = crate::value_of(&world, &mut layouts, &mut codes, item, List::EMPTY, &mut ground, Limits::DEFAULT, alloc)
        .map_err(|e| alloc::format!("{e:?}"))?;
    let Answer::Need(Need { kind: NeedKind::Value, item, args }) = result else {
        return Err("expected a constant request".into());
    };
    assert_eq!(item, bound);
    let view = ground.view();
    let &[ty] = view.list(args).map_err(type_error)? else { return Err("expected one grounded argument".into()) };
    assert_eq!(view.node(ty).map_err(type_error)?, PNode::Bool);
    Ok(())
}

/// Converted on attachment, checked only after all declarations have been installed.
struct PendingBody {
    text: String,
    body: Guarded<'static, TypeckBody>,
    tys: PortableTys<'static>,
    lits: LitTable,
}

/// A body's literals' written texts, owned; lent as [`crate::Lits`].
struct LitTable {
    text: String,
    exprs: (cap::Vec<ExprId>, cap::Vec<Range>),
    pats: (cap::Vec<PatId>, cap::Vec<Range>),
}

impl Drop for LitTable {
    fn drop(&mut self) {
        let alloc = heap();
        replace_linear(&mut self.exprs.0, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.exprs.1, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.pats.0, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.pats.1, cap::Vec::new()).drop_with(alloc);
    }
}

impl LitTable {
    /// Every literal of `body` read from `view`, where it was written: the item's text or an
    /// expansion's (`View::text_at`), never at the body's site ranges.
    fn of(view: &View<'_>, body: &TypeckBody) -> Result<LitTable, Skip> {
        let mut t = LitTable {
            text: String::new_in(heap()),
            exprs: (cap::Vec::new(), cap::Vec::new()),
            pats: (cap::Vec::new(), cap::Vec::new()),
        };
        let put = |text: &mut String, s: &str| -> Result<Range, Skip> {
            let start = u32::from_usize(text.len()).ok_or(Skip::Open)?;
            let len = u32::from_usize(s.len()).ok_or(Skip::Open)?;
            let end = start.checked_add(len).ok_or(Skip::Open)?;
            text.push_str(s);
            Ok(Range { start, end })
        };
        for (i, e) in body.exprs.iter().enumerate() {
            if let blaze_typeck::Expr::Lit(_) = e {
                let id = ExprId(u32::from_usize(i).ok_or(Skip::Open)?);
                let source = if body.source_exprs.is_empty() { id } else { *body.source_exprs.get(i).ok_or(Skip::Open)? };
                let range = view.expr_range(source).map_err(|e| Skip::Convert(Refused::Bad(e)))?;
                let s = view.text_at(range).map_err(|e| Skip::Convert(Refused::Text(e)))?;
                let r = put(&mut t.text, s)?;
                with alloc = heap() { t.exprs.0.push(id); }
                with alloc = heap() { t.exprs.1.push(r); }
            }
        }
        for (i, p) in body.pats.iter().enumerate() {
            if let blaze_typeck::Pat::Lit(_) | blaze_typeck::Pat::NegLit(_) = p {
                let id = PatId(u32::from_usize(i).ok_or(Skip::Open)?);
                let source = if body.source_pats.is_empty() { id } else { *body.source_pats.get(i).ok_or(Skip::Open)? };
                let range = view.pat_range(source).map_err(|e| Skip::Convert(Refused::Bad(e)))?;
                let s = view.text_at(range).map_err(|e| Skip::Convert(Refused::Text(e)))?;
                let r = put(&mut t.text, s)?;
                with alloc = heap() { t.pats.0.push(id); }
                with alloc = heap() { t.pats.1.push(r); }
            }
        }
        Ok(t)
    }

    fn lend(&self) -> crate::Lits<'_> {
        crate::Lits { text: &self.text, exprs: (&self.exprs.0, &self.exprs.1), pats: (&self.pats.0, &self.pats.1) }
    }
}

struct AdtRow {
    key: ItemKey,
    kind: AdtKind,
    variants: cap::Vec<Variant>,
    fields: cap::Vec<Field>,
}

impl Drop for AdtRow {
    fn drop(&mut self) {
        replace_linear(&mut self.variants, cap::Vec::new()).drop_with(heap());
        replace_linear(&mut self.fields, cap::Vec::new()).drop_with(heap());
    }
}

/// Private ownership keeps the fixture's public fields independently movable.
struct WorldTables {
    names: cap::Vec<(String, ItemKey)>,
    adt_names: cap::Vec<(String, ItemKey)>,
    adts: cap::Vec<AdtRow>,
    reprs: cap::Vec<(ItemKey, IntRepr)>,
    packed: cap::Vec<ItemKey>,
    discs: cap::Vec<((ItemKey, u32), ItemKey)>,
    kinds: cap::Vec<(ItemKey, FnKind)>,
    effects: cap::Vec<(ItemKey, EffectRow, ConstUsingCaps)>,
    texts: cap::Vec<(ItemKey, String)>,
    bodies: cap::Vec<Body>,
    store: cap::Vec<ConstRecord<Alloc<'static>>>,
    /// Attached ZIR converted to the checker form, with owned text and literal spellings.
    lowered: cap::Vec<(ItemKey, Result<PendingBody, Skip>)>,
    /// ADTs declared with a `Drop` impl ([`World::drop_impl_on`]).
    drop_impls: cap::Vec<ItemKey>,
    /// Trait-method resolution rows for [`ConstWorld::resolve`]: `(trait_fn, self_adt, impl_fn)`.
    resolves: cap::Vec<(ItemKey, ItemKey, ItemKey)>,
    /// The statics declared ([`ConstWorld::is_static`]).
    statics: cap::Vec<ItemKey>,
    /// The ADTs standing for core's `UnsafeCell` ([`World::unsafe_cell_is`]).
    cells: cap::Vec<ItemKey>,
    /// The text of each field and variant name declared by [`World::strukt`] and
    /// [`World::enum_`]: what [`TypeNames`](blaze_build::type_name::TypeNames) gives.
    name_texts: cap::Vec<(Name, String)>,
    /// `#[rustc_const_unstable(feature = .., implied_by = ..)]` gates on callees.
    const_unstable: cap::Vec<(ItemKey, Name, Option<Name>)>,
    /// `#[rustc_allow_const_fn_unstable(..)]` allowances on caller bodies.
    allow_const_fn_unstable: cap::Vec<(ItemKey, Name)>,
    /// Crate-level `#![feature(..)]` names enabled in this world.
    crate_features: cap::Vec<Name>,
    failures: cap::Vec<(ItemKey, Skip)>,
}

impl Drop for WorldTables {
    fn drop(&mut self) {
        let alloc = heap();
        replace_linear(&mut self.names, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.adt_names, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.adts, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.reprs, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.packed, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.discs, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.kinds, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.effects, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.texts, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.bodies, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.store, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.lowered, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.drop_impls, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.resolves, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.statics, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.cells, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.name_texts, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.const_unstable, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.allow_const_fn_unstable, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.crate_features, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.failures, cap::Vec::new()).drop_with(alloc);
    }
}

/// The test world (see the module).
pub struct World {
    pub fx: Fx,
    blaze_edition: Option<BlazeEdition>,
    option_adt: Option<ItemKey>,
    /// Fixtures can model the residual instantiation of `Result` as a separate enum.
    pub(crate) result_adt: Option<ItemKey>,
    /// A predicate resolved by owner and expression, independent of its spelling.
    pub requires: Option<(ItemKey, ExprId, ItemKey)>,
    tables: WorldTables,
    pub limits: Limits,
    #[cfg(test)]
    pub(crate) record_lookups: core::cell::Cell<usize>,
    /// The ADT standing for core's `ManuallyDrop` ([`World::manually_drop_is`]).
    manually_drop: Option<ItemKey>,
    /// The fixture's answer for `FnOnce::call_once`.
    pub(crate) fn_once: FnTraitMethod,
    /// The fixture's answer for `Deref::deref` and `DerefMut::deref_mut`.
    pub(crate) deref: FnTraitMethod,
    pub(crate) deref_mut: FnTraitMethod,
    /// Layout facts need the target even while evaluation has taken the unit.
    ptr_bytes: u8,
    /// The unit's ground table and layouts, kept between evaluations.
    unit: Option<(PortableTys<'static>, Layouts<Alloc<'static>>, Codes<Alloc<'static>>)>,
    /// Whether [`TypeNames::field_name`](blaze_build::type_name::TypeNames::field_name) answers
    /// (default `true`); `false` stands for a world that holds no field text.
    pub field_names_known: bool,
    /// Whether this fixture crate enables `#![feature(staged_api)]`.
    staged_api: bool,
}

/// A const or a static.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value {
    Const,
    Static(Mutbl),
}

/// Why a lowered item or body did not join the world.
#[derive(Debug)]
pub enum Skip {
    /// A ZIR row or text range is malformed.
    Open,
    /// The item has generic parameters: no instantiation is named.
    Generic,
    /// A signature form this world does not declare, named.
    Signature(&'static str),
    /// `to_typeck` refused a written type or a body form.
    Convert(Refused),
    /// The name is declared twice in the world (the census's worlds are per file and flat).
    Duplicate,
    /// The checker failed.
    Check(blaze_typeck::CheckError),
    /// The checker asked the world a question it could not answer.
    WorldMissed,
    /// The checker's first diagnostic and its item-relative range.
    Diag(blaze_typeck::DiagCode, blaze_typeck::Range),
}

impl Default for World {
    fn default() -> World {
        World::new()
    }
}

fn hash_text(text: &str) -> ContentId {
    let mut h = Hasher::new("blaze-consteval fixture text");
    h.update(text.as_bytes());
    h.finish()
}

impl World {
    pub fn new() -> World {
        World {
            fx: Fx::new(),
            blaze_edition: None,
            option_adt: None,
            result_adt: None,
            requires: None,
            tables: WorldTables {
                names: cap::Vec::new(),
                adt_names: cap::Vec::new(),
                adts: cap::Vec::new(),
                reprs: cap::Vec::new(),
                packed: cap::Vec::new(),
                discs: cap::Vec::new(),
                kinds: cap::Vec::new(),
                effects: cap::Vec::new(),
                texts: cap::Vec::new(),
                bodies: cap::Vec::new(),
                store: cap::Vec::new(),
                lowered: cap::Vec::new(),
                drop_impls: cap::Vec::new(),
                resolves: cap::Vec::new(),
                statics: cap::Vec::new(),
                cells: cap::Vec::new(),
                name_texts: cap::Vec::new(),
                const_unstable: cap::Vec::new(),
                allow_const_fn_unstable: cap::Vec::new(),
                crate_features: cap::Vec::new(),
                failures: cap::Vec::new(),
            },
            limits: Limits::DEFAULT,
            #[cfg(test)]
            record_lookups: core::cell::Cell::new(0),
            manually_drop: None,
            fn_once: FnTraitMethod::Absent,
            deref: FnTraitMethod::Absent,
            deref_mut: FnTraitMethod::Absent,
            ptr_bytes: 8,
            unit: None,
            field_names_known: true,
            staged_api: false,
        }
    }

    /// Set the package policy for pending checks and const evaluation. Defaults to Rust rules.
    pub fn blaze_edition(&mut self, edition: BlazeEdition) {
        self.blaze_edition = Some(edition);
        self.clear_records();
    }

    /// Give a function a known effect row and capability requirements.
    pub fn fn_effects(&mut self, item: ItemKey, row: EffectRow, caps: ConstUsingCaps) {
        let caps = blaze_typeck::effect_row::const_using_caps(row.base(), caps);
        if let Some(entry) = self.tables.effects.iter_mut().find(|entry| entry.0 == item) {
            *entry = (item, row, caps);
        } else {
            with alloc = heap() { self.tables.effects.push((item, row, caps)); }
        }
        self.clear_records();
    }

    /// Register a concrete `Try::branch` and its `ControlFlow<Break, Continue>` patterns.
    pub fn try_branch(&mut self, branch: ItemKey, control_flow: ItemKey) {
        self.fx.lang_def(LangItem::TryTraitBranch, Def::Fn(branch));
        for (lang, variant) in [(LangItem::ControlFlowContinue, 0), (LangItem::ControlFlowBreak, 1)] {
            self.fx.lang_def(lang, Def::Ctor { adt: control_flow, variant, kind: CtorKind::Tuple });
        }
    }

    /// An inherent `str` method with receiver `raw: &str` and no const qualifier.
    pub fn str_method(&mut self, name: &str, out: &str, body: &str) -> ItemKey {
        let string = self.fx.ty(PNode::Str);
        let receiver = self.fx.r(Mutbl::Not, string);
        let output = self.ty(out);
        let imp = self.fx.imp("impl str", 0, string, None, &[], no_clauses());
        let item = self.fx.impl_fn(imp, name, true, &[receiver], output);
        self.declare(name, item);
        with alloc = heap() {
            self.tables.kinds.push((item, FnKind::NotConst));
            self.tables.texts.push((item, format_in!(heap(), "fn {name}(raw: &str) -> {out} {body}")));
        }
        item
    }

    fn name_text_known(&mut self, text: &str) {
        let name = Name::of(text);
        if !self.tables.name_texts.iter().any(|(n, _)| *n == name) {
            with alloc = heap() { self.tables.name_texts.push((name, String::from_str_in(text, heap()))); }
        }
    }

    /// ADT `adt` has a `Drop` impl (`impl Drop for ADT`; by E0367 an impl for the ADT's
    /// generic parameters, so it applies at every argument).
    pub fn drop_impl_on(&mut self, adt: ItemKey) {
        with alloc = heap() { self.tables.drop_impls.push(adt); }
    }

    /// Give a fixture struct byte-packed fields, as in core's unaligned pointer wrapper.
    pub fn packed_is(&mut self, adt: ItemKey) {
        with alloc = heap() { self.tables.packed.push(adt); }
    }

    /// ADT `adt` is core's `ManuallyDrop` (`#[lang = "manually_drop"]`) in this world.
    pub fn manually_drop_is(&mut self, adt: ItemKey) {
        self.manually_drop = Some(adt);
    }

    /// Marks `callee` with `#[rustc_const_unstable(feature = feature, implied_by = implied_by)]`.
    pub fn set_const_unstable(&mut self, callee: ItemKey, feature: &str, implied_by: Option<&str>) {
        self.tables.const_unstable.retain_mut(|(k, _, _)| *k != callee);
        with alloc = heap() { self.tables.const_unstable.push((callee, Name::of(feature), implied_by.map(Name::of))); }
    }

    /// Adds `#[rustc_allow_const_fn_unstable(feature)]` to `caller`.
    pub fn allow_const_fn_unstable(&mut self, caller: ItemKey, feature: &str) {
        with alloc = heap() { self.tables.allow_const_fn_unstable.push((caller, Name::of(feature))); }
    }

    /// Enables `#![feature(feature)]` on this world's crate.
    pub fn enable_feature(&mut self, feature: &str) {
        let n = Name::of(feature);
        if !self.tables.crate_features.contains(&n) {
            with alloc = heap() { self.tables.crate_features.push(n); }
        }
    }

    /// Enables or disables `#![feature(staged_api)]` on this world's crate.
    pub fn set_staged_api(&mut self, staged_api: bool) {
        self.staged_api = staged_api;
    }

    /// ADT `adt` is core's `UnsafeCell` (`#[lang = "unsafe_cell"]`) in this world: its repr
    /// hides its field's niche, and a type holding it by value is not `Freeze`.
    pub fn unsafe_cell_is(&mut self, adt: ItemKey) {
        with alloc = heap() { self.tables.cells.push(adt); }
    }

    /// Item `item` is `FnOnce::call_once` in this world ([`ConstWorld::fn_trait_method`]).
    pub fn fn_once_is(&mut self, item: ItemKey) {
        self.fn_once = FnTraitMethod::Found(item);
    }

    /// Item `item` is `Deref::deref` (`Not`) or `DerefMut::deref_mut` (`Mut`) in this world.
    pub fn deref_is(&mut self, mutbl: Mutbl, item: ItemKey) {
        match mutbl {
            Mutbl::Not => self.deref = FnTraitMethod::Found(item),
            Mutbl::Mut => self.deref_mut = FnTraitMethod::Found(item),
        }
    }

    /// Records that `trait_fn` resolved at `Self = self_adt` runs `impl_fn`.
    pub fn resolve_to(&mut self, trait_fn: ItemKey, self_adt: ItemKey, impl_fn: ItemKey) {
        with alloc = heap() { self.tables.resolves.push((trait_fn, self_adt, impl_fn)); }
    }

    /// The item declared as `name`, or the invalid key zero (Fx assigns only positive keys).
    pub fn key(&self, name: &str) -> ItemKey {
        self.tables.names.iter().find(|(n, _)| n == name).map_or(ItemKey(0), |&(_, k)| k)
    }

    // Hand-written fixture builders retain their infallible signatures. Invalid declarations
    // become checker error nodes and prevent evaluation, with the cause retained for build().
    fn invalid_declaration(&mut self, why: Skip) -> ItemKey {
        with alloc = heap() { self.tables.failures.push((ItemKey(0), why)); }
        ItemKey(0)
    }

    /// The type written `text` (`u8`, `[i32; 4]`, `&[u8]`, a declared ADT) in the world's table.
    pub fn ty(&mut self, text: &str) -> PTy {
        match self.try_ty(text) {
            Ok(t) => t,
            Err(why) => {
                self.invalid_declaration(why);
                self.fx.ty(PNode::Error)
            }
        }
    }

    fn try_ty(&mut self, text: &str) -> Result<PTy, Skip> {
        let alloc = heap();
        // A written type is lowered in a body: a `let`'s.
        let probe = format_in!(alloc, "const T: () = {{ let _x: {text}; }};");
        let lowered = lower_body(&probe, Edition::E2024, &mut NoCfg, &mut blaze_zir::body::NoModule, alloc).map_err(|_| Skip::Open)?;
        let view = lowered.view();
        let mut tys = PortableTys::new_in(alloc);
        let body = with alloc = alloc {
            to_typeck(&view, ItemKey(0), &mut tys, &mut Names { adts: &self.tables.adt_names }).map_err(Skip::Convert)?
        };
        let t = body
            .stmts
            .iter()
            .find_map(|s| match s {
                blaze_typeck::Stmt::Let { ty, .. } => *ty,
                blaze_typeck::Stmt::Expr { .. } | blaze_typeck::Stmt::Item => None,
            })
            .ok_or(Skip::Signature("missing written fixture type"))?;
        self.fx.t.copy_from(tys.view(), t, None).map_err(Skip::Check)
    }

    fn declare(&mut self, name: &str, k: ItemKey) {
        with alloc = heap() { self.tables.names.push((String::from_str_in(name, heap()), k)); }
    }

    /// `const NAME: TY = BODY;`
    pub fn konst(&mut self, name: &str, ty: &str, body: &str) -> ItemKey {
        let t = self.ty(ty);
        let k = self.fx.func(&format_in!(heap(), "const {name}"), 0, &[], t, no_clauses());
        self.fx.set_const_initializer(k);
        self.fx.use_path(name, Def::Const(k));
        self.declare(name, k);
        with alloc = heap() { self.tables.kinds.push((k, FnKind::NotConst)); }
        with alloc = heap() { self.tables.texts.push((k, format_in!(heap(), "const {name}: {ty} = {body};"))); }
        k
    }

    /// `const NAME: TY = BODY;` as a member of an `impl<const PARAM: PARAM_TY>`: the constant
    /// has one generic parameter, a const one, at index 0, which `PARAM` in the body names
    /// (`const LAP: usize = CAP + 1;` of `impl<T, const CAP: usize>`, with the type parameter
    /// left out). Evaluated at an argument with [`World::eval_at`].
    pub fn generic_konst(&mut self, name: &str, ty: &str, param: (&str, &str), body: &str) -> ItemKey {
        let t = self.ty(ty);
        let pt = self.ty(param.1);
        let k = self.fx.func(&format_in!(heap(), "const {name}"), 1, &[], t, no_clauses());
        self.fx.set_const_initializer(k);
        self.fx.const_param(k, 0, pt);
        self.fx.use_path(param.0, Def::TyParam(0));
        self.fx.use_path(name, Def::Const(k));
        self.declare(name, k);
        with alloc = heap() { self.tables.kinds.push((k, FnKind::NotConst)); }
        with alloc = heap() { self.tables.texts.push((k, format_in!(heap(), "const {name}: {ty} = {body};"))); }
        k
    }

    /// `static NAME: TY = BODY;`
    pub fn stat(&mut self, name: &str, ty: &str, body: &str) -> ItemKey {
        let t = self.ty(ty);
        let k = self.fx.func(&format_in!(heap(), "static {name}"), 0, &[], t, no_clauses());
        self.fx.set_const_initializer(k);
        self.fx.use_path(name, Def::Static(k, Mutbl::Not));
        self.declare(name, k);
        with alloc = heap() { self.tables.statics.push(k); }
        with alloc = heap() { self.tables.kinds.push((k, FnKind::NotConst)); }
        with alloc = heap() { self.tables.texts.push((k, format_in!(heap(), "static {name}: {ty} = {body};"))); }
        k
    }

    /// `static mut NAME: TY = BODY;`
    pub fn stat_mut(&mut self, name: &str, ty: &str, body: &str) -> ItemKey {
        let t = self.ty(ty);
        let k = self.fx.func(&format_in!(heap(), "static mut {name}"), 0, &[], t, no_clauses());
        self.fx.set_const_initializer(k);
        self.fx.use_path(name, Def::Static(k, Mutbl::Mut));
        self.declare(name, k);
        with alloc = heap() { self.tables.statics.push(k); }
        with alloc = heap() { self.tables.kinds.push((k, FnKind::NotConst)); }
        with alloc = heap() { self.tables.texts.push((k, format_in!(heap(), "static mut {name}: {ty} = {body};"))); }
        k
    }

    /// `const fn NAME(PARAMS) -> OUT BODY`, `params` as `(name, type)`.
    pub fn const_fn(&mut self, name: &str, params: &[(&str, &str)], out: &str, body: &str) -> ItemKey {
        self.any_fn(name, params, out, body, FnKind::Const)
    }

    /// `fn NAME(PARAMS) -> OUT BODY`: no explicit const qualifier.
    pub fn plain_fn(&mut self, name: &str, params: &[(&str, &str)], out: &str, body: &str) -> ItemKey {
        self.any_fn(name, params, out, body, FnKind::NotConst)
    }

    fn any_fn(&mut self, name: &str, params: &[(&str, &str)], out: &str, body: &str, kind: FnKind) -> ItemKey {
        let mut inputs = scratch_vec(heap());
        with alloc = heap() { inputs.extend_from_iter(params.iter().map(|&(_, t)| self.ty(t))); }
        let o = self.ty(out);
        let k = self.fx.func(name, 0, &inputs, o, no_clauses());
        self.declare(name, k);
        with alloc = heap() { self.tables.kinds.push((k, kind)); }
        let c = if kind == FnKind::Const { "const " } else { "" };
        let mut text = format_in!(heap(), "{c}fn {name}(");
        for (i, &(n, t)) in params.iter().enumerate() {
            let sep = if i == 0 { "" } else { ", " };
            blaze_own::format_into!(&mut text, "{sep}{n}: {t}");
        }
        blaze_own::format_into!(&mut text, ") -> {out} {body}");
        with alloc = heap() { self.tables.texts.push((k, text)); }
        k
    }

    /// `const fn NAME(PARAMS) -> OUT BODY` whose kind the world does not hold yet
    /// (`FnKind::Missing(fact)`): a call of it is refused as `Refusal::FnFact`.
    pub fn unread_fn(&mut self, name: &str, params: &[(&str, &str)], out: &str, body: &str, fact: crate::Fact) -> ItemKey {
        let k = self.any_fn(name, params, out, body, FnKind::Const);
        self.set_kind(name, FnKind::Missing(fact));
        k
    }

    /// The world now answers `name`'s kind as `kind` (a fact read after a first evaluation).
    pub fn set_kind(&mut self, name: &str, kind: FnKind) {
        let k = self.key(name);
        match self.tables.kinds.iter_mut().find(|(x, _)| *x == k) {
            Some(row) => row.1 = kind,
            None => with alloc = heap() { self.tables.kinds.push((k, kind)); },
        }
    }

    /// An intrinsic `name` with `own` type parameters (`size_of::<T>()`), its inputs and output.
    pub fn intrinsic(&mut self, name: &str, own: u32, inputs: &[PTy], out: PTy, what: Intrinsic) -> ItemKey {
        let k = self.fx.func(name, own, inputs, out, no_clauses());
        self.declare(name, k);
        with alloc = heap() { self.tables.kinds.push((k, FnKind::Intrinsic(what))); }
        k
    }

    /// A `#[rustc_intrinsic]` fn `name` the table does not hold (`FnKind::UnknownIntrinsic`).
    pub fn unknown_intrinsic(&mut self, name: &str, own: u32, inputs: &[PTy], out: PTy) -> ItemKey {
        let k = self.fx.func(name, own, inputs, out, no_clauses());
        self.declare(name, k);
        with alloc = heap() { self.tables.kinds.push((k, FnKind::UnknownIntrinsic)); }
        k
    }

    /// A panic entry `name(msg: &str) -> !` (core's `panic_display` and kin, which `panic!`
    /// expands to).
    pub fn panic_fn(&mut self, name: &str, arg: &str) -> ItemKey {
        let a = self.ty(arg);
        let never = self.fx.ty(PNode::Never);
        let k = self.fx.func(name, 0, &[a], never, no_clauses());
        self.declare(name, k);
        with alloc = heap() { self.tables.kinds.push((k, FnKind::Panic)); }
        k
    }

    /// `struct NAME { fields }`, fields as `(name, type)`.
    pub fn strukt(&mut self, name: &str, fields: &[(&str, &str)]) -> ItemKey {
        let mut tys = scratch_vec(heap());
        with alloc = heap() { tys.extend_from_iter(fields.iter().map(|&(n, t)| (n, self.ty(t)))); }
        self.strukt_typed(name, &tys).unwrap_or_else(|why| self.invalid_declaration(why))
    }

    fn strukt_typed(&mut self, name: &str, tys: &[(&str, PTy)]) -> Result<ItemKey, Skip> {
        let len = u32::from_usize(tys.len()).ok_or(Skip::Signature("too many fields"))?;
        let k = self.fx.strukt(name, 0, tys);
        for &(n, _) in tys {
            self.name_text_known(n);
        }
        let v = Variant { key: k, name: Name::of(name), ctor: CtorKind::Braces, is_cold: false, fields: List { start: 0, len } };
        let mut row = AdtRow { key: k, kind: AdtKind::Struct, variants: cap::Vec::new(), fields: cap::Vec::new() };
        with alloc = heap() {
            row.fields.extend_from_iter(tys.iter().map(|&(n, ty)| Field { name: Name::of(n), ty }));
            row.variants.push(v);
            self.tables.adts.push(row);
        }
        with alloc = heap() { self.tables.adt_names.push((String::from_str_in(name, heap()), k)); }
        self.declare(name, k);
        Ok(k)
    }

    /// `#[repr(REPR)] enum NAME { V(fields) = DISC, .. }`: each variant `(name, field types,
    /// explicit discriminant text)`.
    pub fn enum_(&mut self, name: &str, repr: Option<&str>, variants: &[(&str, &[&str], Option<&str>)]) -> ItemKey {
        let mut shaped = scratch_vec(heap());
        with alloc = heap() {
            for &(n, fs, _) in variants {
                let mut ts = scratch_vec(heap());
                ts.extend_from_iter(fs.iter().map(|t| self.ty(t)));
                shaped.push((n, ts));
            }
        }
        let k = match repr.map(integer_repr).transpose().and_then(|r| self.enum_typed(name, r, &shaped)) {
            Ok(k) => k,
            Err(why) => return self.invalid_declaration(why),
        };
        // enum_typed checked the variant and flattened field counts.
        for (i, &(vname, _, disc)) in (0..u32::MAX).zip(variants) {
            if let Some(d) = disc {
                let rt = repr.unwrap_or("isize");
                let dk = self.konst(&format_in!(heap(), "{name}_{vname}_DISC"), rt, d);
                with alloc = heap() { self.tables.discs.push(((k, i), dk)); }
            }
        }
        k
    }

    /// An enum of variants `(name, field types)` (tuple variants), its `repr` integer.
    fn enum_typed<T: core::ops::Deref<Target = cap::Vec<PTy>>>(
        &mut self, name: &str, repr: Option<IntRepr>, variants: &[(&str, T)],
    ) -> Result<ItemKey, Skip> {
        // Fx also uses u32 list coordinates. Bound both dimensions before handing it the rows.
        u32::from_usize(variants.len()).ok_or(Skip::Signature("too many variants"))?;
        let mut count = 0u32;
        for (_, ts) in variants {
            let len = u32::from_usize(ts.len()).ok_or(Skip::Signature("too many variant fields"))?;
            count = count.checked_add(len).ok_or(Skip::Signature("too many enum fields"))?;
        }
        let mut shaped = scratch_vec(heap());
        with alloc = heap() { shaped.extend_from_iter(variants.iter().map(|(n, t)| (*n, t.as_slice()))); }
        let (k, vkeys) = self.fx.enum_(name, 0, &shaped);
        let mut row = AdtRow { key: k, kind: AdtKind::Enum, variants: cap::Vec::new(), fields: cap::Vec::new() };
        if vkeys.len() != variants.len() {
            return Err(Skip::WorldMissed);
        }
        for (i, ((vname, ts), key)) in (0..u32::MAX).zip(variants.iter().zip(vkeys)) {
            self.name_text_known(vname);
            let Ok(start) = u32::try_from(row.fields.len()) else { return Err(Skip::Signature("too many enum fields")) };
            let Ok(len) = u32::try_from(ts.len()) else { return Err(Skip::Signature("too many variant fields")) };
            let ctor = if ts.is_empty() { CtorKind::Unit } else { CtorKind::Tuple };
            with alloc = heap() {
                for (j, &ty) in (0..len).zip(ts.iter()) {
                    row.fields.push(Field { name: Name::of_index(j), ty });
                }
                row.variants.push(Variant { key, name: Name::of(vname), ctor, is_cold: false, fields: List { start, len } });
            }
            if !ts.is_empty() {
                with alloc = heap() { self.tables.kinds.push((key, FnKind::Ctor { adt: k, variant: i })); }
            }
        }
        if let Some(r) = repr {
            with alloc = heap() { self.tables.reprs.push((k, r)); }
        }
        if name == "Option" {
            self.option_adt = Some(k);
        } else if name == "Result" {
            self.result_adt = Some(k);
        }
        with alloc = heap() { self.tables.adts.push(row); }
        with alloc = heap() { self.tables.adt_names.push((String::from_str_in(name, heap()), k)); }
        self.declare(name, k);
        Ok(k)
    }

    /// Check all declarations. Retain failures to block evaluation and report the first.
    pub fn build(&mut self) -> Result<(), &(ItemKey, Skip)> {
        self.check_declarations();
        match self.tables.failures.first() {
            Some(failure) => Err(failure),
            None => Ok(()),
        }
    }

    #[cfg(test)]
    #[track_caller]
    pub(crate) fn assert_build(&mut self) {
        if let Err((key, why)) = self.build() {
            panic!("body {:#x}: {why:?}", key.0);
        }
    }

    /// Check pending bodies and take all failures, leaving successful bodies available for evaluation.
    pub fn try_build(&mut self) -> FixtureIter<(ItemKey, Skip)> {
        self.check_declarations();
        FixtureIter::new(replace_linear(&mut self.tables.failures, cap::Vec::new()))
    }

    fn check_declarations(&mut self) {
        self.fx.finish();
        let alloc = heap();
        self.tables.texts.reverse();
        while let Some((key, text)) = self.tables.texts.pop() {
            let checked = lower_body(&text, Edition::E2024, &mut NoCfg, &mut blaze_zir::body::NoModule, alloc)
                .map_err(|_| Skip::Open)
                .and_then(|lowered| self.check_body(key, &lowered.view()));
            if let Err(why) = checked {
                with alloc = alloc { self.tables.failures.push((key, why)); }
            }
        }
        self.tables.lowered.reverse();
        while let Some((key, pending)) = self.tables.lowered.pop() {
            if let Err(why) = pending.and_then(|body| self.check_pending(key, body)) {
                with alloc = alloc { self.tables.failures.push((key, why)); }
            }
        }
    }

    fn check_body(&mut self, key: ItemKey, view: &View<'_>) -> Result<(), Skip> {
        let body = self.convert_body(key, view)?;
        self.check_pending(key, body)
    }

    fn convert_body(&self, key: ItemKey, view: &View<'_>) -> Result<PendingBody, Skip> {
        let alloc = heap();
        let text = String::from_str_in(view.item(), alloc);
        let mut tys = PortableTys::new_in(alloc);
        let body = with alloc = alloc {
            to_typeck(view, key, &mut tys, &mut Names { adts: &self.tables.adt_names }).map_err(Skip::Convert)?
        };
        let lits = LitTable::of(view, &body)?;
        Ok(PendingBody { text, body, tys, lits })
    }

    fn check_pending(&mut self, key: ItemKey, pending: PendingBody) -> Result<(), Skip> {
        let alloc = heap();
        let PendingBody { text, body, tys, lits } = pending;
        let checked = {
            let mut bv = body.view(tys.view());
            bv.blaze_edition = self.blaze_edition;
            let mut cx = InferCtx::new_in(alloc);
            match check(&bv, &self.fx, &mut cx, &Needs::new_in(alloc), alloc) {
                Ok(blaze_typeck::Outcome::Done(c)) => c,
                Ok(blaze_typeck::Outcome::Need(_)) => return Err(Skip::WorldMissed),
                Err(e) => return Err(Skip::Check(e)),
            }
        };
        if let Some(d) = checked.diags.first() {
            return Err(Skip::Diag(d.code, d.at));
        }
        with alloc = heap() {
            self.tables.bodies.push(Body {
                key, blaze_edition: self.blaze_edition, hash: hash_text(&text), text, body, tys, checked, lits,
            });
        }
        Ok(())
    }

    /// A type written in ZIR, in the world's table.
    fn written(&mut self, v: &View<'_>, t: TypeId) -> Result<PTy, Skip> {
        let mut tys = PortableTys::new_in(heap());
        let p = Names { adts: &self.tables.adt_names }.ty(v, t, &mut tys).map_err(Skip::Convert)?;
        self.fx.t.copy_from(tys.view(), p, None).map_err(Skip::Check)
    }

    fn fresh(&self, name: &str) -> Result<(), Skip> {
        if self.tables.names.iter().any(|(n, _)| n == name) { Err(Skip::Duplicate) } else { Ok(()) }
    }

    /// Declares the const or static whose lowered signature is `sig`: its value is attached
    /// later ([`World::attach`]).
    pub fn declare_value(&mut self, value: Value, name: &str, sig: &View<'_>) -> Result<ItemKey, Skip> {
        if sig.list(head::GENERICS).len != 0 {
            return Err(Skip::Generic);
        }
        // `const _` (the Reference, "Constant items": "Unnamed constant") names nothing: it is
        // never a duplicate and no path reaches it. The outline gives it no name ("").
        let named = !matches!(name, "_" | "");
        if named {
            self.fresh(name)?;
        }
        let t = sig.head_opt(head::TY).ok_or(Skip::Signature("a const or static with no written type"))?;
        let t = self.written(sig, TypeId(t))?;
        let (label, def) = match value {
            Value::Const => ("const", None),
            Value::Static(m) => ("static", Some(m)),
        };
        let k = self.fx.func(&format_in!(heap(), "{label} {name}"), 0, &[], t, no_clauses());
        self.fx.set_const_initializer(k);
        if def.is_some() {
            with alloc = heap() { self.tables.statics.push(k); }
        }
        if named {
            self.fx.use_path(name, def.map_or(Def::Const(k), |m| Def::Static(k, m)));
            self.declare(name, k);
        }
        with alloc = heap() { self.tables.kinds.push((k, FnKind::NotConst)); }
        Ok(k)
    }

    /// An anonymous constant of type `ty` (an array length: `usize`), its value attached later.
    pub fn declare_anon(&mut self, ty: PNode) -> ItemKey {
        let t = self.fx.ty(ty);
        // Every anonymous constant contributes one kind row.
        let n = self.tables.kinds.len();
        let k = self.fx.func(&format_in!(heap(), "anon const {n}"), 0, &[], t, no_clauses());
        self.fx.set_const_initializer(k);
        with alloc = heap() { self.tables.kinds.push((k, FnKind::NotConst)); }
        k
    }

    /// Declares the fn whose lowered signature is `sig`; `konst`: a `const fn`.
    pub fn declare_fn(&mut self, name: &str, sig: &View<'_>) -> Result<ItemKey, Skip> {
        if sig.list(head::GENERICS).len != 0 {
            return Err(Skip::Generic);
        }
        self.fresh(name)?;
        let mut inputs = scratch_vec(heap());
        for &row in sig.rows(sig.list(head::PARAMS)).map_err(|_| Skip::Open)? {
            let p = Param::decode(row).map_err(|_| Skip::Open)?;
            if p.self_kind != SelfKind::No {
                return Err(Skip::Signature("a `self` parameter"));
            }
            let t = p.ty.ok_or(Skip::Signature("a parameter with no type"))?;
            with alloc = heap() { inputs.push(self.written(sig, t)?); }
        }
        let out = match sig.head_opt(head::TY) {
            Some(t) => self.written(sig, TypeId(t))?,
            None => {
                let unit = self.fx.list(&[]);
                self.fx.ty(PNode::Tuple(unit))
            }
        };
        let konst = *sig.head.get(head::FLAGS).ok_or(Skip::Open)? & blaze_zir::body::machine::sig::CONST != 0;
        let k = self.fx.func(name, 0, &inputs, out, no_clauses());
        self.declare(name, k);
        with alloc = heap() { self.tables.kinds.push((k, if konst { FnKind::Const } else { FnKind::NotConst })); }
        Ok(k)
    }

    /// Declares the struct or enum whose lowered signature is `sig`: for an enum, each
    /// explicit discriminant's range in the item's text and the constant declared for it, whose
    /// value is attached later.
    pub fn declare_adt(&mut self, name: &str, is_enum: bool, sig: &View<'_>) -> Result<FixtureIter<(ZirRange, ItemKey)>, Skip> {
        if sig.list(head::GENERICS).len != 0 {
            return Err(Skip::Generic);
        }
        self.fresh(name)?;
        let bad = |_| Skip::Open;
        let rows = sig.rows(sig.list(head::FIELDS)).map_err(bad)?;
        if !is_enum {
            let mut fs = scratch_vec(heap());
            for (i, &row) in rows.iter().enumerate() {
                let f = LField::decode(row).map_err(bad)?;
                let n = match f.name {
                    Some(n) => String::from_str_in(sig.name_text(n).map_err(|_| Skip::Open)?, heap()),
                    None => format_in!(heap(), "{i}"),
                };
                with alloc = heap() { fs.push((n, self.written(sig, f.ty)?)); }
            }
            let mut fields = scratch_vec(heap());
            with alloc = heap() { fields.extend_from_iter(fs.iter().map(|(n, t)| (n.as_str(), *t))); }
            self.strukt_typed(name, &fields)?;
            return Ok(FixtureIter::new(cap::Vec::new()));
        }
        let repr = match sig.head_opt(head::REPR) {
            None => None,
            Some(r) => {
                let a = sig.attr(sig.row(blaze_zir::body::form::RowIdx(r)).map_err(bad)?).map_err(bad)?;
                let args = sig.text_at(a.args).map_err(|_| Skip::Open)?;
                let inner = args.trim().trim_start_matches('(').trim_end_matches(')').trim();
                Some(integer_repr(inner)?)
            }
        };
        let mut variants = scratch_vec(heap());
        let mut discs = scratch_vec(heap());
        for &row in rows {
            let v = LVariant::decode(row).map_err(bad)?;
            if v.shape == Shape::Record {
                return Err(Skip::Signature("a variant with named fields"));
            }
            let mut ts = scratch_vec(heap());
            for &f in sig.rows(v.fields).map_err(bad)? {
                with alloc = heap() { ts.push(self.written(sig, LField::decode(f).map_err(bad)?.ty)?); }
            }
            with alloc = heap() {
                variants.push((sig.name_text(v.name).map_err(|_| Skip::Open)?, ts));
                discs.push(v.discriminant.map(|c| sig.const_range(c)));
            }
        }
        let k = self.enum_typed(name, repr, &variants)?;
        let disc_ty = match repr.unwrap_or(IntRepr::Signed(IntTy::Isize)) {
            IntRepr::Signed(i) => PNode::Int(i),
            IntRepr::Unsigned(u) => PNode::Uint(u),
        };
        let mut out = scratch_vec(heap());
        for (i, d) in discs.iter_mut().enumerate() {
            let d = d.take();
            let Some(r) = d else { continue };
            // The range is given to `lower_anon_const` with the item's text: one of it, never of
            // an expansion (a signature expands nothing in place).
            let r = sig.item_relative(r.map_err(bad)?).ok_or(Skip::Signature("a discriminant made by a macro expansion"))?;
            let dk = self.declare_anon(disc_ty);
            with alloc = heap() { self.tables.discs.push(((k, u32::from_usize(i).ok_or(Skip::Open)?), dk)); }
            with alloc = heap() { out.push((r, dk)); }
        }
        Ok(FixtureIter::new(blaze_own::LinearGuard::dismiss(out)))
    }

    /// Converts the ZIR body and owns its text and literals as `key`'s value, checked
    /// by the next [`World::try_build`].
    pub fn attach(&mut self, key: ItemKey, body: &View<'_>) {
        let pending = self.convert_body(key, body);
        with alloc = heap() { self.tables.lowered.push((key, pending)); }
    }

    /// Evaluates `name` and everything it needs, storing each record: its record, or the
    /// refusal.
    pub fn eval(&mut self, name: &str) -> Result<&ConstRecord<Alloc<'static>>, ConstError<'static>> {
        let item = self.key(name);
        self.eval_item(item)
    }

    pub fn eval_item(&mut self, item: ItemKey) -> Result<&ConstRecord<Alloc<'static>>, ConstError<'static>> {
        self.eval_item_at(item, &[])
    }

    /// Evaluates `name`, a constant with const generic parameters of type `usize` only
    /// ([`World::generic_konst`]), at the arguments `usizes`, in order.
    pub fn eval_at(&mut self, name: &str, usizes: &[u64]) -> Result<&ConstRecord<Alloc<'static>>, ConstError<'static>> {
        let item = self.key(name);
        self.eval_item_at(item, usizes)
    }

    fn eval_item_at(&mut self, item: ItemKey, usizes: &[u64]) -> Result<&ConstRecord<Alloc<'static>>, ConstError<'static>> {
        let malformed = |what: &'static str| ConstError {
            constant: item, at: None, refusal: Refusal::Malformed { what },
        };
        if !self.tables.failures.is_empty() {
            return Err(malformed("fixture declarations failed"));
        }
        if item == ItemKey(0) {
            return Err(ConstError {
                constant: item, at: None, refusal: Refusal::Missing { what: "fixture item", item },
            });
        }
        let alloc = heap();
        // Restore the same ground table on every exit, including interning failures.
        let (mut ground, mut layout, mut codes) =
            self.unit.take().unwrap_or_else(|| (PortableTys::new_in(alloc), Layouts::with_ptr_bytes_in(self.ptr_bytes, alloc), Codes::new_in(alloc)));
        let ground_error = |error| ConstError {
            constant: item, at: None, refusal: crate::machine::ground_failure(error),
        };
        let result = (|| {
            let mut values = scratch_vec(alloc);
            for &n in usizes {
                let arg = ground.usize_value(n).map_err(ground_error)?;
                with alloc = alloc {
                    values.try_push(arg).map_err(|err| ConstError {
                        constant: item, at: None, refusal: crate::machine::scratch_failure(err.why),
                    })?;
                }
            }
            let args = ground.intern_list(&values).map_err(ground_error)?;
            let mut settle = Settle::new(Need { kind: NeedKind::Value, item, args }, 64, alloc);
            let mut last = None;
            // A repeatedly missing dependency may never increase the stack depth.
            let mut remaining = self.limits.steps;
            while settle.next().is_some() {
                remaining = remaining.checked_sub(1).ok_or(ConstError {
                    constant: item, at: None, refusal: Refusal::StepLimit { limit: self.limits.steps },
                })?;
                match settle.evaluate(&*self, &mut layout, &mut codes, &mut ground, self.limits)? {
                    Answer::Done(rec) => {
                        let key = rec.key;
                        if !self.tables.store.iter().any(|r| r.key == key) {
                            with alloc = heap() {
                                self.tables.store.try_push(rec).map_err(|err| ConstError {
                                    constant: item, at: None, refusal: crate::machine::scratch_failure(err.why),
                                })?;
                            }
                        }
                        last = Some(key);
                        settle.done();
                    }
                    Answer::Need(m) => settle.need(m)?,
                }
            }
            last.ok_or_else(|| malformed("fixture settlement produced no record"))
        })();
        self.unit = Some((ground, layout, codes));
        let key = result?;
        self.tables.store.iter().find(|r| r.key == key).ok_or_else(|| malformed("missing settled fixture record"))
    }

    /// Constant `name`'s record as code the builder emits reads it back (blaze-build's
    /// `read_back`): its record placed in memory, every scalar leaf of `ty` (a type of this
    /// world's table) loaded through the unit's `Layouts`, depth first.
    #[cfg(test)]
    pub fn read_back<T>(&mut self, name: &str, ty: PTy, inspect: impl FnOnce(&[u64]) -> T) -> Result<T, ReadBackFailure> {
        let alloc = heap();
        let key = self.eval(name).map_err(ReadBackFailure::Eval)?.key;
        let (mut ground, mut layouts, codes) = self.unit.take().ok_or(ReadBackFailure::MissingUnit)?;
        let got = (|| {
            let g = blaze_build::ground(self.fx.t.view(), ty, &[], &mut ground, alloc, &*self)
                .map_err(ReadBackFailure::Ground)?;
            let rec = self.tables.store.iter().find(|r| r.key == key).ok_or(ReadBackFailure::MissingRecord(key))?;
            let mut cx = blaze_build::layout::LayoutCx { ground: &mut ground, facts: &*self, scratch: alloc };
            blaze_build::read_back::read_back(g, &rec.data, &mut layouts, &mut cx).map_err(ReadBackFailure::Read)
        })();
        self.unit = Some((ground, layouts, codes));
        got.map(|v| inspect(&v))
    }

    /// Forgets every record made (the next evaluation makes them again).
    pub fn clear_records(&mut self) {
        self.tables.store.clear();
        // The layouts' proofs rest on records: a new unit.
        self.unit = None;
    }

    /// Evaluate the whole dependency graph with the same target word size.
    #[cfg(test)]
    pub(crate) fn reset_with_ptr_bytes(&mut self, width: u8) {
        self.clear_records();
        self.ptr_bytes = width;
    }

    /// The records made so far.
    pub fn records(&self) -> usize {
        self.tables.store.len()
    }
}

/// The root's bytes as a little-endian integer (at most 16 bytes).
pub fn int_of<'a>(r: &ConstRecord<Alloc<'a>>) -> Result<u128, Refusal<'a>> {
    let root = r.data.allocs.first().ok_or(Refusal::Malformed { what: "fixture record without a root" })?;
    integer_bytes(&root.bytes).ok_or(Refusal::Malformed { what: "fixture integer wider than 128 bits" })
}

fn integer_bytes(bytes: &[u8]) -> Option<u128> {
    let mut buf = [0; 16];
    buf.get_mut(..bytes.len())?.copy_from_slice(bytes);
    Some(u128::from_le_bytes(buf))
}

impl LayoutFacts for World {
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        self.tables.adts.iter().find(|a| a.key == key).map(|a| Adt {
            kind: a.kind,
            generics: 0,
            variants: &a.variants,
            fields: &a.fields,
            types: self.fx.t.view(),
        })
    }

    fn repr(&self, key: ItemKey) -> Result<ReprAttrs, blaze_build::layout::Missing> {
        let int = self.tables.reprs.iter().find(|(k, _)| *k == key).map(|&(_, n)| n);
        let packed = self.tables.packed.contains(&key).then_some(0);
        Ok(ReprAttrs { int, packed, hide_niche: self.tables.cells.contains(&key), ..ReprAttrs::RUST })
    }

    /// From the explicit discriminant's record (the machine makes it a need before it asks).
    fn discriminant(&self, key: ItemKey, variant: u32) -> Result<Option<i128>, blaze_build::layout::Missing> {
        self.discriminant_for_target(key, variant, u64::from(self.ptr_bytes))
    }

    fn discriminant_for_target(&self, key: ItemKey, variant: u32, ptr_bytes: u64) -> Result<Option<i128>, blaze_build::layout::Missing> {
        let Some(d) = self.explicit_discriminant(key, variant) else { return Ok(None) };
        // The value read is the discriminant's: its item is the need.
        let missing = blaze_build::layout::Missing { item: d };
        let ik = instance_key(self.code_id(d), List::EMPTY, PTys::EMPTY, blaze_own::testing::heap().alloc()).map_err(|_| missing)?;
        let record_key = RecordKey::for_ptr_bytes(ik, ptr_bytes);
        let r = self.tables.store.iter().find(|r| r.key == record_key).ok_or(missing)?;
        let bytes = &r.data.allocs.first().ok_or(missing)?.bytes;
        if !matches!(bytes.len(), 1 | 2 | 4 | 8 | 16) {
            return Err(missing);
        }
        let bits = 8 * bytes.len();
        let v = integer_bytes(bytes).ok_or(missing)?;
        let signed = !matches!(self.repr(key)?.int, Some(IntRepr::Unsigned(_)));
        Ok(Some(if signed && bits < 128 { i128::from_ne_bytes((v << (128 - bits)).to_ne_bytes()) >> (128 - bits) } else { i128::from_ne_bytes(v.to_ne_bytes()) }))
    }

    fn valid_range(&self, _: ItemKey) -> Result<ValidRange, blaze_build::layout::Missing> {
        Ok(ValidRange::default())
    }
}

impl World {
    fn lookup_name_text(&self, name: Name, out: &mut dyn FnMut(&str)) -> bool {
        match self.tables.name_texts.iter().find(|(n, _)| *n == name) {
            Some((_, text)) => {
                out(text);
                true
            }
            None => false,
        }
    }
}

/// The fixture's names: an item's path is its declared name (the world is one flat module),
/// a variant's and a named field's text the one [`World::strukt`] or [`World::enum_`] wrote.
impl blaze_build::type_name::TypeNames for World {
    fn item_path(&self, item: ItemKey, out: &mut dyn FnMut(&str)) -> bool {
        match self.tables.names.iter().find(|(_, k)| *k == item) {
            Some((name, _)) => {
                out(name);
                true
            }
            None => false,
        }
    }

    fn assoc_type_name(&self, _trait: ItemKey, name: Name, out: &mut dyn FnMut(&str)) -> bool {
        self.lookup_name_text(name, out)
    }

    fn variant_name(&self, adt: ItemKey, variant: u32, out: &mut dyn FnMut(&str)) -> bool {
        let Some(row) = self.tables.adts.iter().find(|r| r.key == adt && r.kind == AdtKind::Enum) else {
            return false;
        };
        let Some(v) = row.variants.get(crate::host_index(variant)) else {
            return false;
        };
        self.lookup_name_text(v.name, out)
    }

    fn field_name(&self, adt: ItemKey, variant: u32, field: u32, out: &mut dyn FnMut(&str)) -> bool {
        if !self.field_names_known {
            return false;
        }
        let Some(row) = self.tables.adts.iter().find(|r| r.key == adt) else {
            return false;
        };
        let Some(v) = row.variants.get(crate::host_index(variant)) else {
            return false;
        };
        if v.ctor == CtorKind::Tuple || field >= v.fields.len {
            return false;
        }
        let Some(index) = v.fields.start.checked_add(field) else { return false };
        let Some(f) = row.fields.get(crate::host_index(index)) else {
            return false;
        };
        self.lookup_name_text(f.name, out)
    }
}

impl ConstWorld for World {
    fn code_signature(&self, _: ItemKey) -> Option<blaze_typeck::FnSig<'_>> {
        None
    }

    fn body(&self, item: ItemKey) -> Fetch<Option<Typed<'_>>> {
        Ok(self.tables.bodies.iter().find(|b| b.key == item).map(|b| {
            let mut view = b.body.view(b.tys.view());
            view.blaze_edition = b.blaze_edition;
            Typed::new(view, &b.checked, &b.text, b.lits.lend(), b.hash)
        }))
    }

    fn fn_kind(&self, item: ItemKey) -> FnKind {
        self.tables.kinds.iter().find(|(k, _)| *k == item).map_or(FnKind::NotConst, |&(_, f)| f)
    }

    fn option_adt(&self) -> Option<ItemKey> {
        self.option_adt
    }

    fn result_adt(&self) -> Option<ItemKey> {
        self.result_adt
    }

    fn const_purity_denied(&self, _caller: ItemKey, callee: ItemKey) -> bool {
        let explicit = self.blaze_edition.is_some_and(BlazeEdition::forces_explicit_effects);
        if !explicit {
            return false;
        }
        let Some(&(_, row, caps)) = self.tables.effects.iter().find(|entry| entry.0 == callee)
        else { return false };
        let EffectRow::Concrete(set) = row else { return true };
        !evaluate_const_call_purity(
            explicit,
            self.fn_kind(callee) == FnKind::Const,
            set.ctfe_blocking_effects().bits(),
            caps,
        ).is_allowed()
    }

    fn is_pure_consteval(&self, _caller: ItemKey, callee: ItemKey) -> bool {
        let Some(&(_, EffectRow::Concrete(set), caps)) = self.tables.effects.iter().find(|entry| entry.0 == callee)
        else { return false };
        let explicit = self.blaze_edition.is_some_and(BlazeEdition::forces_explicit_effects);
        evaluate_const_call_purity(explicit, false, set.ctfe_blocking_effects().bits(), caps).is_allowed()
    }

    fn requires_predicate(&self, callee: ItemKey, pred_expr: ExprId) -> Option<crate::const_requires::RequiresPredicate<'_>> {
        let (owner, expr, predicate) = self.requires?;
        (owner == callee && expr == pred_expr).then_some(crate::const_requires::RequiresPredicate {
            item: predicate,
            alloc: heap(),
            ptr_bytes: self.ptr_bytes,
            arch: blaze_build::layout::LayoutArch::Other,
        })
    }

    fn const_unstable_denied(&self, caller: ItemKey, callee: ItemKey) -> Option<Name> {
        let &(_, feat, implied) = self.tables.const_unstable.iter().find(|(k, _, _)| *k == callee)?;
        let allows_owner = self.tables.allow_const_fn_unstable.contains(&(caller, feat))
            || implied.is_some_and(|g| self.tables.allow_const_fn_unstable.contains(&(caller, g)));
        let allows_crate = self.tables.crate_features.contains(&feat)
            || implied.is_some_and(|g| self.tables.crate_features.contains(&g));
        if allows_owner || allows_crate || self.staged_api {
            None
        } else {
            Some(feat)
        }
    }

    fn type_names(&self) -> Option<&dyn blaze_build::type_name::TypeNames> {
        Some(self)
    }

    fn code_id(&self, item: ItemKey) -> ContentId {
        let mut h = Hasher::new("blaze-consteval fixture item");
        h.update(&item.0.to_le_bytes());
        if let Some(b) = self.tables.bodies.iter().find(|b| b.key == item) {
            h.id(&b.hash);
        }
        h.finish()
    }

    fn is_static(&self, item: ItemKey) -> bool {
        self.tables.statics.contains(&item)
    }

    fn record(&self, key: RecordKey) -> Fetch<&ConstRecord<Alloc<'_>>> {
        #[cfg(test)]
        self.record_lookups.set(self.record_lookups.get() + 1);
        self.tables.store.iter().find(|r| r.key == key).ok_or(Missing)
    }

    fn explicit_discriminant(&self, adt: ItemKey, variant: u32) -> Option<ItemKey> {
        self.tables.discs.iter().find(|(k, _)| *k == (adt, variant)).map(|&(_, d)| d)
    }

    /// The fixture builds no `drop` fn: the ADT's own key stands for it (only whether an impl
    /// exists is read).
    fn drop_impl(&self, ty: PTy, ground: &mut PortableTys<'_>) -> Option<Result<Option<ItemKey>, blaze_build::BuildError>> {
        let Ok(PNode::Adt(k, _)) = ground.view().node(ty) else {
            return Some(Err(blaze_build::BuildError::Malformed { what: "a `Drop` impl asked of a type that is not an ADT" }));
        };
        Some(Ok(self.tables.drop_impls.contains(&k).then_some(k)))
    }

    fn manually_drop(&self) -> Option<Option<ItemKey>> {
        Some(self.manually_drop)
    }

    fn fn_trait_method(&self, which: blaze_build::FnTrait) -> FnTraitMethod {
        match which {
            blaze_build::FnTrait::FnOnce => self.fn_once,
            blaze_build::FnTrait::Fn | blaze_build::FnTrait::FnMut => FnTraitMethod::Absent,
        }
    }

    fn deref_method(&self, mutbl: Mutbl) -> FnTraitMethod {
        match mutbl {
            Mutbl::Not => self.deref,
            Mutbl::Mut => self.deref_mut,
        }
    }

    fn resolve(&self, item: ItemKey, args: List, ground: &mut PortableTys<'_>, _scratch: Alloc<'_>) -> Option<(ItemKey, List)> {
        if let Ok(list) = ground.view().list(args) {
            if let Some(&first) = list.first() {
                if let Ok(PNode::Adt(adt, _)) = ground.view().node(first) {
                    let resolved = self.tables.resolves.iter().find(|&&(tr_fn, a, _)| tr_fn == item && a == adt);
                    if let Some(&(_, _, impl_fn)) = resolved {
                        return Some((impl_fn, List::EMPTY));
                    }
                }
            }
        }
        Some((item, args))
    }
}
