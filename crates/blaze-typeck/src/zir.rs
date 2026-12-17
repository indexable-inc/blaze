//! An in-memory ZIR body to blaze-typeck's body form ([`crate::BodyView`]): one pass over the
//! columns, each node converted where it stands (indices of expressions, patterns and
//! statements kept), each list copied into the side column blaze-typeck reads it from.
//!
//! What blaze-typeck's form has no place for is refused by name ([`Refused::Form`]), never
//! dropped. Examples include `break` or `continue` with no target, `yield`, `gen` coroutines,
//! unexpanded macro calls and qualified paths in struct positions. The checker erases lifetime
//! arguments. A desugaring's lang-item path remains a lang-item path (`BodyPath::lang`) and is
//! resolved by the world's `lang_path`.
//!
//! Types are the caller's ([`Types`]): a written type becomes a portable one only by
//! resolving its paths, which is blaze-scope's work, not this crate's.

#![deny(blaze::std_use)]

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, CloneIn, DropWith, LinearGuard};
use blaze_own::blaze_int::{Cast, idx};
use blaze_ty::GuardedVec;
use crate as tc;
use crate::portable::BodyMetadata;
use crate::{CheckError, ItemKey, Name, PTy, PTys, PortableTys};

use blaze_zir::body::fmt::{Count, Presentation, fmt_spec};
use blaze_zir::body::form::{
    Arm, BadRow, BlockKind, BodyRange, Bound, Closure, ConstIdx, CoroutineKind, CoroutineSource,
    DiagKind, Expr, ExprId, Field, FieldInit, FieldPat, FmtArg, FmtPiece, FnMode, GenericArg,
    GenericParam, InferredVariantPat, IntSuffix, IntTy, LangItem, List, Lit, LoopSource,
    MatchSource, MethodCall, NONE, NameIdx, Node, Param, Pat, PatId, PathIdx, RowIdx, ScopeId,
    SegKind, Segment, Stmt, StmtId, StructBase, TypeId, TypeRef, UintTy, UnOp, WherePred, Why,
};
use blaze_zir::body::view::{TextAt, ZirBodyView, head};

/// Why a body has no blaze-typeck form.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// A form blaze-typeck's body has no place for, and where it is (item-relative).
    Form { what: &'static str, range: blaze_surface::Range },
    /// A row that is no form of its column.
    Bad(BadRow),
    /// A range that is no text of the record.
    Text(TextAt),
    /// blaze-typeck's own table refused (a limit).
    Check(CheckError),
    /// The record is no body (a signature, or an item with none).
    NoBody,
}

impl From<BadRow> for Refused {
    fn from(b: BadRow) -> Refused {
        Refused::Bad(b)
    }
}

impl From<TextAt> for Refused {
    fn from(t: TextAt) -> Refused {
        match t {
            TextAt::Row(b) => Refused::Bad(b),
            TextAt::OtherView(_) | TextAt::Malformed(_) => Refused::Text(t),
        }
    }
}

impl From<CheckError> for Refused {
    fn from(e: CheckError) -> Refused {
        Refused::Check(e)
    }
}

/// Why an item's ZIR body could not be lowered and converted for type checking.
#[derive(Debug)]
pub enum ZirTypeckError<'a> {
    /// The item is absent from the ZIR directory.
    NoItem(usize),
    /// The body's cfg or value names are not known yet.
    Lower(blaze_zir::body::Need<'a>),
    /// The parser or body lowerer diagnosed an error at this item-relative range.
    LoweringDiag { kind: DiagKind, range: blaze_surface::Range },
    /// The body lowerer could not represent a form or expand a macro.
    Unhandled { syntax: blaze_zir::SyntaxKind, why: Why, range: blaze_surface::Range },
    /// The lowered body could not be represented by the checker.
    Typeck(Refused),
}

/// Only parser-remapped qualifiers carry a mode. Identifiers named `ghost` or
/// `proof` in attributes, parameters and bodies have no effect.
fn verification_mode(tokens: &mut impl Iterator<Item = blaze_zir::SyntaxKind>) -> Option<FnMode> {
    use blaze_zir::SyntaxKind as K;
    let mut mode = None;
    for kind in tokens {
        if kind == K::FN_KW {
            return mode;
        }
        if matches!(kind, K::GHOST_KW | K::SPEC_KW) {
            mode = Some(FnMode::Spec);
        } else if kind == K::PROOF_KW {
            mode = Some(FnMode::Proof);
        }
    }
    None
}

/// Return the erased mode and whether the signature after `fn` includes `ensures`.
pub(crate) fn verification_signature(
    zir: blaze_zir::ZirView<'_>, item: usize,
) -> Option<(FnMode, bool)> {
    if zir.extensions.is_none() || *zir.item_kind.get(item)? != blaze_zir::ItemKind::Fn.byte() {
        return None;
    }
    let mut tokens = zir.item_sig_range.get(item)?.as_range()
        .filter_map(move |i| {
            if *zir.tags.get(i)? != blaze_zir::ZirTag::Token.byte() {
                return None;
            }
            let Ok(kind) = u16::try_from(*zir.data.get(i)?) else { return None };
            Some(blaze_zir::syntax_kind(kind))
        });
    let mode = verification_mode(&mut tokens)?;
    Some((mode, tokens.any(|kind| kind == blaze_zir::SyntaxKind::ENSURES_KW)))
}

/// Lowers one ZIR item's body and converts it with the caller's written-type adapter.
pub fn lower_zir_item_to_typeck<'a>(
    zir: blaze_zir::ZirView<'_>,
    item: usize,
    owner: ItemKey,
    cfg: &mut dyn blaze_zir::body::Cfg,
    values: &mut dyn blaze_zir::body::ValueNames,
    tys: &mut PortableTys<'_>,
    types: &mut dyn Types,
) -> Result<Guarded<'a, TypeckBody>, ZirTypeckError<'a>> using alloc: Alloc<'a> {
    if zir.item_source_range(item).is_none() {
        return Err(ZirTypeckError::NoItem(item));
    }
    let body = zir.lower_item_body(item, cfg, values, alloc).map_err(ZirTypeckError::Lower)?;
    typeck_item(zir, item, body.view(), cfg, owner, tys, types)
}

/// As [`lower_zir_item_to_typeck`], expanding body macros through `expand`.
pub fn lower_zir_item_to_typeck_expanding<'a>(
    zir: blaze_zir::ZirView<'_>,
    item: usize,
    owner: ItemKey,
    cfg: &mut dyn blaze_zir::body::Cfg,
    values: &mut dyn blaze_zir::body::ValueNames,
    expand: &mut dyn blaze_zir::body::Expand,
    tys: &mut PortableTys<'_>,
    types: &mut dyn Types,
) -> Result<Guarded<'a, TypeckBody>, ZirTypeckError<'a>> using alloc: Alloc<'a> {
    if zir.item_source_range(item).is_none() {
        return Err(ZirTypeckError::NoItem(item));
    }
    let body = zir.lower_item_body_expanding(item, cfg, values, expand, alloc).map_err(ZirTypeckError::Lower)?;
    typeck_item(zir, item, body.view(), cfg, owner, tys, types)
}

fn typeck_item<'a>(
    zir: blaze_zir::ZirView<'_>,
    item: usize,
    view: ZirBodyView<'_>,
    cfg: &mut dyn blaze_zir::body::Cfg,
    owner: ItemKey,
    tys: &mut PortableTys<'_>,
    types: &mut dyn Types,
) -> Result<Guarded<'a, TypeckBody>, ZirTypeckError<'a>> using alloc: Alloc<'a> {
    check_lowering(&view)?;
    let mut body = to_typeck(&view, owner, tys, types).map_err(ZirTypeckError::Typeck)?;
    // Body replay skips root parameter types. Read the signature's own type
    // IDs and row binders, then carry only the positional contracts across.
    if !zir.extensions.is_none() && !body.params.is_empty()
        && zir.item_kind.get(item) == Some(&blaze_zir::ItemKind::Fn.byte())
    {
        let lowered = zir.lower_item_signature(item, cfg, alloc).map_err(ZirTypeckError::Lower)?;
        let signature = lowered.view();
        check_lowering(&signature)?;
        record_param_callables(&signature, &mut tys.body.param_callables)
            .map_err(ZirTypeckError::Typeck)?;
        if !tys.body.param_callables.is_empty() {
            body.retain_occurrences(&tys.body).map_err(Refused::from).map_err(ZirTypeckError::Typeck)?;
        }
    }
    if let Some((mode, _)) = verification_signature(zir, item) {
        body.value_mut().fn_mode = mode;
    }
    Ok(body)
}

fn record_param_callables(
    signature: &ZirBodyView<'_>,
    out: &mut blaze_own::Vec<(usize, tc::effect_row::Callable), Alloc<'_>>,
) -> Result<(), Refused> {
    let rows = signature.fn_param_rows().ok_or(BadRow { column: "function parameters", tag: u16::MAX })?;
    for (slot, &row) in signature.rows(rows)?.iter().enumerate() {
        if let Some(ty) = Param::decode(row)?.ty
            && let Some(contract) = callable_annotation(signature, ty)?
        {
            out.try_push((slot, contract)).map_err(|r| tc::error::table_alloc(r.why))?;
        }
    }
    Ok(())
}

fn callable_annotation(view: &ZirBodyView<'_>, ty: TypeId) -> Result<Option<tc::effect_row::Callable>, Refused> {
    use tc::effect_row::EffectRowDecodeError as Error;
    match tc::effect_row::decode_zir_callable(view, ty) {
        Ok(contract) => Ok(contract),
        Err(error) => {
            let what = match error {
                Error::InvalidZir(error) => return Err(error.into()),
                Error::UnknownEffect(_) => "unknown callable effect",
                Error::RepeatedEffect(_) => "repeated callable effect",
                Error::InvalidVariable(_) => "invalid callable effect variable",
                Error::VariableIndex { .. } => "callable effect variable index overflow",
                Error::MissingVariable => "missing callable effect variable",
                Error::Row(_) => "invalid callable effect row",
            };
            Err(Refused::Form { what, range: view.site(view.type_range(ty)?)? })
        }
    }
}

pub(crate) fn check_lowering<'a>(view: &ZirBodyView<'_>) -> Result<(), ZirTypeckError<'a>> {
    // Error recovery can retain a body root. Surface lowering failures before returning
    // the converted body, which does not include the ZIR diagnostic columns.
    let site = |range| view.site(range).map_err(|error| ZirTypeckError::Typeck(error.into()));
    if let Some(diag) = view.diags().next() {
        let diag = diag.map_err(|error| ZirTypeckError::Typeck(error.into()))?;
        return Err(ZirTypeckError::LoweringDiag { kind: diag.kind, range: site(diag.range)? });
    }
    if let Some(form) = view.unhandled().next() {
        return Err(ZirTypeckError::Unhandled {
            syntax: blaze_zir::syntax_kind(form.syntax),
            why: form.why,
            range: site(form.range)?,
        });
    }
    Ok(())
}

/// The caller's types: a written type to a portable one, an array length to its value.
pub trait Types {
    /// The portable type of the written type `t` of `view` (its text read through
    /// [`ZirBodyView::text_at`]).
    fn ty(&mut self, view: &ZirBodyView<'_>, t: TypeId, tys: &mut PortableTys<'_>) -> Result<PTy, Refused>;
    /// The value of the repeat length `len` (an expression of `view`).
    fn repeat_len(&mut self, view: &ZirBodyView<'_>, len: ExprId) -> Result<u64, Refused>;
    /// The value of the const argument `c` of `view` that is no literal (the Reference,
    /// "Generic parameters", "Const generics": a block or a path to a const item or a const
    /// parameter): a const parameter's `ConstParam`; a constant's value as a `ConstValue`
    /// (an enum's variant by [`PortableTys::variant_value`]); evaluated where the caller
    /// evaluates an array length, its one home. Anything else is a typed refusal at `c`'s
    /// range ([`no_const_arg`] for a caller with no constants).
    fn const_arg(&mut self, view: &ZirBodyView<'_>, c: ConstIdx, tys: &mut PortableTys<'_>) -> Result<PTy, Refused>;

    /// [`Types::const_arg`], or the GAP that leaves the argument a hole ([`ConstTerm::Gap`]):
    /// what [`to_typeck`] asks. One const argument the caller cannot value must not stop the
    /// whole body: for a caller that reads the gaps ([`Types::takes_const_gaps`]) the body is
    /// converted with a hole there (`PNode::Infer`, which the checker makes a const
    /// variable) and the gap is listed in [`TypeckBody::const_gaps`]. The
    /// default takes [`no_const_arg`]'s refusal (a caller that evaluates no constant) as
    /// [`ConstGapWhy::NoEvaluator`]; any other refusal stays one (a caller's "make this
    /// record first, then convert again" must not be turned into a hole).
    fn const_term(&mut self, view: &ZirBodyView<'_>, c: ConstIdx, tys: &mut PortableTys<'_>) -> Result<ConstTerm, Refused> {
        match self.const_arg(view, c, tys) {
            Ok(t) => Ok(ConstTerm::Is(t)),
            Err(Refused::Form { what, .. }) if what == NO_CONST_ARG => Ok(ConstTerm::Gap(ConstGapWhy::NoEvaluator)),
            Err(e) => Err(e),
        }
    }

    /// [`Types::const_term`] for a const argument written on a segment of a body PATH, with
    /// where it is ([`ArgAt`]): the Reference, "Constant evaluation", "Const context": a const
    /// generic argument is a const context, its type the declared type of the parameter it
    /// fills, so a caller that resolves the path can type an anonymous constant (`f::<{ A -
    /// 16 }>()`) and evaluate it. The default ignores `at`.
    fn const_term_at(&mut self, view: &ZirBodyView<'_>, c: ConstIdx, at: ArgAt, tys: &mut PortableTys<'_>) -> Result<ConstTerm, Refused> {
        let _ = at;
        self.const_term(view, c, tys)
    }

    /// A method has no path row. Its scope places the expansion's tokens when the
    /// caller copies this argument into an anonymous constant.
    fn method_const_term(&mut self, view: &ZirBodyView<'_>, c: ConstIdx, _scope: ScopeId, tys: &mut PortableTys<'_>) -> Result<ConstTerm, Refused> {
        self.const_term(view, c, tys)
    }

    /// The final index of `c` in [`TypeckBody::type_lists`]. A caller can defer
    /// evaluation until the checker resolves the callee and its parameter type.
    fn const_arg_slot(&mut self, _c: ConstIdx, _slot: u32) {}

    /// [`Types::alias_args`] replaced a segment's arguments. A caller that
    /// appends defaults can carry its deferred slots over to the new list.
    fn copy_arg_slots(&mut self, _old: List, _new: List) {}

    /// The repeat length `len` of `[x; len]` as a const term (the Reference, "Array
    /// expressions": "the length operand must be either an inferred const or a constant
    /// expression of type `usize` (e.g. a literal or a constant item)", and a const parameter
    /// is one, "Const generics": "Const parameters can be used anywhere a const item can be
    /// used"): a `usize` `ConstValue`, the enclosing item's `ConstParam`, or a gap. The
    /// default is [`Types::repeat_len`]'s value. Never asked for `_`: `to_typeck` makes that
    /// inferred const a hole itself (`Conv::expr`, `Expr::Repeat`).
    fn repeat_term(&mut self, view: &ZirBodyView<'_>, len: ExprId, tys: &mut PortableTys<'_>) -> Result<ConstTerm, Refused> {
        let n = self.repeat_len(view, len)?;
        Ok(ConstTerm::Is(tys.usize_value(n).map_err(Refused::Check)?))
    }

    /// A generic argument of a body path or a method call written as ONE plain name `name`
    /// (`foo::<N>()`, `W::<SIZE>`; `t` is its type row, found by [`bare_arg_name`]). The
    /// Reference, "Generic parameters", "Const generics": "When there is ambiguity if a
    /// generic argument could be resolved as either a type or const argument, it is always
    /// resolved as a type." So: a type when the name resolves in the type namespace, else a
    /// const term (a const parameter's `ConstParam`, a constant item's `ConstValue`), or a
    /// gap. The default reads it as a type ([`Types::ty`]): a caller that resolves no name.
    fn name_arg(&mut self, view: &ZirBodyView<'_>, t: TypeId, name: &str, tys: &mut PortableTys<'_>) -> Result<ConstTerm, Refused> {
        let _ = name;
        self.ty(view, t, tys).map(ConstTerm::Is)
    }

    /// A body path THROUGH a type alias whose aliased type fixes arguments (`type Call<P, C> =
    /// Raw<P, C, u8>;` then `Call::new(..)`, `Call { .. }`). The Reference, "Type aliases": "A
    /// type alias defines a new name for an existing type": the path means what it would with
    /// the aliased type written, the alias's own parameters substituted. `path` is a plain
    /// path of `view` (no anchor, no lang item); `written[i]` are the generic arguments of
    /// its `i`th segment as converted (empty when none are written). When the caller's names
    /// say one of its segments names such an alias, the caller gives `out` the arguments of
    /// the ALIASED type's path in order (the alias's parameters replaced by the written
    /// arguments, or each by a hole `_` when none are written) and returns that segment's
    /// index: [`to_typeck`] writes them as that segment's arguments, and the caller's world
    /// answers the segment with the aliased type's definition. `None` (the default: a caller
    /// that resolves no name): the path is converted as written.
    fn alias_args(&mut self, view: &ZirBodyView<'_>, path: PathIdx, ns: PathNs, written: &[&[PTy]], tys: &mut PortableTys<'_>, out: &mut dyn FnMut(PTy)) -> Result<Option<u32>, Refused> {
        let _ = (view, path, ns, written, tys, out);
        Ok(None)
    }

    /// Whether this caller READS [`TypeckBody::const_gaps`] and reports a body with one as
    /// not checked clean. Only then is a gap a hole and the body converted; otherwise
    /// (the default) a gap is the body's refusal by name ([`ConstGapWhy::refusal`]), as
    /// before there were gaps: a hole is a const variable that takes any value, so a caller
    /// that did not look would pass a body it never checked.
    fn takes_const_gaps(&self) -> bool {
        false
    }

    /// Records the written UTF-8 field name text for a hashed structural-record field [`Name`]
    /// encountered while lowering a `TypeRef::Record`, so subsequent spreads (`{ ..Base, c: C }`)
    /// can sort fields in canonical UTF-8 order even across item views.
    fn note_record_field_name(&mut self, name: Name, text: &str) {
        let _ = (name, text);
    }

    /// Looks up the written UTF-8 field name text for a hashed structural-record field [`Name`].
    fn record_field_name(&self, name: Name) -> Option<&str> {
        let _ = name;
        None
    }

    /// A value argument `arg` (argument number `position`) of a call whose callee is the
    /// plain path `path`, when the argument is no literal, no `-` of one and no path. If the
    /// path names a fn under `#[rustc_legacy_const_generics]` that lists `position`, the
    /// argument is that fn's next own const generic argument, an ANONYMOUS CONSTANT (rustc,
    /// compiler/rustc_ast_lowering/src/expr.rs `lower_legacy_const_generics`: `f(a, 32 - 12)`
    /// is `f::<{ 32 - 12 }>(a)`), valued as a const argument is ([`Types::const_term_at`]):
    /// `Some(term)`. `None` when the path names no such fn or the position is not listed. The
    /// default is `None`: a caller that resolves no names leaves the checker's refusal.
    fn legacy_term(&mut self, view: &ZirBodyView<'_>, path: PathIdx, position: u32, arg: ExprId, tys: &mut PortableTys<'_>) -> Result<Option<ConstTerm>, Refused> {
        let _ = (view, path, position, arg, tys);
        Ok(None)
    }

    /// Records explicitly written non-elided lifetimes (`'static` or a named enclosing lifetime)
    /// of a closure parameter type `t` after expanding any type aliases (`Text<'a>` ->
    /// `String<Alloc<'a>>`), in structural `(path, own)` order matching `lay_written_param`.
    /// Returns `true` when handled; `false` falls back to syntactic `record_closure_param_regions`.
    fn closure_param_regions(
        &mut self,
        view: &ZirBodyView<'_>,
        t: TypeId,
        tys: &mut PortableTys<'_>,
        closure: tc::ExprId,
        param: u32,
        out: &mut dyn FnMut(tc::ClosureParamRegion),
    ) -> bool {
        let _ = (view, t, tys, closure, param, out);
        false
    }

    /// Records the regions of the signature a `let`'s written type expects closure `closure` to
    /// have, under `(closure, u32::MAX)`: each input `i` at `push_step(ROOT, i)` and the output
    /// at `push_step(ROOT, inputs)`, in the structural `(path, own)` order the closure's lowering
    /// reads (borrow lowering closure.rs `lay_let_sig_part`). One recorder for both shapes of
    /// expectation, as the Reference has one rule for both ("Closure expressions": a closure's
    /// signature is deduced from the expected type): a fn pointer (`let f: fn(&u8) -> &u8 = |x|
    /// x;`) and a `dyn Fn*` object (`let f: &mut dyn FnMut(&T<'a>) = &mut |t| ..;`, its `Fn`
    /// sugar's or `FnOnce::Output`'s types, rustc `deduce_closure_signature` on `ty::Dynamic`).
    ///
    /// `t` is the written type the closure meets after the `&` layers [`Conv`] matched
    /// syntactically; `peel` the layers between `t` and the closure that `t` does not spell
    /// (written through a type alias, `Box<..>`), outermost first, which the made type must
    /// have, else nothing is recorded. Each region recorded is the enclosing item's (`Named`,
    /// one region for every call), `'static`, inferred (`_`), or chosen per call (`Late`, bound
    /// by the expected type's own `for<..>` or elided in its `Fn` sugar or fn pointer inputs;
    /// `Elided`, an elided lifetime outside any such binder, read per call, the stricter
    /// reading). Returns `true` when recorded; `false` records nothing (the default: a caller
    /// that makes no types), and the closure's signature is then laid by the stricter reading.
    fn let_closure_regions(
        &mut self,
        view: &ZirBodyView<'_>,
        t: TypeId,
        peel: LetPeel,
        tys: &mut PortableTys<'_>,
        closure: tc::ExprId,
        out: &mut dyn FnMut(tc::ClosureParamRegion),
    ) -> bool {
        let _ = (view, t, peel, tys, closure, out);
        false
    }

    /// Records the whole region signature of a written callable type `t` (peeling leading
    /// `&`/`&mut` and zero-lifetime smart-pointer wrappers like `Box`/`Arc`/`Rc` down to `fn(..)`
    /// or `dyn Fn*`) under `(expr, slot)`. Returns `true` when `t` peels to a callable and every
    /// signature region was recorded; `false` otherwise.
    fn callable_type_regions(
        &mut self,
        _view: &ZirBodyView<'_>,
        _t: TypeId,
        _tys: &mut PortableTys<'_>,
        _expr: tc::ExprId,
        _slot: u32,
        _out: &mut dyn FnMut(tc::ClosureParamRegion),
    ) -> bool {
        false
    }
}

/// One layer between a `let`'s written type and a closure of its initializer that the written
/// type does not spell ([`Types::let_closure_regions`]): `&`/`&mut` (a `&` expression where the
/// written type is a path, `type Named<'m> = &'m mut dyn FnMut(..)`), or `Box::new(..)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LetLayer {
    /// A `&` or `&mut` expression: the made type's layer is a reference.
    Ref,
    /// A call of the path `Box::new` (or `std::boxed::Box::new`, `alloc::boxed::Box::new`) with
    /// one argument: the made type's layer is an ADT whose first type argument is the boxed
    /// type. Which ADT is checked where types are known (borrow lowering closure.rs
    /// `let_layers_typed`: the call's type is the owned box).
    Box,
}

/// The [`LetLayer`]s between a `let`'s written type and a closure, outermost first, at most
/// [`LetPeel::MOST`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LetPeel {
    len: u8,
    /// Bit `i`: layer `i` is [`LetLayer::Box`].
    boxes: u8,
}

impl LetPeel {
    /// No layer: the written type is the closure's expected type.
    pub const NONE: LetPeel = LetPeel { len: 0, boxes: 0 };
    /// The most layers kept (one bit each in `boxes`).
    pub const MOST: u8 = 8;

    /// `self` with `layer` inside its last; `None` past [`LetPeel::MOST`] layers.
    pub fn then(self, layer: LetLayer) -> Option<LetPeel> {
        if self.len >= Self::MOST {
            return None;
        }
        let bit = u8::from(layer == LetLayer::Box) << self.len;
        Some(LetPeel { len: self.len + 1, boxes: self.boxes | bit })
    }

    /// How many layers.
    pub fn len(self) -> u8 {
        self.len
    }

    /// Whether there is no layer.
    pub fn is_empty(self) -> bool {
        self.len == 0
    }

    /// Layer `i`, outermost first; `None` past the last.
    pub fn layer(self, i: u8) -> Option<LetLayer> {
        if i >= self.len {
            return None;
        }
        Some(if self.boxes & (1 << i) != 0 { LetLayer::Box } else { LetLayer::Ref })
    }
}

impl ConstGapWhy {
    /// The words of the body's refusal for a caller that takes no gaps
    /// ([`Types::takes_const_gaps`]).
    pub const fn refusal(self) -> &'static str {
        match self {
            ConstGapWhy::NoEvaluator => NO_CONST_ARG,
            ConstGapWhy::OverGeneric => "a constant expression over a generic parameter",
            ConstGapWhy::AnonInBody(_) => "an anonymous constant in a body",
            ConstGapWhy::NegativeNoSuffix => "a negative const argument with no suffix",
        }
    }
}

/// Quoted source for a constant whose type is unknown. An evaluation error belongs
/// to the caller. Only a quotation may be shortened in the inline gap column.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GapText {
    len: u8,
    cut: bool,
    bytes: [u8; GapText::MOST],
}

impl GapText {
    /// The most bytes kept.
    pub const MOST: usize = 120;

    /// An empty text: the converter knew no more than the gap's kind.
    pub const EMPTY: GapText = GapText { len: 0, cut: false, bytes: [0; GapText::MOST] };

    /// A builder may name a bare expression or the braced argument surrounding
    /// it. Any additional diagnostic belongs to the original refusal.
    pub fn quote(written: &str, reported: &str) -> Option<Self> {
        let written = written.trim();
        let inner = written.strip_prefix('{').and_then(|s| s.strip_suffix('}')).map(str::trim);
        (reported == written || Some(reported) == inner).then(|| Self::of(reported))
    }

    /// `text`, its first [`GapText::MOST`] bytes at most, cut at a char boundary.
    pub fn of(text: &str) -> GapText {
        const { assert!(GapText::MOST <= Cast::<u8, usize>::widen(u8::MAX)); }
        let mut end = text.len().min(GapText::MOST);
        while !text.is_char_boundary(end) {
            end -= 1;
        }
        let mut len = 0u8;
        let mut bytes = [0; GapText::MOST];
        for (dst, src) in bytes.iter_mut().take(end).zip(text.bytes()) {
            *dst = src;
            len += 1;
        }
        GapText { len, cut: end < text.len(), bytes }
    }

    /// The text kept.
    pub fn text(&self) -> &str {
        // The bytes are a prefix of a `str` cut at a char boundary (`of`).
        self.bytes.get(..usize::from(self.len))
            .map_or("", |bytes| core::str::from_utf8(bytes).unwrap_or(""))
    }

    /// Whether the text was cut at [`GapText::MOST`] bytes.
    pub fn cut(&self) -> bool {
        self.cut
    }
}

impl core::fmt::Debug for GapText {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{:?}{}", self.text(), if self.cut { " (cut)" } else { "" })
    }
}

impl core::fmt::Display for GapText {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}{}", self.text(), if self.cut { " (cut at 120 bytes)" } else { "" })
    }
}

/// What a caller answers for a const term of a body: its portable form, or why it has none
/// yet (the body goes on with a hole there).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstTerm {
    Is(PTy),
    Gap(ConstGapWhy),
}

/// Why a const term of a body is a hole. None is an error of the program: each is a form
/// blaze cannot value yet.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ConstGapWhy {
    /// The caller evaluates no constant ([`no_const_arg`]).
    NoEvaluator,
    /// A constant expression over a generic parameter (`{ N + 1 }`, `{ size_of::<T>() }`,
    /// `T::LEN`): blaze-typeck's type form has `ConstParam` and `ConstValue` only, no node for
    /// an unevaluated expression.
    OverGeneric,
    /// An anonymous constant in a body (`{ A + 1 }`, `{ u32::MAX }`, `Ty::LEN`) whose type is
    /// not known where the body is converted (the parameter it is an argument of is the
    /// checker's to find: a method call's, an associated fn's; a path's item's parameter is
    /// the caller's, [`Types::const_term_at`]), so no constant item can be made of it.
    AnonInBody(GapText),
    /// A negated literal with no suffix (`Foo::<-1>`): its bits depend on the width of the
    /// parameter's type, which the checker finds.
    NegativeNoSuffix,
}

/// Where a const argument of a body path is written ([`Types::const_term_at`]): the path of
/// the view, the segment it is an argument of (an index into the path's segment rows, a
/// qualified path's anchor counted), and its place among that segment's type and const
/// arguments (lifetimes not counted: a portable type holds no region, so a generic parameter's
/// index counts types and constants only).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArgAt {
    pub path: PathIdx,
    pub segment: u32,
    pub index: u32,
}

#[derive(Clone, Copy)]
enum ArgList {
    Path { path: PathIdx, segment: u32 },
    Method(ScopeId),
}

/// Where a const term of a body is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ConstSite {
    /// A generic argument of a path segment or a method call.
    Arg,
    /// The length of `[x; len]`.
    RepeatLen,
    /// A call argument at a `#[rustc_legacy_const_generics]` position ([`Types::legacy_term`]).
    LegacyArg,
}

/// One const term of a body left a hole: why, where it is written and its range in the
/// item's text (the constant is named by that text). A body with one is CHECKED, never
/// checked clean: its caller reports the gap and takes no diagnostic and no record from the
/// check as final (a hole unifies with any value).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConstGap {
    pub why: ConstGapWhy,
    pub site: ConstSite,
    pub range: blaze_surface::Range,
}

/// [`no_const_arg`]'s words: what [`Types::const_term`]'s default takes as a gap.
pub const NO_CONST_ARG: &str = "a const argument that is no literal (this caller evaluates no constant)";

/// [`Types::const_arg`]'s refusal for a caller that evaluates no constant, at `c`'s range.
pub fn no_const_arg(view: &ZirBodyView<'_>, c: ConstIdx) -> Refused {
    let range = match view.const_range(c).map_err(Refused::from).and_then(|r| view.site(r).map_err(Refused::from)) {
        Ok(r) => r,
        Err(e) => return e,
    };
    Refused::Form { what: NO_CONST_ARG, range }
}

/// The name of a type argument written as one plain identifier with no arguments (`N`, `T`,
/// `u8`): the form [`Types::name_arg`] decides (a type or a constant by what it resolves to).
pub fn bare_arg_name<'v>(view: &ZirBodyView<'v>, t: TypeId) -> Result<Option<&'v str>, Refused> {
    let TypeRef::Path(p) = view.ty(t)? else { return Ok(None) };
    let path = view.path(p)?;
    let [n] = view.segments(path)? else { return Ok(None) };
    let s = Segment::decode(*n)?;
    if path.absolute || s.has_args || s.parenthesized || s.kind != SegKind::Ident {
        return Ok(None);
    }
    match s.name {
        Some(name) => Ok(Some(view.name_text(name)?)),
        None => Ok(None),
    }
}

/// The namespace a body path is resolved in (the Reference, "Namespaces"). rustc_resolve
/// late.rs `PathSource::namespace`: a struct expression's or struct pattern's path
/// (`PathSource::Struct`) and a qualified path's trait (`PathSource::Trait`) are `TypeNS`. A
/// path expression, a path pattern and a tuple-struct pattern (`Expr`, `Pat`, `TupleStruct`)
/// are `ValueNS`. So `libc::flock { .. }` is the struct while `libc::flock(fd, op)` is the fn.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PathNs {
    Type,
    Value,
}

/// An owned conversion result paired with one teardown capability for all its columns.
pub struct Guarded<'a, T: DropWith<Alloc<'a>>> {
    inner: LinearGuard<(T, Alloc<'a>), fn((T, Alloc<'a>))>,
    // Cache replay can reconstruct syntax without borrowing the original type table.
    pub(crate) projected: Option<blaze_own::Box<BodyMetadata<'a>, Alloc<'a>>>,
}

impl<'a, T: DropWith<Alloc<'a>>> Guarded<'a, T> {
    pub(crate) fn new(#[blaze::consumes] value: T, alloc: Alloc<'a>) -> Self {
        let release: fn((T, Alloc<'a>)) = |(value, alloc)| value.drop_with(alloc);
        Self { inner: LinearGuard::new((value, alloc), release), projected: None }
    }

    // A public mutable reference would let callers swap storage independently of its allocator.
    pub(crate) fn value_mut(#[blaze::consumes] &mut self) -> &mut T {
        &mut self.inner.0
    }
}

impl<'a, T: DropWith<Alloc<'a>>> core::ops::Deref for Guarded<'a, T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.inner.0
    }
}

/// A body in blaze-typeck's form: the columns [`TypeckBody::view`] lends.
#[blaze::linear]
pub struct TypeckBody {
    pub owner: ItemKey,
    pub fn_mode: blaze_zir::FnMode,
    pub edition: tc::Edition,
    pub params: Vec<tc::PatId>,
    pub root: ExprId,
    pub exprs: Vec<tc::Expr>,
    /// Dense execution ids to original ZIR ids. Empty means identity.
    pub source_exprs: Vec<ExprId>,
    pub expr_ranges: Vec<tc::Range>,
    pub pats: Vec<tc::Pat>,
    pub source_pats: Vec<PatId>,
    pub pat_ranges: Vec<tc::Range>,
    pub stmts: Vec<tc::Stmt>,
    pub expr_lists: Vec<ExprId>,
    pub pat_lists: Vec<PatId>,
    pub stmt_lists: Vec<StmtId>,
    pub arms: Vec<tc::Arm>,
    pub field_inits: Vec<tc::FieldInit>,
    pub field_pats: Vec<tc::FieldPat>,
    pub paths: Vec<tc::BodyPath>,
    /// Parallel to `paths`: the mark of each path's first word ([`ZirBodyView::mark_of_path`]),
    /// where the world resolves it (blaze-ladder front2 `BodyWorld::path`, by
    /// `blaze_zir::body::mark_site::site_of`); `None` for a lang path and for the item's own text.
    pub path_marks: Vec<Option<blaze_zir::body::mark_site::TextMark>>,
    /// Parallel to `paths`: the namespace each path is resolved in, a fact of its site
    /// ([`PathNs`]).
    pub path_ns: Vec<PathNs>,
    pub segments: Vec<tc::Segment>,
    /// Where each of `segments` is written; short or empty = not known (`BodyView::segment_ranges`).
    pub segment_ranges: Vec<tc::Range>,
    pub type_lists: Vec<PTy>,
    /// Where each of `type_lists` is written; short or empty = not known.
    pub type_list_ranges: Vec<tc::Range>,
    /// Where each method call's name is written, ascending by the call's id (expressions are
    /// converted in ascending order).
    pub method_name_ranges: Vec<(ExprId, tc::Range)>,
    pub opt_types: Vec<Option<PTy>>,
    pub fmt_uses: Vec<tc::FmtUse>,
    pub asm_pieces: Vec<tc::AsmPiece>,
    pub asm_operands: Vec<tc::AsmOperand>,
    pub asm_clobbers: Vec<(u32, u32)>,
    pub asm_text: String,
    /// Integer magnitudes and character code points in BodyView::call_arg_ints order.
    pub call_arg_ints: Vec<(ExprId, u128)>,
    /// The const term of each call argument that is an anonymous constant at a
    /// `#[rustc_legacy_const_generics]` position ([`Types::legacy_term`]), keyed by the
    /// argument as written; ascending by its id (`BodyView::legacy_args`).
    pub legacy_args: Vec<(ExprId, PTy)>,
    /// Every block written `unsafe` (`BlockKind::Unsafe`), ascending: expressions are converted
    /// in ascending order (`BodyView::unsafe_blocks`, blaze-typeck rules/unsafety.rs).
    pub unsafe_blocks: Vec<ExprId>,
    /// Desugared and expanded matches in expression order (`BodyView::synthetic_matches`).
    pub synthetic_matches: Vec<ExprId>,
    /// The edition of each expression's first word as canonical runs over ascending ids
    /// (`BodyView::expr_editions`): `to_typeck`'s one loop visits every id in ascending order
    /// and [`push_run`] adds a row only where the edition changes.
    pub expr_editions: Vec<(ExprId, tc::Edition)>,
    /// As `expr_editions`, for patterns (`BodyView::pat_editions`).
    pub pat_editions: Vec<(PatId, tc::Edition)>,
    pub coroutine: Option<tc::CoroutineKind>,
    /// The `super let` statements, ascending (super_let.rs).
    pub super_lets: Vec<StmtId>,
    /// Ghost bindings and verification blocks are recorded in ascending node order.
    pub ghost_lets: Vec<StmtId>,
    pub ghost_blocks: Vec<ExprId>,
    pub proof_blocks: Vec<ExprId>,
    /// The `region r = expr;` statements, ascending (super_let.rs).
    pub region_stmts: Vec<StmtId>,
    /// Synthetic `let` statements from `with name = expr { ... }`, ascending (super_let.rs).
    pub with_stmts: Vec<StmtId>,
    /// `Expr::Block` nodes from `with name = expr { ... }`, ascending (super_let.rs).
    pub with_blocks: Vec<ExprId>,
    /// Explicit `T in r` region tags on `let` / pattern annotations, sorted by `(PatId, Name)`.
    pub pat_regions: Vec<(PatId, Name)>,
    /// Explicit `T in r` region tags on expression annotations (casts, etc.), sorted by `(ExprId, Name)`.
    pub expr_regions: Vec<(ExprId, Name)>,
    /// Every const term of the body left a hole ([`ConstGap`]), in the order met. Not empty:
    /// the body is checked, never checked clean.
    pub const_gaps: Vec<ConstGap>,
    /// Canonical lexicographically-sorted [`tc::RecordSchema`] for each anonymous `Expr::Record`,
    /// ascending by [`ExprId`].
    pub record_expr_schemas: Vec<(ExprId, tc::RecordSchema)>,
    /// Explicit written non-elided lifetimes in closure parameter type annotations
    /// (`|lock: &'static str|`, `|t: Typed<'c>|`), sorted ascending by `(closure, param, slot)`.
    pub closure_param_regions: Vec<tc::ClosureParamRegion>,
    /// Loop cost marks (`#[blaze::cost(bounded | amortized | reset)]`) on `Expr::Loop` nodes,
    /// ascending by [`ExprId`] (`BodyView::loop_marks`, blaze-typeck rules/cost.rs).
    pub loop_marks: Vec<(ExprId, tc::LoopCost)>,
    /// `for pat in col_root.indices()` loop descriptors, ascending by `loop_expr`
    /// (`BodyView::for_indices_loops`, blaze-typeck rules/control.rs & rules/soa_bounds.rs).
    pub for_indices_loops: Vec<tc::ForIndicesLoop>,
    /// For method calls named `<field>_mut`, maps `ExprId -> Name::of("<field>")` (ascending by
    /// `ExprId`) so `blaze-typeck` synthesizes `.col_name_mut(&mut self) -> &mut [ColTy]` on
    /// compiler-planned `Soa<T>`.
    pub mut_method_bases: Vec<(ExprId, Name)>,
    /// Unexpanded `inline for pat in iter { body }` sites lowered in this body (ascending by
    /// [`ExprId`]); `front2` uses each site's checked `iter` type to unroll the body before
    /// final checking and codegen.
    pub inline_fors: Vec<InlineForSite>,
    /// `requires(...)` precondition expression ids for this function body.
    pub requires: Vec<ExprId>,
    pub decreases: Vec<ExprId>,
    pub recommends: Vec<ExprId>,
    /// `ensures(...)` postcondition expression ids for this function body.
    pub ensures: Vec<ExprId>,
    /// Return-value binding pattern for `ensures`, if any.
    pub ensures_ret: Option<PatId>,
}

/// Whether an `inline for` / `for const` iterates over one aggregate, lockstep-zips two
/// (`zip_fields(lhs, rhs)`), iterates over the variants of an enum type (`variants::<T>()`), or
/// iterates over the fields of a struct/tuple/record type (`fields::<T>()` / `fields_of::<T>()`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InlineForKind {
    /// `inline for pat in iter { body }`.
    Single { iter: ExprId },
    /// `inline for pat in zip_fields(lhs, rhs) { body }`.
    Zip { lhs: ExprId, rhs: ExprId },
    /// `inline for pat in variants::<T>() { body }`.
    Variants { ty: PTy, ty_arg: TypeId },
    /// `inline for pat in fields::<T>() { body }` / `for const pat in fields_of::<T>() { body }`.
    Fields { ty: PTy, ty_arg: TypeId },
}

/// One lowered `inline for pat in iter { body }` expression recorded on [`TypeckBody`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InlineForSite {
    pub expr: ExprId,
    pub pat: PatId,
    pub iter: ExprId,
    pub body: ExprId,
    pub kind: InlineForKind,
}

impl DropWith<Alloc<'_>> for TypeckBody {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.params.drop_with(alloc);
        self.exprs.drop_with(alloc);
        self.source_exprs.drop_with(alloc);
        self.source_pats.drop_with(alloc);
        self.expr_ranges.drop_with(alloc);
        self.pats.drop_with(alloc);
        self.pat_ranges.drop_with(alloc);
        self.stmts.drop_with(alloc);
        self.expr_lists.drop_with(alloc);
        self.pat_lists.drop_with(alloc);
        self.stmt_lists.drop_with(alloc);
        self.arms.drop_with(alloc);
        self.field_inits.drop_with(alloc);
        self.field_pats.drop_with(alloc);
        self.paths.drop_with(alloc);
        self.path_marks.drop_with(alloc);
        self.path_ns.drop_with(alloc);
        self.segments.drop_with(alloc);
        self.segment_ranges.drop_with(alloc);
        self.type_lists.drop_with(alloc);
        self.type_list_ranges.drop_with(alloc);
        self.method_name_ranges.drop_with(alloc);
        self.opt_types.drop_with(alloc);
        self.fmt_uses.drop_with(alloc);
        self.asm_pieces.drop_with(alloc);
        self.asm_operands.drop_with(alloc);
        self.asm_clobbers.drop_with(alloc);
        self.asm_text.drop_with(alloc);
        self.call_arg_ints.drop_with(alloc);
        self.legacy_args.drop_with(alloc);
        self.unsafe_blocks.drop_with(alloc);
        self.synthetic_matches.drop_with(alloc);
        self.expr_editions.drop_with(alloc);
        self.pat_editions.drop_with(alloc);
        self.super_lets.drop_with(alloc);
        self.ghost_lets.drop_with(alloc);
        self.ghost_blocks.drop_with(alloc);
        self.proof_blocks.drop_with(alloc);
        self.region_stmts.drop_with(alloc);
        self.with_stmts.drop_with(alloc);
        self.with_blocks.drop_with(alloc);
        self.pat_regions.drop_with(alloc);
        self.expr_regions.drop_with(alloc);
        self.const_gaps.drop_with(alloc);
        self.record_expr_schemas.drop_with(alloc);
        self.closure_param_regions.drop_with(alloc);
        self.loop_marks.drop_with(alloc);
        self.for_indices_loops.drop_with(alloc);
        self.mut_method_bases.drop_with(alloc);
        self.inline_fors.drop_with(alloc);
        self.requires.drop_with(alloc);
        self.decreases.drop_with(alloc);
        self.recommends.drop_with(alloc);
        self.ensures.drop_with(alloc);
    }
}

impl Guarded<'_, TypeckBody> {
    /// A projection borrows the original type IDs with its own dense occurrence IDs.
    pub fn view<'b>(&'b self, types: PTys<'b>) -> tc::BodyView<'b> {
        TypeckBody::view(self, self.projected.as_ref().map_or(types, |rows| rows.view(types)))
    }

    /// Preserve a projection's occurrence IDs when changing arenas.
    pub fn copy_in<'a>(&self) -> Guarded<'a, TypeckBody> using alloc: Alloc<'a> {
        self.clone_in(alloc)
    }

    fn retain_occurrences(&mut self, rows: &BodyMetadata<'_>) -> Result<(), CheckError> {
        let alloc = self.inner.1;
        if let Some(saved) = &mut self.projected {
            // Signature lowering supplies parameter contracts after body lowering.
            saved.param_callables.try_extend_from_slice(&rows.param_callables).map_err(tc::error::table_alloc)?;
        } else if rows.fn_hazards.is_some() || !rows.block_hazards.is_empty() || !rows.is_patterns.is_empty()
            || !rows.callables.is_empty() || !rows.param_callables.is_empty()
        {
            let saved = rows.try_clone_in(alloc).map_err(tc::error::table_alloc)?;
            self.projected = Some(blaze_own::Box::try_new_in(saved, alloc).map_err(|r| tc::error::table_alloc(r.why))?);
        }
        Ok(())
    }
}

impl<'a> CloneIn<Alloc<'a>> for Guarded<'_, TypeckBody> {
    type In = Guarded<'a, TypeckBody>;

    fn try_clone_in(&self, alloc: Alloc<'a>) -> Result<Self::In, blaze_own::AllocFailure> {
        let mut copy = TypeckBody::try_clone_in(self, alloc)?;
        copy.projected = self.projected.as_ref().map(|rows| blaze_own::Box::try_clone_in(rows, alloc)).transpose()?;
        Ok(copy)
    }
}

impl TypeckBody {
    /// Begin an execution body or a conversion from ZIR with empty side columns.
    pub(crate) fn empty(owner: ItemKey, edition: tc::Edition, root: ExprId) -> Self {
        Self {
            owner,
            fn_mode: blaze_zir::FnMode::Exec,
            edition,
            params: Vec::new(),
            root,
            exprs: Vec::new(),
            source_exprs: Vec::new(),
            expr_ranges: Vec::new(),
            pats: Vec::new(),
            source_pats: Vec::new(),
            pat_ranges: Vec::new(),
            stmts: Vec::new(),
            expr_lists: Vec::new(),
            pat_lists: Vec::new(),
            stmt_lists: Vec::new(),
            arms: Vec::new(),
            field_inits: Vec::new(),
            field_pats: Vec::new(),
            paths: Vec::new(),
            path_marks: Vec::new(),
            path_ns: Vec::new(),
            segments: Vec::new(),
            segment_ranges: Vec::new(),
            type_lists: Vec::new(),
            type_list_ranges: Vec::new(),
            method_name_ranges: Vec::new(),
            opt_types: Vec::new(),
            fmt_uses: Vec::new(),
            asm_pieces: Vec::new(),
            asm_operands: Vec::new(),
            asm_clobbers: Vec::new(),
            asm_text: String::new(),
            call_arg_ints: Vec::new(),
            legacy_args: Vec::new(),
            unsafe_blocks: Vec::new(),
            synthetic_matches: Vec::new(),
            expr_editions: Vec::new(),
            pat_editions: Vec::new(),
            coroutine: None,
            super_lets: Vec::new(),
            ghost_lets: Vec::new(),
            ghost_blocks: Vec::new(),
            proof_blocks: Vec::new(),
            region_stmts: Vec::new(),
            with_stmts: Vec::new(),
            with_blocks: Vec::new(),
            pat_regions: Vec::new(),
            expr_regions: Vec::new(),
            const_gaps: Vec::new(),
            record_expr_schemas: Vec::new(),
            closure_param_regions: Vec::new(),
            loop_marks: Vec::new(),
            for_indices_loops: Vec::new(),
            mut_method_bases: Vec::new(),
            inline_fors: Vec::new(),
            requires: Vec::new(),
            decreases: Vec::new(),
            recommends: Vec::new(),
            ensures: Vec::new(),
            ensures_ret: None,
        }
    }

    /// Keep the converted columns after releasing the conversion arena.
    /// Type indices still refer to the caller's portable type table.
    pub fn copy_in<'a>(&self) -> Guarded<'a, TypeckBody> using alloc: Alloc<'a> {
        self.clone_in(alloc)
    }
}

impl<'a> CloneIn<Alloc<'a>> for TypeckBody {
    type In = Guarded<'a, TypeckBody>;

    fn try_clone_in(&self, alloc: Alloc<'a>) -> Result<Self::In, blaze_own::AllocFailure> {
        let mut copy = Guarded::new(Self::empty(self.owner, self.edition, self.root), alloc);
        let out = copy.value_mut();
        out.fn_mode = self.fn_mode;
        out.coroutine = self.coroutine;
        out.ensures_ret = self.ensures_ret;
        with alloc = alloc {
            out.params.try_extend_from_slice(&self.params)?;
            out.exprs.try_extend_from_slice(&self.exprs)?;
            out.source_exprs.try_extend_from_slice(&self.source_exprs)?;
            out.source_pats.try_extend_from_slice(&self.source_pats)?;
            out.expr_ranges.try_extend_from_slice(&self.expr_ranges)?;
            out.pats.try_extend_from_slice(&self.pats)?;
            out.pat_ranges.try_extend_from_slice(&self.pat_ranges)?;
            out.stmts.try_extend_from_slice(&self.stmts)?;
            out.expr_lists.try_extend_from_slice(&self.expr_lists)?;
            out.pat_lists.try_extend_from_slice(&self.pat_lists)?;
            out.stmt_lists.try_extend_from_slice(&self.stmt_lists)?;
            out.arms.try_extend_from_slice(&self.arms)?;
            out.field_inits.try_extend_from_slice(&self.field_inits)?;
            out.field_pats.try_extend_from_slice(&self.field_pats)?;
            out.paths.try_extend_from_slice(&self.paths)?;
            out.path_marks.try_extend_from_slice(&self.path_marks)?;
            out.path_ns.try_extend_from_slice(&self.path_ns)?;
            out.segments.try_extend_from_slice(&self.segments)?;
            out.segment_ranges.try_extend_from_slice(&self.segment_ranges)?;
            out.type_lists.try_extend_from_slice(&self.type_lists)?;
            out.type_list_ranges.try_extend_from_slice(&self.type_list_ranges)?;
            out.method_name_ranges.try_extend_from_slice(&self.method_name_ranges)?;
            out.opt_types.try_extend_from_slice(&self.opt_types)?;
            out.fmt_uses.try_extend_from_slice(&self.fmt_uses)?;
            out.asm_pieces.try_extend_from_slice(&self.asm_pieces)?;
            out.asm_operands.try_extend_from_slice(&self.asm_operands)?;
            out.asm_clobbers.try_extend_from_slice(&self.asm_clobbers)?;
            out.call_arg_ints.try_extend_from_slice(&self.call_arg_ints)?;
            out.legacy_args.try_extend_from_slice(&self.legacy_args)?;
            out.unsafe_blocks.try_extend_from_slice(&self.unsafe_blocks)?;
            out.synthetic_matches.try_extend_from_slice(&self.synthetic_matches)?;
            out.expr_editions.try_extend_from_slice(&self.expr_editions)?;
            out.pat_editions.try_extend_from_slice(&self.pat_editions)?;
            out.super_lets.try_extend_from_slice(&self.super_lets)?;
            out.ghost_lets.try_extend_from_slice(&self.ghost_lets)?;
            out.ghost_blocks.try_extend_from_slice(&self.ghost_blocks)?;
            out.proof_blocks.try_extend_from_slice(&self.proof_blocks)?;
            out.region_stmts.try_extend_from_slice(&self.region_stmts)?;
            out.with_stmts.try_extend_from_slice(&self.with_stmts)?;
            out.with_blocks.try_extend_from_slice(&self.with_blocks)?;
            out.pat_regions.try_extend_from_slice(&self.pat_regions)?;
            out.expr_regions.try_extend_from_slice(&self.expr_regions)?;
            out.const_gaps.try_extend_from_slice(&self.const_gaps)?;
            out.record_expr_schemas.try_extend_from_slice(&self.record_expr_schemas)?;
            out.closure_param_regions.try_extend_from_slice(&self.closure_param_regions)?;
            out.loop_marks.try_extend_from_slice(&self.loop_marks)?;
            out.for_indices_loops.try_extend_from_slice(&self.for_indices_loops)?;
            out.mut_method_bases.try_extend_from_slice(&self.mut_method_bases)?;
            out.inline_fors.try_extend_from_slice(&self.inline_fors)?;
            out.requires.try_extend_from_slice(&self.requires)?;
            out.decreases.try_extend_from_slice(&self.decreases)?;
            out.recommends.try_extend_from_slice(&self.recommends)?;
            out.ensures.try_extend_from_slice(&self.ensures)?;
            out.asm_text.try_push_str(self.asm_text.as_str())?;
        }
        Ok(copy)
    }
}

impl TypeckBody {
    /// The body as blaze-typeck reads it, its types in `types` (the table [`to_typeck`] filled).
    pub fn view<'b>(&'b self, types: PTys<'b>) -> tc::BodyView<'b> {
        tc::BodyView {
            owner: self.owner,
            fn_mode: self.fn_mode,
            edition: self.edition,
            blaze_edition: None,
            params: &self.params,
            root: self.root,
            exprs: &self.exprs,
            source_exprs: &self.source_exprs,
            source_pats: &self.source_pats,
            expr_ranges: &self.expr_ranges,
            pats: &self.pats,
            pat_ranges: &self.pat_ranges,
            stmts: &self.stmts,
            expr_lists: &self.expr_lists,
            pat_lists: &self.pat_lists,
            stmt_lists: &self.stmt_lists,
            arms: &self.arms,
            field_inits: &self.field_inits,
            field_pats: &self.field_pats,
            paths: &self.paths,
            segments: &self.segments,
            segment_ranges: &self.segment_ranges,
            types,
            type_lists: &self.type_lists,
            type_list_ranges: &self.type_list_ranges,
            method_name_ranges: &self.method_name_ranges,
            opt_types: &self.opt_types,
            fmt_uses: &self.fmt_uses,
            coroutine: self.coroutine,
            super_lets: &self.super_lets,
            ghost_lets: &self.ghost_lets,
            ghost_blocks: &self.ghost_blocks,
            proof_blocks: &self.proof_blocks,
            asm_pieces: &self.asm_pieces,
            asm_operands: &self.asm_operands,
            asm_clobbers: &self.asm_clobbers,
            asm_text: self.asm_text.as_str(),
            call_arg_ints: &self.call_arg_ints,
            legacy_args: &self.legacy_args,
            unsafe_blocks: &self.unsafe_blocks,
            synthetic_matches: &self.synthetic_matches,
            expr_editions: &self.expr_editions,
            pat_editions: &self.pat_editions,
            record_expr_schemas: &self.record_expr_schemas,
            closure_param_regions: &self.closure_param_regions,
            loop_marks: &self.loop_marks,
            for_indices_loops: &self.for_indices_loops,
            mut_method_bases: &self.mut_method_bases,
            requires: &self.requires,
            decreases: &self.decreases,
            recommends: &self.recommends,
            ensures: &self.ensures,
            ensures_ret: self.ensures_ret,
            region_stmts: &self.region_stmts,
            with_stmts: &self.with_stmts,
            with_blocks: &self.with_blocks,
            pat_regions: &self.pat_regions,
            expr_regions: &self.expr_regions,
        }
    }
}

const fn fmt_trait(presentation: Presentation) -> tc::FmtTrait {
    match presentation {
        Presentation::Display => tc::FmtTrait::Display,
        Presentation::Debug => tc::FmtTrait::Debug,
        Presentation::LowerHex => tc::FmtTrait::LowerHex,
        Presentation::UpperHex => tc::FmtTrait::UpperHex,
        Presentation::Octal => tc::FmtTrait::Octal,
        Presentation::Binary => tc::FmtTrait::Binary,
        Presentation::LowerExp => tc::FmtTrait::LowerExp,
        Presentation::UpperExp => tc::FmtTrait::UpperExp,
        Presentation::Pointer => tc::FmtTrait::Pointer,
    }
}

const fn range(r: blaze_surface::Range) -> tc::Range {
    tc::Range { start: r.start, end: r.end }
}

/// Adds `id` of edition `ed` to the canonical runs `runs` (`BodyView::expr_editions`): a row
/// only where the edition differs from the run `id` would otherwise fall in (the last row's,
/// or `body` before any). Called with ascending ids, so the rows ascend.
pub(crate) fn push_run<I>(runs: &mut Vec<(I, tc::Edition)>, id: I, ed: tc::Edition, body: tc::Edition) using alloc: Alloc<'_> {
    let cur = runs.last().map_or(body, |&(_, e)| e);
    if ed != cur {
        runs.push((id, ed));
    }
}

const fn edition(e: blaze_surface::Edition) -> tc::Edition {
    match e {
        blaze_surface::Edition::E2015 => tc::Edition::E2015,
        blaze_surface::Edition::E2018 => tc::Edition::E2018,
        blaze_surface::Edition::E2021 => tc::Edition::E2021,
        blaze_surface::Edition::E2024 => tc::Edition::E2024,
    }
}

/// A desugaring's lang item as blaze-typeck names it (the same items, one to one).
const fn lang(l: LangItem) -> tc::LangItem {
    match l {
        LangItem::IntoIterIntoIter => tc::LangItem::IntoIterIntoIter,
        LangItem::IteratorNext => tc::LangItem::IteratorNext,
        LangItem::OptionSome => tc::LangItem::OptionSome,
        LangItem::OptionNone => tc::LangItem::OptionNone,
        LangItem::TryTraitBranch => tc::LangItem::TryTraitBranch,
        LangItem::TryTraitFromResidual => tc::LangItem::TryTraitFromResidual,
        LangItem::ControlFlowContinue => tc::LangItem::ControlFlowContinue,
        LangItem::ControlFlowBreak => tc::LangItem::ControlFlowBreak,
        LangItem::Range => tc::LangItem::Range,
        LangItem::RangeFrom => tc::LangItem::RangeFrom,
        LangItem::RangeTo => tc::LangItem::RangeTo,
        LangItem::RangeFull => tc::LangItem::RangeFull,
        LangItem::RangeInclusiveNew => tc::LangItem::RangeInclusiveNew,
        LangItem::RangeToInclusive => tc::LangItem::RangeToInclusive,
        LangItem::TryTraitFromOutput => tc::LangItem::TryTraitFromOutput,
    }
}

/// The type a constant literal names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ConstLitTy {
    Bool,
    Char,
    /// An integer with its suffix, if written.
    Int(Option<IntSuffix>),
}

/// A literal const argument's value: little-endian bits of its type's width.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ConstLit {
    ty: ConstLitTy,
    bits: u128,
    negative: bool,
}

/// The checker's node of an integer suffix's type.
fn int_suffix_node(s: Option<IntSuffix>) -> Option<tc::PNode> {
    match s? {
        IntSuffix::Int(i) => Some(tc::PNode::Int(i)),
        IntSuffix::Uint(u) => Some(tc::PNode::Uint(u)),
    }
}

/// The value of integer literal `lit` as written, with no sign (decimal, `0x`, `0o` or `0b`,
/// `_` separators, an optional suffix: `0x1f`, `1_000u16`), and its suffix; `None` when `lit`
/// is no integer literal or its value does not fit `u128`. The one reader of an integer
/// literal's text here ([`const_literal`], [`Conv::expr`]).
fn int_literal(lit: &str) -> Option<(u128, Option<IntSuffix>)> {
    let Some(Lit::Int(suffix)) = blaze_zir::body::lit::lit_of(blaze_zir::SyntaxKind::INT_NUMBER, lit) else { return None };
    let (digits, radix) = match lit.get(..2) {
        Some("0x" | "0X") => (lit.get(2..)?, 16),
        Some("0o" | "0O") => (lit.get(2..)?, 8),
        Some("0b" | "0B") => (lit.get(2..)?, 2),
        Some(_) | None => (lit, 10),
    };
    let mut value: u128 = 0;
    let mut any = false;
    for ch in digits.chars() {
        if ch == '_' {
            continue;
        }
        // The suffix starts at the first character that is no digit of the radix.
        let Some(d) = ch.to_digit(radix) else { break };
        value = value.checked_mul(u128::from(radix))?.checked_add(u128::from(d))?;
        any = true;
    }
    if !any {
        return None;
    }
    Some((value, suffix))
}

/// The value of `text` as a literal constant (`true`, `'x'`, `4`, `0xffu8`, `-1i32`); `None`
/// for anything else. A negative value is the two's complement at its suffix's width; a
/// pointer-sized one (`isize`) has no width without the target and is `None`, as is a value
/// that does not fit its suffix's type.
fn const_literal(text: &str) -> Option<ConstLit> {
    match text {
        "true" => return Some(ConstLit { ty: ConstLitTy::Bool, bits: 1, negative: false }),
        "false" => return Some(ConstLit { ty: ConstLitTy::Bool, bits: 0, negative: false }),
        _ => {}
    }
    if let Some(inner) = text.strip_prefix('\'').and_then(|t| t.strip_suffix('\'')) {
        let mut cs = inner.chars();
        let c = cs.next()?;
        if c == '\\' || cs.next().is_some() {
            return None;
        }
        return Some(ConstLit { ty: ConstLitTy::Char, bits: u128::from(u32::from(c)), negative: false });
    }
    let (negative, lit) = match text.strip_prefix('-') {
        Some(rest) => (true, rest.trim_start()),
        None => (false, text),
    };
    let (value, suffix) = int_literal(lit)?;
    let width = match suffix {
        None => 128,
        Some(IntSuffix::Int(IntTy::Isize) | IntSuffix::Uint(UintTy::Usize)) if negative => return None,
        Some(IntSuffix::Int(IntTy::Isize) | IntSuffix::Uint(UintTy::Usize)) => 64,
        Some(IntSuffix::Int(IntTy::I8) | IntSuffix::Uint(UintTy::U8)) => 8,
        Some(IntSuffix::Int(IntTy::I16) | IntSuffix::Uint(UintTy::U16)) => 16,
        Some(IntSuffix::Int(IntTy::I32) | IntSuffix::Uint(UintTy::U32)) => 32,
        Some(IntSuffix::Int(IntTy::I64) | IntSuffix::Uint(UintTy::U64)) => 64,
        Some(IntSuffix::Int(IntTy::I128) | IntSuffix::Uint(UintTy::U128)) => 128,
        Some(IntSuffix::Int(IntTy::Bits(w))) | Some(IntSuffix::Uint(UintTy::Bits(w))) => u32::from(w.get()),
    };
    if !(1..=128).contains(&width) {
        return None;
    }
    let signed = matches!(suffix, Some(IntSuffix::Int(_)));
    if negative && !signed && suffix.is_some() {
        return None;
    }
    let mask = if width == 128 { u128::MAX } else { (1u128 << width) - 1 };
    let bits = if negative {
        // `-x` fits a signed type of `width` bits when x <= 2^(width-1).
        if suffix.is_some() && value > 1u128 << (width - 1) {
            return None;
        }
        value.wrapping_neg() & mask
    } else {
        let max = if signed { (1u128 << (width - 1)) - 1 } else { mask };
        if value > max {
            return None;
        }
        value
    };
    Some(ConstLit { ty: ConstLitTy::Int(suffix), bits, negative })
}

/// `asm!` converted (INTRINSICS.md P9b).
mod asm;

fn len(n: usize) -> Result<u32, Refused> {
    crate::table_index(n).map_err(Refused::Check)
}

/// The exclusive end must fit the same index type as the start and count.
fn list_span(offset: usize, count: u32) -> Result<List, Refused> {
    let start = len(offset)?;
    start.checked_add(count).ok_or(CheckError::Limit(tc::Limit::Table))?;
    Ok(List { start, len: count })
}

/// Sentinel [`tc::RecordSchema`] recorded in [`tc::BodyView::record_expr_schemas`] when an
/// anonymous `Expr::Record` carries two or more spread bases (`.{ ..a, ..b, c: 3 }`). Its `base`
/// is `StructBase::Expr(synth_tuple)` where `exprs[synth_tuple]` is `Expr::Tuple { elems }`
/// holding the spread base expressions in left-to-right source order.
pub const MULTI_SPREAD_RECORD_SCHEMA: tc::RecordSchema = tc::RecordSchema(
    crate::StableHasher::new("record-multi-spread-marker").finish(),
);

/// If `expr` is a multi-spread structural record literal (`.{ ..a, ..b, .. }`), returns its
/// spread base expressions in left-to-right source order. Returns `None` for single-base FRU,
/// defaults, base-less literals, and a user-written single spread of a tuple (`.{ ..(a, b) }`).
pub fn multi_spread_bases<'a>(
    body: &tc::BodyView<'a>,
    expr: ExprId,
    base: tc::StructBase,
) -> Option<&'a [ExprId]> {
    let tc::StructBase::Expr(base_id) = base else { return None };
    if body.record_expr_schema(expr) != Some(MULTI_SPREAD_RECORD_SCHEMA) {
        return None;
    }
    let tc::Expr::Tuple { elems } = body.exprs.get(base_id.ix()).copied()? else {
        return None;
    };
    let Ok(slice) = body.expr_list(elems) else { return None };
    (slice.len() >= 2).then_some(slice)
}

// Bound speculative allocation before decoding the rows. Valid large columns grow on demand.
const INITIAL_ROWS: usize = 4096;

/// Scratch rows are ordinary values. Release their buffer on refusal as well as success.
#[inline]
fn scratch_vec<'a, T>(capacity: usize) -> GuardedVec<'a, T> using alloc: Alloc<'a> {
    GuardedVec::with_capacity_in(capacity.min(INITIAL_ROWS), alloc)
}

struct Conv<'v, 't, 'x, 'y, 'a> {
    v: &'v ZirBodyView<'v>,
    tys: &'x mut PortableTys<'y>,
    types: &'t mut dyn Types,
    out: &'x mut TypeckBody,
    /// Per pattern: it is a slice's `..` (or the `..` under its `x @ ..`), the one `..` that is
    /// in a list and so has a type, the subslice's.
    slice_rest: &'x [bool],
    /// Set when any `Expr::ReflectedField` (`x.[f]`) appeared in the body so post-`wire_inline_fors`
    /// verification can refuse any `x.[f]` left outside a `for const` / `inline for` loop.
    has_reflected_field: bool,
    /// Synthetic `Expr::Tuple` nodes queued for multi-spread record literals (`.{ ..a, ..b }`),
    /// appended immediately after `0..view.exprs.len()` so ZIR `ExprId` numbering stays 1-to-1.
    synth_spread_tuples: GuardedVec<'a, (ExprId, List, tc::Range, tc::Edition)>,
}

impl Conv<'_, '_, '_, '_, '_> {
    fn refuse<T>(&self, what: &'static str, r: BodyRange) -> Result<T, Refused> {
        Err(Refused::Form { what, range: self.v.site(r)? })
    }

    fn name(&self, n: NameIdx) -> Result<Name, Refused> {
        Ok(Name(self.v.name(n)?))
    }

    fn ty(&mut self, t: TypeId) -> Result<PTy, Refused> {
        self.types.ty(self.v, t, self.tys)
    }

    fn opt_ty(&mut self, t: Option<TypeId>) -> Result<Option<PTy>, Refused> {
        t.map(|t| self.ty(t)).transpose()
    }

    /// Walks a closure parameter's written type `root` by structural child-index path, recording
    /// every explicitly written non-elided lifetime (`'static` or a named enclosing lifetime,
    /// never `'_`, an omitted lifetime, or a lifetime bound by an inner `for<..>` binder).
    /// Keying by structural `(path, own)` avoids depending on sibling types' lifetime slot counts
    /// (e.g. `&mut Vec<(X64Loc, X64Loc), Alloc<'a>>`).
    fn record_closure_param_regions(&mut self, closure: ExprId, param: u32, root: TypeId) -> Result<(), Refused> using alloc: Alloc<'_> {
        #[derive(Clone, Copy)]
        enum Frame {
            Visit(TypeId, Option<u64>),
            PopBound(usize),
        }
        let classify = |v: &ZirBodyView<'_>, nm: NameIdx, bound: &[Name; 32], bound_len: usize| -> Result<Option<tc::WrittenRegion>, Refused> {
            let text = v.name_text(nm)?;
            if text == "'static" {
                Ok(Some(tc::WrittenRegion::Static))
            } else if text == "'_" {
                Ok(None)
            } else {
                let name = Name(v.name(nm)?);
                if bound.iter().take(bound_len).any(|&b| b == name) {
                    Ok(None)
                } else {
                    Ok(Some(tc::WrittenRegion::Named))
                }
            }
        };
        let limit = BadRow { column: "closure parameter regions", tag: u16::MAX };
        let mut walk = RegionWalk::<Frame, 64>::new(
            Frame::Visit(root, Some(tc::ClosureParamRegion::ROOT)), 256, limit.column,
        );
        let mut bound: [Name; 32] = [Name(0); 32];
        let mut bound_len = 0usize;
        while let Some(frame) = walk.pop()? {
            let (tid, path) = match frame {
                Frame::PopBound(prev) => {
                    bound_len = prev;
                    continue;
                }
                Frame::Visit(tid, path) => (tid, path),
            };
            // A wide or deep subtree can be region-free. Keep walking it and
            // require an encodable path only when emitting a region record.
            let child = |t, index| Frame::Visit(t, path.and_then(|p| tc::ClosureParamRegion::push_step(p, index)));
            match self.v.ty(tid)? {
                TypeRef::Ref { lifetime, inner, .. } | TypeRef::OutRef { lifetime, inner } => {
                    if let Some(nm) = lifetime {
                        if let Some(kind) = classify(self.v, nm, &bound, bound_len)? {
                            self.out.closure_param_regions.push(tc::ClosureParamRegion {
                                closure,
                                param,
                                path: path.ok_or(limit)?,
                                own: 0,
                                kind,
                            });
                        }
                    }
                    walk.push(child(inner, 0))?;
                }
                TypeRef::Ptr { inner, .. }
                | TypeRef::Array { elem: inner, .. }
                | TypeRef::Slice(inner)
                | TypeRef::Pat { base: inner, .. }
                | TypeRef::Refined { base: inner, .. } => {
                    walk.push(child(inner, 0))?;
                }
                TypeRef::Tuple(elems) => {
                    let ids = self.v.ids(elems)?;
                    for (ci, &id) in ids.iter().enumerate().rev() {
                        walk.push(child(TypeId(id), len(ci)?))?;
                    }
                }
                TypeRef::FnPtr { params, ret, .. } => {
                    let mut ci = 0;
                    for &row in self.v.rows(params)? {
                        let p = Param::decode(row)?;
                        if !p.variadic {
                            if let Some(ty) = p.ty {
                                walk.push(child(ty, ci))?;
                                ci += 1;
                            }
                        }
                    }
                    if let Some(ret_ty) = ret {
                        walk.push(child(ret_ty, ci))?;
                    }
                }
                TypeRef::For { binder, inner } => {
                    let prev_bound = bound_len;
                    for &row in self.v.rows(binder)? {
                        if let GenericParam::Lifetime { name, .. } = GenericParam::decode(row)? {
                            let nm = self.name(name)?;
                            *bound.get_mut(bound_len).ok_or(limit)? = nm;
                            bound_len += 1;
                        }
                    }
                    if bound_len != prev_bound {
                        walk.push(Frame::PopBound(prev_bound))?;
                    }
                    walk.push(Frame::Visit(inner, path))?;
                }
                TypeRef::Path(path_idx) => {
                    let p = self.v.path(path_idx)?;
                    let segs = self.v.segments(p)?;
                    let Some((&last, earlier)) = segs.split_last() else { continue };
                    let mut earlier_has_args = false;
                    for &n in earlier {
                        let es = Segment::decode(n)?;
                        if es.kind == SegKind::Anchor || es.has_args || es.parenthesized {
                            earlier_has_args = true;
                            break;
                        }
                    }
                    if earlier_has_args {
                        continue;
                    }
                    let s = Segment::decode(last)?;
                    if s.kind == SegKind::SelfTy || s.kind == SegKind::Anchor || s.parenthesized || s.return_notation || !s.has_args {
                        continue;
                    }
                    let rows = self.v.rows(s.args)?;
                    let mut lt_idx = 0u32;
                    let mut arg_idx = 0u32;
                    for &row in rows {
                        match GenericArg::decode(row)? {
                            GenericArg::Lifetime(nm) => {
                                if let Some(kind) = classify(self.v, nm, &bound, bound_len)? {
                                    self.out.closure_param_regions.push(tc::ClosureParamRegion {
                                        closure,
                                        param,
                                        path: path.ok_or(limit)?,
                                        own: lt_idx,
                                        kind,
                                    });
                                }
                                lt_idx += 1;
                            }
                            GenericArg::Type(t) => {
                                walk.push(child(t, arg_idx))?;
                                arg_idx += 1;
                            }
                            GenericArg::Const(_) => {
                                arg_idx += 1;
                            }
                            GenericArg::AssocType { .. }
                            | GenericArg::AssocConst { .. }
                            | GenericArg::AssocBound { .. } => {}
                        }
                    }
                }
                TypeRef::Infer => {
                    self.out.closure_param_regions.push(tc::ClosureParamRegion {
                        closure,
                        param,
                        path: path.ok_or(limit)?,
                        own: 0,
                        kind: tc::WrittenRegion::Inferred,
                    });
                }
                TypeRef::InRegion { ty, .. } => walk.push(Frame::Visit(ty, path))?,
                TypeRef::Dyn(..) | TypeRef::Impl(..) | TypeRef::Never | TypeRef::Macro(..) | TypeRef::Record(..)
                | TypeRef::Union(..) | TypeRef::Error => {}
            }
        }
        Ok(())
    }

    /// Each argument of the call of `callee` with `args` that is an anonymous constant at a
    /// `#[rustc_legacy_const_generics]` position: its term, by the caller
    /// ([`Types::legacy_term`]), into `legacy_args`. Only a plain path callee can name such a
    /// fn (blaze-typeck rules/legacy_const.rs). The forms blaze-typeck's `legacy_term` reads
    /// itself are not asked (a literal, `-` of one, a path or a local, through parentheses),
    /// so a call costs a question only for an argument written as an expression. A gap is a
    /// hole with the gap listed ([`Conv::term`]).
    fn legacy_args(&mut self, callee: ExprId, args: List) -> Result<(), Refused> using alloc: Alloc<'_> {
        let Expr::Path(path) = self.v.expr(callee)? else { return Ok(()) };
        for (position, &a) in self.v.ids(args)?.iter().enumerate() {
            let arg = ExprId(a);
            let mut x = arg;
            let mut remaining = self.v.exprs.len();
            while let Expr::Paren(inner) = self.v.expr(x)? {
                remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(tc::Limit::Steps))?;
                x = inner;
            }
            let expr = self.v.expr(x)?;
            let own = if let Expr::Unary { op: UnOp::Neg, operand } = expr {
                matches!(self.v.expr(operand)?, Expr::Lit(_) | Expr::Paren(_))
            } else {
                matches!(expr, Expr::Lit(_) | Expr::Path(_) | Expr::Local { .. } | Expr::Missing)
            };
            if own {
                continue;
            }
            let Some(term) = self.types.legacy_term(self.v, path, len(position)?, arg, self.tys)? else { continue };
            let r = self.v.expr_range(arg)?;
            let t = self.term(term, ConstSite::LegacyArg, r)?;
            self.out.legacy_args.push((arg, t));
        }
        Ok(())
    }

    fn exprs(&mut self, l: List) -> Result<List, Refused> using alloc: Alloc<'_> {
        let ids = self.v.ids(l)?;
        let list = list_span(self.out.expr_lists.len(), l.len)?;
        self.out.expr_lists.extend_from_iter(ids.iter().map(|&i| ExprId(i)));
        Ok(list)
    }

    fn pats(&mut self, l: List) -> Result<List, Refused> using alloc: Alloc<'_> {
        let ids = self.v.ids(l)?;
        let list = list_span(self.out.pat_lists.len(), l.len)?;
        self.out.pat_lists.extend_from_iter(ids.iter().map(|&i| PatId(i)));
        Ok(list)
    }

    fn stmts(&mut self, l: List) -> Result<List, Refused> using alloc: Alloc<'_> {
        let ids = self.v.ids(l)?;
        let list = list_span(self.out.stmt_lists.len(), l.len)?;
        self.out.stmt_lists.extend_from_iter(ids.iter().map(|&i| StmtId(i)));
        Ok(list)
    }

    /// Generic arguments of a segment or a method call, and whether any is not a lifetime.
    ///
    /// Lifetime arguments are dropped: the checker erases regions (rustc's typeck sees none),
    /// and a list of lifetimes alone leaves the types to inference, as `Cow::<'a>::from`
    /// does in Rust (lifetimes may be written without the types after them). The path
    /// segment or method scope places each written constant in its enclosing block.
    fn type_args(&mut self, l: List, r: BodyRange, on: ArgList) -> Result<(List, bool), Refused> using alloc: Alloc<'_> {
        let rows = self.v.rows(l)?;
        let mut at = scratch_vec::<PTy>(0);
        // Where each argument in `at` is written (BodyView::type_list_ranges), index for index.
        let mut ranges = scratch_vec::<tc::Range>(0);
        let mut has_const = false;
        for &n in rows {
            // The argument's place among the segment's type and const arguments: `at` holds
            // exactly those made before it.
            let index = len(at.len())?;
            match GenericArg::decode(n)? {
                // One plain name (`foo::<N>()`, `W::<SIZE>`) parses as a type and is a type
                // or a constant by what it resolves to: the caller's ([`Types::name_arg`]).
                GenericArg::Type(t) => {
                    let tr = self.v.type_range(t)?;
                    ranges.push(range(self.v.site(tr)?));
                    match bare_arg_name(self.v, t)? {
                        Some(name) => {
                            let term = self.types.name_arg(self.v, t, name, self.tys)?;
                            at.push(self.term(term, ConstSite::Arg, tr)?);
                        }
                        None => at.push(self.ty(t)?),
                    }
                }
                GenericArg::Lifetime(_) => {}
                GenericArg::Const(c) => {
                    has_const = true;
                    ranges.push(range(self.v.site(self.v.const_range(c)?)?));
                    at.push(self.const_arg(c, on, index)?);
                }
                GenericArg::AssocType { .. } | GenericArg::AssocConst { .. } | GenericArg::AssocBound { .. } => return self.refuse("an associated item constraint", r),
            }
        }
        let args = list_span(self.out.type_lists.len(), len(at.len())?)?;
        self.out.type_lists.extend_from_slice(&at);
        // Nested types can append lists during conversion. Only now is the
        // segment's start known. Count slots after erasing lifetimes.
        if has_const {
            let mut slot = args.start;
            for &n in rows {
                match GenericArg::decode(n)? {
                    GenericArg::Lifetime(_) => continue,
                    GenericArg::Const(c) => self.types.const_arg_slot(c, slot),
                    GenericArg::Type(_) => {}
                    GenericArg::AssocType { .. } | GenericArg::AssocConst { .. } | GenericArg::AssocBound { .. } => return self.refuse("an associated item constraint", r),
                }
                slot = slot.checked_add(1).ok_or(CheckError::Limit(tc::Limit::Table))?;
            }
        }
        // Pad over lists pushed with no ranges (a type alias's expansion), then align.
        self.out.type_list_ranges.resize(idx(args.start), tc::Range::default());
        self.out.type_list_ranges.extend_from_slice(&ranges);
        Ok((args, !at.is_empty()))
    }

    /// The caller's answer for a const term written at `r`: its type, or a hole (`_`, which
    /// the checker makes a const variable) with the gap listed ([`TypeckBody::const_gaps`]):
    /// the body goes on.
    fn term(&mut self, term: ConstTerm, site: ConstSite, r: BodyRange) -> Result<PTy, Refused> using alloc: Alloc<'_> {
        match term {
            ConstTerm::Is(t) => Ok(t),
            ConstTerm::Gap(why) => {
                let range = self.v.site(r)?;
                // A caller that does not read the gaps must never get a hole it would take
                // for a checked constant: for it the gap is the body's refusal, by name.
                if !self.types.takes_const_gaps() {
                    return Err(Refused::Form { what: why.refusal(), range });
                }
                self.out.const_gaps.push(ConstGap { why, site, range });
                Ok(self.tys.intern(tc::PNode::Infer).map_err(Refused::Check)?)
            }
        }
    }

    /// A const argument written as a constant (the Reference, "Generic arguments": a literal,
    /// a negated literal or a block; a path parses as a type argument and comes through
    /// [`Types::name_arg`]): `true`/`false`, a plain `char` and an integer become a
    /// `ConstValue`. An unsuffixed integer's type is a hole the checker fills from the
    /// parameter's declared type. A block or a path is the caller's ([`Types::const_term`]);
    /// what it cannot value, and a negated literal without a suffix, is a hole with its gap
    /// listed ([`Conv::term`]), never the body's refusal.
    fn const_arg(&mut self, c: ConstIdx, place: ArgList, index: u32) -> Result<PTy, Refused> using alloc: Alloc<'_> {
        let r = self.v.const_range(c)?;
        let text = self.v.text_at(r)?.trim();
        let unbraced = text.strip_prefix('{').and_then(|t| t.strip_suffix('}')).map(str::trim);
        let value = const_literal(text).or_else(|| {
            unbraced.and_then(const_literal).filter(|v| {
                !matches!(
                    v.ty,
                    ConstLitTy::Int(None | Some(IntSuffix::Int(IntTy::Isize) | IntSuffix::Uint(UintTy::Usize)))
                )
            })
        });
        let Some(value) = value else {
            let term = match place {
                ArgList::Path { path, segment } => self.types.const_term_at(self.v, c, ArgAt { path, segment, index }, self.tys)?,
                ArgList::Method(scope) => self.types.method_const_term(self.v, c, scope, self.tys)?,
            };
            return self.term(term, ConstSite::Arg, r);
        };
        let ty = match value.ty {
            ConstLitTy::Bool => tc::PNode::Bool,
            ConstLitTy::Char => tc::PNode::Char,
            ConstLitTy::Int(s) => match int_suffix_node(s) {
                Some(n) => n,
                None if value.negative => return self.term(ConstTerm::Gap(ConstGapWhy::NegativeNoSuffix), ConstSite::Arg, r),
                None => tc::PNode::Infer,
            },
        };
        let ty = self.tys.intern(ty).map_err(Refused::Check)?;
        Ok(self.tys.intern(tc::PNode::ConstValue { ty, bits: value.bits }).map_err(Refused::Check)?)
    }

    /// A body path; `anchors` admits a qualified path (`<T as Tr>::x`, `<T>::x`), which names a
    /// value only. `ns` is the namespace its site resolves it in ([`PathNs`]).
    fn path(&mut self, p: PathIdx, anchors: bool, ns: PathNs) -> Result<PathIdx, Refused> using alloc: Alloc<'_> {
        let r = self.v.path_range(p)?;
        let path = self.v.path(p)?;
        if let Some(l) = path.lang {
            let Some(scope) = path.scope else { return self.refuse("a path with no scope", r) };
            let at = PathIdx(len(self.out.paths.len())?);
            self.out.paths.push(tc::BodyPath { scope, segments: List::EMPTY, lang: Some(lang(l)), anchor: None, inferred_enum: false });
            self.out.path_marks.push(None);
            self.out.path_ns.push(ns);
            return Ok(at);
        }
        let Some(scope) = path.scope else { return self.refuse("a path with no scope", r) };
        let mut segs = scratch_vec::<tc::Segment>(0);
        // `::x` (the Reference, "Paths": a global path) starts at the root rustc names
        // `{{root}}`: the crate root in edition 2015, the extern prelude from 2018. The world's
        // resolution reads it as its first segment, as it reads `crate` and `super`.
        // Where each of `segs` is written (BodyView::segment_ranges); `{{root}}` is no text.
        let mut seg_ranges = scratch_vec::<tc::Range>(0);
        if path.absolute {
            segs.push(tc::Segment { name: Name::of("{{root}}"), generic_args: List::EMPTY, has_args: false });
            seg_ranges.push(tc::Range::default());
        }
        let rows = self.v.segments(path)?;
        let mut anchor = None;
        let mut rest = rows;
        let head = match rows.split_first() {
            Some((&first, after)) => Some((Segment::decode(first)?, after)),
            None => None,
        };
        if let Some((s, after)) = head.filter(|(s, _)| s.kind == SegKind::Anchor) {
            if !anchors {
                return self.refuse("a qualified path (`<T as Tr>::x`) naming a struct", r);
            }
            // `<T>::x`, `<T>::Assoc::x`, `<T as Tr>::x`, or `<T as Tr>::Assoc::x` through an
            // associated type (e.g. Cranelift's `<M>::I::rc_for_type`).
            if after.is_empty() || after.len() > 2 {
                return self.refuse("a qualified path with more than two segments after `<T>` or `<T as Tr>`", r);
            }
            let Some(t) = s.ty else { return self.refuse("a path anchor with no type", r) };
            let ty = self.ty(t)?;
            let trait_ = match s.trait_ {
                None => None,
                Some(tt) => {
                    let TypeRef::Path(tp) = self.v.ty(tt)? else {
                        return self.refuse("a path anchor whose trait is not a path", r);
                    };
                    Some(self.trait_path(tp, scope)?)
                }
            };
            let ty_range = range(self.v.site(self.v.type_range(t)?)?);
            anchor = Some(tc::Anchor { ty, trait_, ty_range });
            rest = after;
        }
        self.push_segments(p, rest, r, &mut segs, &mut seg_ranges)?;
        // A segment naming a type alias whose aliased type fixes arguments takes the aliased
        // type's arguments ([`Types::alias_args`]: the alias expanded at the path).
        if anchor.is_none() {
            let lead = segs.len().checked_sub(rest.len()).ok_or(CheckError::Limit(tc::Limit::Table))?;
            let mut expanded = scratch_vec::<PTy>(0);
            let named = {
                let mut written = scratch_vec::<&[PTy]>(0);
                for s in segs.iter().skip(lead) {
                    let args = tc::body::slice("type_lists", &self.out.type_lists, s.generic_args)?;
                    written.push(args);
                }
                self.types.alias_args(self.v, p, ns, &written, self.tys, &mut |t| expanded.push(t))?
            };
            if let Some(i) = named {
                let Some(seg) = lead.checked_add(idx(i)).and_then(|at| segs.get_mut(at)) else {
                    return self.refuse("a type alias's segment past its path", r);
                };
                let new = list_span(self.out.type_lists.len(), len(expanded.len())?)?;
                self.out.type_lists.extend_from_slice(&expanded);
                self.types.copy_arg_slots(seg.generic_args, new);
                seg.generic_args = new;
                seg.has_args = !expanded.is_empty();
            }
        }
        let segments = list_span(self.out.segments.len(), len(segs.len())?)?;
        self.out.segments.extend_from_slice(&segs);
        self.out.segment_ranges.resize(idx(segments.start), tc::Range::default());
        self.out.segment_ranges.extend_from_slice(&seg_ranges);
        let at = PathIdx(len(self.out.paths.len())?);
        let mark = self.v.mark_of_path(p)?;
        self.out.paths.push(tc::BodyPath { scope, segments, lang: None, anchor, inferred_enum: false });
        self.out.path_marks.push(mark);
        self.out.path_ns.push(ns);
        Ok(at)
    }

    /// The trait of a path anchor, `Tr` of `<T as Tr>::x`, as a path with no anchor of its own.
    fn trait_path(&mut self, p: PathIdx, scope: ScopeId) -> Result<PathIdx, Refused> using alloc: Alloc<'_> {
        let r = self.v.path_range(p)?;
        let path = self.v.path(p)?;
        if path.lang.is_some() {
            return self.refuse("a lang item's path as an anchor's trait", r);
        }
        let mut segs = scratch_vec::<tc::Segment>(0);
        let mut seg_ranges = scratch_vec::<tc::Range>(0);
        if path.absolute {
            segs.push(tc::Segment { name: Name::of("{{root}}"), generic_args: List::EMPTY, has_args: false });
            seg_ranges.push(tc::Range::default());
        }
        let rows = self.v.segments(path)?;
        self.push_segments(p, rows, r, &mut segs, &mut seg_ranges)?;
        let segments = list_span(self.out.segments.len(), len(segs.len())?)?;
        self.out.segments.extend_from_slice(&segs);
        self.out.segment_ranges.resize(idx(segments.start), tc::Range::default());
        self.out.segment_ranges.extend_from_slice(&seg_ranges);
        let at = PathIdx(len(self.out.paths.len())?);
        let mark = self.v.mark_of_path(p)?;
        self.out.paths.push(tc::BodyPath { scope: path.scope.unwrap_or(scope), segments, lang: None, anchor: None, inferred_enum: false });
        self.out.path_marks.push(mark);
        // `PathSource::Trait`: a trait is in the type namespace.
        self.out.path_ns.push(PathNs::Type);
        Ok(at)
    }

    /// Synthesizes a single-segment inferred-enum `BodyPath` for `.Variant` (unit, tuple, or
    /// struct variant expression or pattern). Resolved bidirectionally in `blaze-typeck` against
    /// the expected enum type and lowered through the exact same `Def::Ctor` path as `Enum::Variant`.
    fn inferred_variant_path(&mut self, name: NameIdx, ns: PathNs) -> Result<PathIdx, Refused> using alloc: Alloc<'_> {
        let variant_name = self.name(name)?;
        let written = range(self.v.site(self.v.name_range(name)?)?);
        let segments = list_span(self.out.segments.len(), 1)?;
        self.out.segments.push(tc::Segment {
            name: variant_name,
            generic_args: List::EMPTY,
            has_args: false,
        });
        self.out.segment_ranges.resize(idx(segments.start), tc::Range::default());
        self.out.segment_ranges.push(written);
        let at = PathIdx(len(self.out.paths.len())?);
        self.out.paths.push(tc::BodyPath {
            scope: ScopeId(0),
            segments,
            lang: None,
            anchor: None,
            inferred_enum: true,
        });
        self.out.path_marks.push(None);
        self.out.path_ns.push(ns);
        Ok(at)
    }

    /// Named segments (no anchor) onto `segs`, and where each is written onto `ranges` (empty
    /// for a keyword segment: `self`, `super`, `crate`, `Self`, `$crate` have no name row).
    /// `rows` are the last segment rows of the path `p` (after its anchor, if any).
    fn push_segments(
        &mut self,
        p: PathIdx,
        rows: &[Node],
        r: BodyRange,
        segs: &mut GuardedVec<'_, tc::Segment>,
        ranges: &mut GuardedVec<'_, tc::Range>,
    ) -> Result<(), Refused> using alloc: Alloc<'_> {
        // Each row's index among ALL of `p`'s segment rows ([`ArgAt::segment`]): `rows` is a
        // suffix of them.
        let all = self.v.segments(self.v.path(p)?)?.len();
        let Some(skip) = all.checked_sub(rows.len()) else { return self.refuse("a path's segments past its rows", r) };
        for (k, &n) in rows.iter().enumerate() {
            let segment = len(skip + k)?;
            let s = Segment::decode(n)?;
            let written = if let (SegKind::Ident, Some(n)) = (s.kind, s.name) {
                range(self.v.site(self.v.name_range(n)?)?)
            } else {
                tc::Range::default()
            };
            let name = match (s.kind, s.name) {
                (SegKind::Ident, Some(n)) => self.name(n)?,
                (SegKind::SelfMod, _) => Name::of("self"),
                (SegKind::Super, _) => Name::of("super"),
                (SegKind::Crate, _) => Name::of("crate"),
                (SegKind::SelfTy, _) => Name::of("Self"),
                (SegKind::DollarCrate, _) => Name::of("$crate"),
                (SegKind::Anchor, _) => return self.refuse("a path anchor after a path's first segment", r),
                (SegKind::Ident, None) => return self.refuse("a segment with no name", r),
            };
            if s.parenthesized || s.return_notation {
                return self.refuse("parenthesized arguments in a body path", r);
            }
            let (generic_args, has_args) = if s.has_args { self.type_args(s.args, r, ArgList::Path { path: p, segment })? } else { (List::EMPTY, false) };
            segs.push(tc::Segment { name, generic_args, has_args });
            ranges.push(written);
        }
        Ok(())
    }

    fn lit(&self, l: Lit, _r: BodyRange) -> Result<tc::Lit, Refused> {
        // The body's ranges are sites (rule 71): a literal an expansion made sits at its
        // outermost call. Its value is never read at a range of the typeck body: its readers
        // take it from the view (`ZirBodyView::text_at` of the node's own range), as consteval's
        // `Lits` and the ladder's literal tables do.
        Ok(match l {
            Lit::Bool(b) => tc::Lit::Bool(b),
            Lit::Char => tc::Lit::Char,
            Lit::Str => tc::Lit::Str,
            Lit::ByteStr(n) => tc::Lit::ByteStr(n),
            Lit::Int(s) => tc::Lit::Int(s),
            Lit::Float(f) => tc::Lit::Float(f),
            // Byte literals have type u8. Expressions and patterns share the decoder in pat_end.
            Lit::Byte => tc::Lit::Int(Some(tc::IntSuffix::Uint(tc::UintTy::U8))),
            Lit::CStr => tc::Lit::CStr,
        })
    }

    fn expr(&mut self, e: ExprId, macro_written: bool) -> Result<tc::Expr, Refused> using alloc: Alloc<'_> {
        let r = self.v.expr_range(e)?;
        Ok(match self.v.expr(e)? {
            Expr::Missing => tc::Expr::Missing,
            Expr::Lit(l) => {
                // Conversion visits ids in order. Read the magnitude once, even for
                // literals inside parentheses or beneath unary negation.
                if matches!(l, Lit::Int(_) | Lit::Byte) {
                    if let Some(PatEnd::Int { neg: false, magnitude }) = pat_end(self.v.text_at(r)?) {
                        self.out.call_arg_ints.try_push((e, magnitude)).map_err(|r| crate::error::table_alloc(r.why))?;
                    }
                }
                tc::Expr::Lit(self.lit(l, r)?)
            }
            Expr::Local { pat, .. } => tc::Expr::Local(pat),
            Expr::Path(p) => tc::Expr::Path(self.path(p, true, PathNs::Value)?),
            Expr::Paren(i) => tc::Expr::Paren(i),
            Expr::Block { stmts, tail, scope, kind } => {
                let stmts = self.stmts(stmts)?;
                match kind {
                    // A `try` block is a block its `?`s break to, its tail already `Try::from_output`.
                    BlockKind::Plain | BlockKind::Try => {}
                    BlockKind::Unsafe => {
                        self.out.unsafe_blocks.push(e);
                        let hazards = self.v.block_hazards(e).unwrap_or(blaze_zir::UnsafeHazards::Invalid);
                        self.tys.body.block_hazards.try_push((e, hazards)).map_err(|r| tc::error::table_alloc(r.why))?;
                    }
                    BlockKind::Ghost => self.out.ghost_blocks.push(e),
                    BlockKind::Proof => self.out.proof_blocks.push(e),
                    BlockKind::Const => return Ok(tc::Expr::ConstBlock { stmts, tail, scope }),
                }
                tc::Expr::Block { stmts, tail, scope }
            }
            Expr::If { cond, then, else_ } => tc::Expr::If { cond, then, else_ },
            Expr::Let { pat, init } => tc::Expr::Let { pat, init },
            Expr::Match { scrutinee, arms, source } => {
                // A whole item emitted by a macro has item-relative ranges. Its
                // `match` token carries the expansion mark even inside those ranges.
                if source != MatchSource::Normal || r.in_expansion() || macro_written {
                    self.out.synthetic_matches.push(e);
                }
                let list = list_span(self.out.arms.len(), arms.len)?;
                for &n in self.v.rows(arms)? {
                    let a = Arm::decode(n)?;
                    self.out.arms.push(tc::Arm { pat: a.pat, guard: a.guard, body: a.body });
                }
                tc::Expr::Match { scrutinee, arms: list }
            }
            Expr::Loop { body, source, cost } => {
                if cost != tc::LoopCost::Normal {
                    self.out.loop_marks.push((e, cost));
                }
                if let LoopSource::ForIndices { pat, col_root } = source {
                    self.out.for_indices_loops.push(tc::ForIndicesLoop { loop_expr: e, pat, col_root });
                }
                tc::Expr::Loop { body }
            }
            Expr::Break { value, target: Some(target) } => tc::Expr::Break { value, target },
            Expr::Break { target: None, .. } => return self.refuse("a break with no target", r),
            Expr::Continue { target: Some(target) } => tc::Expr::Continue { target },
            Expr::Continue { target: None } => return self.refuse("a continue with no target", r),
            Expr::Return { value } => tc::Expr::Return { value },
            Expr::Become { value } => tc::Expr::Become { value },
            Expr::Yield { .. } => return self.refuse("`yield`", r),
            Expr::Call { callee, args } => {
                self.legacy_args(callee, args)?;
                tc::Expr::Call { callee, args: self.exprs(args)? }
            }
            Expr::MethodCall { row, scope } => {
                let m = MethodCall::decode(self.v.row(row)?)?;
                let generic_args = if m.has_args { self.type_args(m.generic_args, r, ArgList::Method(scope))?.0 } else { List::EMPTY };
                if m.has_args {
                    let rows = self.v.rows(m.generic_args)?;
                    let mut only_ty: Option<TypeId> = None;
                    let mut multi = false;
                    for &n in rows {
                        if let GenericArg::Type(t) = GenericArg::decode(n)? {
                            if only_ty.is_some() {
                                multi = true;
                                break;
                            }
                            only_ty = Some(t);
                        }
                    }
                    if !multi {
                        if let Some(tid) = only_ty {
                            self.record_callable_type_regions(e, tid)?;
                        }
                    }
                }
                // Ascending: expressions are converted in id order (`to_typeck`). An entry out of
                // order is never misread: blaze-typeck's binary search returns only `e`'s own.
                self.out.method_name_ranges.push((e, range(self.v.site(self.v.name_range(m.name)?)?)));
                if let Ok(raw) = self.v.name_text(m.name) {
                    let text = raw.strip_prefix("r#").unwrap_or(raw);
                    if let Some(base) = text.strip_suffix("_mut") {
                        if !base.is_empty() {
                            self.out.mut_method_bases.push((e, Name::of(base)));
                        }
                    }
                }
                tc::Expr::MethodCall {
                    receiver: m.receiver,
                    name: self.name(m.name)?,
                    generic_args,
                    args: self.exprs(m.args)?,
                    scope,
                }
            }
            Expr::Field { base, name } => tc::Expr::Field { base, name: self.name(name)? },
            Expr::TupleField { base, index } => tc::Expr::TupleField { base, index },
            Expr::Unary { op, operand } => tc::Expr::Unary { op, operand },
            Expr::Binary { op, lhs, rhs } => tc::Expr::Binary { op, lhs, rhs },
            Expr::Assign { lhs, rhs } => tc::Expr::Assign { lhs, rhs },
            Expr::AssignOp { op, lhs, rhs } => tc::Expr::AssignOp { op, lhs, rhs },
            Expr::Ref { mutbl, operand, raw: true } => tc::Expr::RawRef { mutbl, operand },
            Expr::Ref { mutbl, operand, raw: false } => tc::Expr::Ref { mutbl, operand },
            Expr::OutRef { operand } => tc::Expr::OutRef { operand },
            Expr::Cast { operand, ty } => {
                self.record_expr_type_regions(e, ty)?;
                self.record_callable(operand, ty)?;
                tc::Expr::Cast { operand, ty: self.ty(ty)? }
            }
            Expr::Tuple { elems } => tc::Expr::Tuple { elems: self.exprs(elems)? },
            Expr::Array { elems } => tc::Expr::Array { elems: self.exprs(elems)? },
            Expr::Repeat { elem, len } => {
                // `[x; _]`: the length is an INFERRED CONST (the Reference, "Array expressions":
                // "the length operand must be either an inferred const or a constant expression
                // of type `usize`"), never an expression: a hole the checker makes a const
                // variable (blaze-typeck `lower_len`) and unification fixes, with no count to
                // check as `usize` (`_` checked as an expression is E0000) and no gap (it is
                // inferred, not unvalued). Decided here, before the caller is asked.
                if matches!(self.v.expr(len)?, Expr::Underscore) {
                    let hole = self.tys.intern(tc::PNode::Infer).map_err(Refused::Check)?;
                    tc::Expr::Repeat { elem, len: hole, count: None }
                } else {
                    let term = self.types.repeat_term(self.v, len, self.tys)?;
                    let lr = self.v.expr_range(len)?;
                    tc::Expr::Repeat { elem, len: self.term(term, ConstSite::RepeatLen, lr)?, count: Some(len) }
                }
            }
            Expr::Struct { path, fields, base } => {
                let base = match base {
                    StructBase::None => tc::StructBase::None,
                    StructBase::Expr(b) => tc::StructBase::Expr(b),
                    StructBase::Defaults => tc::StructBase::Defaults,
                    StructBase::Spreads(_) => {
                        return self.refuse("multiple spread bases are only supported on structural record literals", r);
                    }
                };
                let path = self.path(path, false, PathNs::Type)?;
                let list = list_span(self.out.field_inits.len(), fields.len)?;
                for &n in self.v.rows(fields)? {
                    let f = FieldInit::decode(n)?;
                    let name = self.name(f.name)?;
                    self.out.field_inits.push(tc::FieldInit { name, expr: f.expr });
                }
                tc::Expr::Struct { path, fields: list, base }
            }
            Expr::Record { fields, base } => {
                let mut is_multi_spread = false;
                let base = match base {
                    StructBase::None => tc::StructBase::None,
                    StructBase::Expr(b) => tc::StructBase::Expr(b),
                    StructBase::Defaults => tc::StructBase::Defaults,
                    StructBase::Spreads(spreads) => {
                        let spread_ids = self.v.ids(spreads)?;
                        if spread_ids.len() < 2 {
                            return self.refuse("a multi-spread record literal with fewer than two spreads", r);
                        }
                        let elems = list_span(self.out.expr_lists.len(), len(spread_ids.len())?)?;
                        for &id in spread_ids {
                            self.out.expr_lists.push(ExprId(id));
                        }
                        let synth_index = self.v.exprs.len().checked_add(self.synth_spread_tuples.len())
                            .ok_or(CheckError::Limit(tc::Limit::Table))?;
                        let synth_id = ExprId(len(synth_index)?);
                        let ed = self.v.mark_of_expr(e)?.map_or(self.out.edition, |m| edition(m.edition));
                        self.synth_spread_tuples.push((synth_id, elems, range(self.v.site(r)?), ed));
                        is_multi_spread = true;
                        tc::StructBase::Expr(synth_id)
                    }
                };
                let list = list_span(self.out.field_inits.len(), fields.len)?;
                let rows = self.v.rows(fields)?;
                let scratch = self.tys.alloc();
                let mut named = with alloc = scratch { scratch_vec::<(&str, usize, Name)>(rows.len()) };
                for (i, &n) in rows.iter().enumerate() {
                    let f = FieldInit::decode(n)?;
                    let text = self.v.name_text(f.name)?;
                    let name = self.name(f.name)?;
                    self.out.field_inits.push(tc::FieldInit { name, expr: f.expr });
                    named.push((text, i, name));
                }
                // The literal's own schema (blaze-typeck rules/adt.rs `expr_record`, state 4, is
                // its one reader) is knowable from its text only when it writes every field: no
                // base. `{ a: 9, ..base }` is the base's record type (state 1); `{ a: 1, .. }`
                // and `{ .. }` are the EXPECTED record type's, whose unwritten fields take its
                // defaults (state 3; docs/plan/design/records.md, "Values"). Multi-spread
                // `.{ ..a, ..b, c: 3 }` files `MULTI_SPREAD_RECORD_SCHEMA` so typeck, borrowck,
                // and AIR lowering distinguish it structurally from a user-written tuple base
                // `.{ ..(a, b) }`.
                if is_multi_spread {
                    self.out.record_expr_schemas.push((e, MULTI_SPREAD_RECORD_SCHEMA));
                } else if matches!(base, tc::StructBase::None) {
                    named.sort_unstable_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1)));
                    let mut sorted_names = with alloc = scratch { scratch_vec::<Name>(named.len()) };
                    for &(_, _, nm) in named.iter() {
                        sorted_names.push(nm);
                    }
                    let schema = tc::RecordSchema::of_sorted_names(&sorted_names);
                    self.tys
                        .register_record_schema(schema, &sorted_names)
                        .map_err(Refused::Check)?;
                    self.out.record_expr_schemas.push((e, schema));
                }
                tc::Expr::Record { fields: list, base }
            }
            Expr::Index { base, index } => tc::Expr::Index { base, index },
            Expr::ReflectedField { base, field } => {
                self.has_reflected_field = true;
                tc::Expr::Index { base, index: field }
            }
            Expr::Closure { row } => {
                let c = Closure::decode(self.v.row(row)?)?;
                let is_async = match (c.kind, c.source) {
                    (CoroutineKind::None, _) => false,
                    (CoroutineKind::Async, CoroutineSource::Block) => {
                        let capture = if c.capture_by_value { tc::Capture::Move } else { tc::Capture::Ref };
                        return Ok(tc::Expr::AsyncBlock { body: c.body, capture });
                    }
                    (CoroutineKind::Async, CoroutineSource::Closure) => true,
                    (CoroutineKind::Gen | CoroutineKind::AsyncGen, _) => {
                        return self.refuse("a `gen` coroutine", r);
                    }
                };
                let params = list_span(self.out.pat_lists.len(), c.params.len)?;
                let param_tys = list_span(self.out.opt_types.len(), c.params.len)?;
                for (pi, &n) in self.v.rows(c.params)?.iter().enumerate() {
                    let p = Param::decode(n)?;
                    let Some(pat) = p.pat else { return self.refuse("a closure parameter with no pattern", r) };
                    let ty = self.opt_ty(p.ty)?;
                    if let Some(tid) = p.ty {
                        let p_idx = len(pi)?;
                        let before = self.out.closure_param_regions.len();
                        let handled = self.types.closure_param_regions(self.v, tid, self.tys, e, p_idx, &mut |r| {
                            self.out.closure_param_regions.push(r);
                        });
                        if !handled {
                            self.out.closure_param_regions.truncate(before);
                            self.record_closure_param_regions(e, p_idx, tid)?;
                        }
                    }
                    self.out.pat_lists.push(pat);
                    self.out.opt_types.push(ty);
                }
                let ret = self.opt_ty(c.ret)?;
                tc::Expr::Closure {
                    params,
                    param_tys,
                    ret,
                    body: c.body,
                    is_async,
                    is_move: c.capture_by_value,
                }
            }
            Expr::FormatArgs { row } => self.format_args(row, r)?,
            Expr::MacroCall { .. } => return self.refuse("a macro call", r),
            Expr::Asm { row } => self.asm(row, r)?,
            Expr::OffsetOf { ty, fields } => {
                let ty = self.ty(ty)?;
                let list = list_span(self.out.segments.len(), fields.len)?;
                for &n in self.v.ids(fields)? {
                    // A tuple's field is named by its digits (`Name::of_index`).
                    let name = self.name(NameIdx(n))?;
                    self.out.segments.push(tc::Segment { name, generic_args: List::EMPTY, has_args: false });
                }
                tc::Expr::OffsetOf { ty, fields: list }
            }
            Expr::Underscore => tc::Expr::Underscore,
            Expr::Await(e) => tc::Expr::Await(e),
            Expr::Do(e) => tc::Expr::Do(e),
            Expr::Defer(e) => tc::Expr::Defer(e),
            Expr::InlineFor { pat, iter, body } => {
                let kind = if let Some((lhs, rhs)) = zip_fields_call(self.v, iter)? {
                    InlineForKind::Zip { lhs, rhs }
                } else if let Some(ty_arg) = variants_call(self.v, iter)? {
                    let ty = self.ty(ty_arg)?;
                    InlineForKind::Variants { ty, ty_arg }
                } else if let Some(ty_arg) = fields_call(self.v, iter)? {
                    let ty = self.ty(ty_arg)?;
                    InlineForKind::Fields { ty, ty_arg }
                } else {
                    InlineForKind::Single { iter }
                };
                self.out.inline_fors.push(InlineForSite { expr: e, pat, iter, body, kind });
                tc::Expr::Missing
            }
            Expr::InferredVariant { name, fields: None, .. } => {
                tc::Expr::Path(self.inferred_variant_path(name, PathNs::Value)?)
            }
            Expr::InferredVariant { name, fields: Some(fields), base } => {
                let base = match base {
                    StructBase::None => tc::StructBase::None,
                    StructBase::Expr(b) => tc::StructBase::Expr(b),
                    StructBase::Defaults => tc::StructBase::Defaults,
                    StructBase::Spreads(_) => {
                        return self.refuse("multiple spread bases are only supported on structural record literals", r);
                    }
                };
                let path = self.inferred_variant_path(name, PathNs::Type)?;
                let list = list_span(self.out.field_inits.len(), fields.len)?;
                for &n in self.v.rows(fields)? {
                    let f = FieldInit::decode(n)?;
                    let field_name = self.name(f.name)?;
                    self.out.field_inits.push(tc::FieldInit { name: field_name, expr: f.expr });
                }
                tc::Expr::Struct { path, fields: list, base }
            }
        })
    }

    /// `format_args!`: its arguments in order, and per placeholder what it asks of its
    /// argument (the spec's trait) and of the arguments its width and precision name (`usize`).
    fn format_args(&mut self, row: RowIdx, r: BodyRange) -> Result<tc::Expr, Refused> using alloc: Alloc<'_> {
        let f = self.v.format_args(self.v.row(row)?)?;
        let arg_rows = self.v.rows(f.args)?;
        let args = list_span(self.out.expr_lists.len(), f.args.len)?;
        for &n in arg_rows {
            self.out.expr_lists.push(FmtArg::decode(n)?.expr);
        }
        let uses_start = self.out.fmt_uses.len();
        for &n in self.v.rows(f.pieces)? {
            let FmtPiece::Arg { arg, spec: spec_r } = self.v.fmt_piece(n)? else { continue };
            let spec = self.v.text_at(spec_r)?;
            let Some(parsed) = fmt_spec(spec) else { return self.refuse("this format spec", r) };
            if arg >= f.args.len {
                return self.refuse("a format placeholder past its arguments", r);
            }
            for count in [parsed.width, parsed.precision].into_iter().flatten() {
                let index = match count {
                    Count::Index(i) => Some(i),
                    Count::Name(name) => self.fmt_arg_named(arg_rows, name)?,
                    // `{:.*}`: the implicit positional before the value's. After a named or
                    // numbered value (`{x:.*}`) it is the next implicit one, which the record
                    // does not keep: refused by name, never guessed.
                    Count::Star => {
                        let template = self.v.text_at(f.template)?;
                        let colon = idx(spec_r.raw().start.saturating_sub(f.template.raw().start).saturating_sub(1));
                        let open = template.get(..colon).and_then(|t| t.rfind('{'));
                        let implicit = open.and_then(|o| template.get(o + 1..colon)).is_some_and(|a| a.trim().is_empty());
                        if !implicit {
                            return self.refuse("`.*` after a named or numbered argument", r);
                        }
                        arg.checked_sub(1)
                    }
                };
                let Some(index) = index else { return self.refuse("a format count naming no argument", r) };
                if index >= f.args.len {
                    return self.refuse("a format count past its arguments", r);
                }
                self.out.fmt_uses.push(tc::FmtUse { arg: index, trait_: tc::FmtTrait::Count });
            }
            self.out.fmt_uses.push(tc::FmtUse { arg, trait_: fmt_trait(parsed.presentation) });
        }
        let uses = list_span(uses_start, len(self.out.fmt_uses.len() - uses_start)?)?;
        Ok(tc::Expr::FormatArgs { args, uses })
    }

    /// The position of the argument named `name` among `rows`.
    fn fmt_arg_named(&self, rows: &[Node], name: &str) -> Result<Option<u32>, Refused> {
        for (i, &n) in rows.iter().enumerate() {
            if let Some(nm) = FmtArg::decode(n)?.name {
                if self.v.name_text(nm)? == name {
                    return Ok(Some(len(i)?));
                }
            }
        }
        Ok(None)
    }

    fn pat(&mut self, p: PatId) -> Result<tc::Pat, Refused> using alloc: Alloc<'_> {
        let r = self.v.pat_range(p)?;
        let pat = self.v.pat(p)?;
        if matches!(pat, Pat::Lit(Lit::Int(_) | Lit::Byte | Lit::Char) | Pat::NegLit(Lit::Int(_))) {
            let value = match pat_end(self.v.text_at(r)?) {
                Some(PatEnd::Int { magnitude, .. }) => Some(magnitude),
                Some(PatEnd::Char(code)) => Some(u128::from(code)),
                Some(PatEnd::Path(_)) | None => None,
            };
            if let Some(value) = value {
                let key = crate::body::pat_int_key(p)?;
                self.out.call_arg_ints.try_push((key, value)).map_err(|r| crate::error::table_alloc(r.why))?;
            }
        }
        Ok(match pat {
            Pat::Missing => tc::Pat::Missing,
            Pat::Wild => tc::Pat::Wild,
            Pat::Bind { ann, name, sub, ty, .. } => tc::Pat::Bind { ann, name: self.name(name)?, sub, ty: self.opt_ty(ty)? },
            Pat::Tuple { elems, rest } => tc::Pat::Tuple { elems: self.pats(elems)?, rest },
            Pat::Ref { mutbl, inner } => tc::Pat::Ref { mutbl, inner },
            Pat::Lit(l) => tc::Pat::Lit(self.lit(l, r)?),
            Pat::NegLit(l) => tc::Pat::NegLit(self.lit(l, r)?),
            Pat::Path(x) => tc::Pat::Path(self.path(x, true, PathNs::Value)?),
            Pat::TupleStruct { path, elems, rest } => {
                tc::Pat::TupleStruct { path: self.path(path, true, PathNs::Value)?, elems: self.pats(elems)?, rest }
            }
            Pat::Struct { path, fields, rest } => {
                let path = self.path(path, true, PathNs::Type)?;
                let list = list_span(self.out.field_pats.len(), fields.len)?;
                for &n in self.v.rows(fields)? {
                    let f = FieldPat::decode(n)?;
                    let name = self.name(f.name)?;
                    self.out.field_pats.push(tc::FieldPat { name, pat: f.pat });
                }
                tc::Pat::Struct { path, fields: list, rest }
            }
            Pat::Record { fields, rest } => {
                let list = list_span(self.out.field_pats.len(), fields.len)?;
                for &n in self.v.rows(fields)? {
                    let f = FieldPat::decode(n)?;
                    let name = self.name(f.name)?;
                    self.out.field_pats.push(tc::FieldPat { name, pat: f.pat });
                }
                tc::Pat::Record { fields: list, rest }
            }
            Pat::Or { alts } => tc::Pat::Or { alts: self.pats(alts)? },
            Pat::Slice { elems, rest } => tc::Pat::Slice { elems: self.pats(elems)?, rest },
            Pat::Box(_) => return self.refuse("a box pattern", r),
            Pat::Range { lo, hi, inclusive } => tc::Pat::Range { lo, hi, inclusive },
            // A slice's `..` is in its list at the slice's `rest`, where the checker types it as
            // the subslice. Any other `..` (a tuple's, tuple struct's or struct's) is its list's
            // `rest` (an index or a flag) and its node is in no list: no value, a hole the
            // checker never reaches ("Rest patterns": it matches elements, it is no place).
            Pat::Rest if self.slice_rest.get(p.ix()).copied().unwrap_or(false) => tc::Pat::Wild,
            Pat::Rest => tc::Pat::Missing,
            Pat::MacroCall { .. } => return self.refuse("a macro call", r),
            Pat::InferredVariant { name, kind: InferredVariantPat::Unit } => {
                tc::Pat::Path(self.inferred_variant_path(name, PathNs::Value)?)
            }
            Pat::InferredVariant { name, kind: InferredVariantPat::Tuple { elems, rest } } => {
                tc::Pat::TupleStruct {
                    path: self.inferred_variant_path(name, PathNs::Value)?,
                    elems: self.pats(elems)?,
                    rest,
                }
            }
            Pat::InferredVariant { name, kind: InferredVariantPat::Struct { fields, rest } } => {
                let path = self.inferred_variant_path(name, PathNs::Type)?;
                let list = list_span(self.out.field_pats.len(), fields.len)?;
                for &n in self.v.rows(fields)? {
                    let f = FieldPat::decode(n)?;
                    let field_name = self.name(f.name)?;
                    self.out.field_pats.push(tc::FieldPat { name: field_name, pat: f.pat });
                }
                tc::Pat::Struct { path, fields: list, rest }
            }
            Pat::Regex { pattern, .. } => {
                let raw = self.v.name_text(pattern)?;
                let (first, len) = self.asm_text_push(raw)?;
                tc::Pat::Regex { first, len }
            }
        })
    }

    /// Walks a `let` statement's written type annotation `root_ty` alongside its initializer
    /// expression `root_expr` through transparent containers (`Ref`, `Box::new`, `Array`/`Slice`,
    /// `Tuple`, `Match`, `If`, `Paren`), recording the expected fn pointer's or `dyn Fn*`
    /// object's regions under `(closure_expr, u32::MAX)` for every closure leaf
    /// ([`Types::let_closure_regions`]).
    ///
    /// A `&` whose written type is a `&` is matched syntactically; one whose written type is no
    /// `&` (a type alias: `let f: Named<'_, 'a> = &mut |t| ..` with `type Named<'m, 'a> = &'m
    /// mut dyn FnMut(&T<'a>)`) and a `Box::new(..)` (whose written type is the path `Box<..>`)
    /// are layers the made type is peeled of ([`LetPeel`]); past the first such layer only
    /// layers, `match` and `if` are followed (an array's or tuple's written elements are not
    /// spelled there), and a closure under anything else records nothing, so its signature is
    /// laid by the stricter reading.
    fn record_let_fn_ptr_regions(&mut self, root_ty: TypeId, root_expr: ExprId) -> Result<(), Refused> using alloc: Alloc<'_> {
        type Pending = (TypeId, ExprId, LetPeel);
        let mut stack = scratch_vec::<Pending>(0);
        // A well-formed initializer is a tree. Charge on enqueue so a malformed
        // cycle cannot grow the stack faster than the traversal spends fuel.
        let mut remaining = self.v.exprs.len();
        let mut push = |stack: &mut GuardedVec<'_, Pending>, next: Pending| -> Result<(), CheckError> {
            remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(tc::Limit::Steps))?;
            stack.push(next);
            Ok(())
        };
        push(&mut stack, (root_ty, root_expr, LetPeel::NONE))?;
        while let Some((tid, eid, peel)) = stack.pop() {
            match self.v.expr(eid)? {
                Expr::Paren(inner) | Expr::Block { tail: Some(inner), kind: BlockKind::Plain | BlockKind::Unsafe, .. } => {
                    push(&mut stack, (tid, inner, peel))?;
                }
                Expr::Closure { .. } => {
                    let before = self.out.closure_param_regions.len();
                    let handled = self.types.let_closure_regions(self.v, tid, peel, self.tys, eid, &mut |r| {
                        self.out.closure_param_regions.push(r);
                    });
                    if !handled {
                        self.out.closure_param_regions.truncate(before);
                    }
                }
                Expr::Ref { operand, raw: false, .. } | Expr::OutRef { operand } => {
                    let next = if let (TypeRef::Ref { inner, .. } | TypeRef::OutRef { inner, .. }, true) = (self.v.ty(tid)?, peel.is_empty()) {
                        Some((inner, LetPeel::NONE))
                    } else {
                        peel.then(LetLayer::Ref).map(|p| (tid, p))
                    };
                    if let Some((t, p)) = next {
                        push(&mut stack, (t, operand, p))?;
                    }
                }
                Expr::Call { callee, args } if self.is_box_new(callee)? => {
                    if let &[arg] = self.v.ids(args)? {
                        if let Some(p) = peel.then(LetLayer::Box) {
                            push(&mut stack, (tid, ExprId(arg), p))?;
                        }
                    }
                }
                Expr::Array { .. } | Expr::Tuple { .. } if !peel.is_empty() => {}
                Expr::Array { elems } => {
                    if let TypeRef::Array { elem: et, .. } | TypeRef::Slice(et) = self.v.ty(tid)? {
                        for &id in self.v.ids(elems)? {
                            push(&mut stack, (et, ExprId(id), LetPeel::NONE))?;
                        }
                    }
                }
                Expr::Tuple { elems } => {
                    if let TypeRef::Tuple(t_elems) = self.v.ty(tid)? {
                        let ts = self.v.ids(t_elems)?;
                        let es = self.v.ids(elems)?;
                        if ts.len() == es.len() {
                            for (&tid_i, &eid_i) in ts.iter().zip(es.iter()) {
                                push(&mut stack, (TypeId(tid_i), ExprId(eid_i), LetPeel::NONE))?;
                            }
                        }
                    }
                }
                Expr::Match { arms, .. } => {
                    for &n in self.v.rows(arms)? {
                        let a = Arm::decode(n)?;
                        push(&mut stack, (tid, a.body, peel))?;
                    }
                }
                Expr::If { then, else_, .. } => {
                    push(&mut stack, (tid, then, peel))?;
                    if let Some(el) = else_ {
                        push(&mut stack, (tid, el, peel))?;
                    }
                }
                Expr::Missing | Expr::Lit(..) | Expr::Local { .. } | Expr::Path(..) | Expr::Block { .. }
                | Expr::Let { .. } | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. }
                | Expr::Become { .. } | Expr::Yield { .. } | Expr::Call { .. } | Expr::MethodCall { .. }
                | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. } | Expr::Binary { .. }
                | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. } | Expr::Cast { .. } | Expr::Repeat { .. }
                | Expr::Struct { .. } | Expr::Index { .. } | Expr::ReflectedField { .. } | Expr::FormatArgs { .. }
                | Expr::MacroCall { .. } | Expr::Asm { .. } | Expr::OffsetOf { .. } | Expr::Underscore | Expr::Await(..)
                | Expr::Do(..) | Expr::Defer(..) | Expr::Record { .. } | Expr::InlineFor { .. }
                | Expr::InferredVariant { .. } => {}
            }
        }
        Ok(())
    }

    /// Whether `callee` is written as the path `Box::new`, `std::boxed::Box::new` or
    /// `alloc::boxed::Box::new` (generic arguments on `Box` allowed, none on `new`): a
    /// [`LetLayer::Box`]. The spelling only; what `Box` names is checked where types are known
    /// (borrow lowering closure.rs `let_layers_typed`), so a shadowing `Box` records a layer
    /// that is then not read.
    fn is_box_new(&self, callee: ExprId) -> Result<bool, Refused> {
        let mut callee = callee;
        for _ in 0..16 {
            let Expr::Paren(inner) = self.v.expr(callee)? else { break };
            callee = inner;
        }
        let Expr::Path(path_idx) = self.v.expr(callee)? else { return Ok(false) };
        let p = self.v.path(path_idx)?;
        let segs = self.v.segments(p)?;
        let mut texts: [&str; 4] = [""; 4];
        if segs.len() != 2 && segs.len() != 4 {
            return Ok(false);
        }
        for (i, &row) in segs.iter().enumerate() {
            let s = Segment::decode(row)?;
            let the_box = i + 2 == segs.len();
            if s.kind != SegKind::Ident || s.parenthesized || s.return_notation || (s.has_args && !the_box) {
                return Ok(false);
            }
            let Some(nm) = s.name else { return Ok(false) };
            if let Some(slot) = texts.get_mut(i) {
                *slot = self.v.name_text(nm)?;
            }
        }
        Ok(matches!((segs.len(), texts),
            (2, ["Box", "new", ..]) | (4, ["std" | "alloc", "boxed", "Box", "new"])))
    }

    fn stmt(&mut self, s: StmtId) -> Result<tc::Stmt, Refused> using alloc: Alloc<'_> {
        Ok(match self.v.stmt(s)? {
            Stmt::Let { pat, ty, init, else_ } => {
                let lowered_ty = self.opt_ty(ty)?;
                if let Some(tid) = ty {
                    self.record_pat_type_regions(pat, tid)?;
                }
                if let (Some(tid), Some(init_e)) = (ty, init) {
                    self.record_callable(init_e, tid)?;
                    self.record_let_fn_ptr_regions(tid, init_e)?;
                    self.record_callable_type_regions(init_e, tid)?;
                }
                tc::Stmt::Let { pat, ty: lowered_ty, init, else_ }
            }
            Stmt::Expr { expr, semi } => tc::Stmt::Expr { expr, semi },
            Stmt::Item { .. } => tc::Stmt::Item,
        })
    }

    fn record_callable(&mut self, expr: ExprId, ty: TypeId) -> Result<(), Refused> {
        if let Some(contract) = callable_annotation(self.v, ty)? {
            self.tys.body.callables.try_push((expr, contract)).map_err(|r| tc::error::table_alloc(r.why))?;
        }
        Ok(())
    }

    /// Records the whole region signature of a written callable type annotation (`Box<dyn Fn(..)>`,
    /// `&mut dyn FnMut(..)`, `fn(..)`, or alias thereof) under `(expr, WRITTEN_CALLABLE)`.
    fn record_callable_type_regions(&mut self, expr: tc::ExprId, tid: TypeId) -> Result<(), Refused> using alloc: Alloc<'_> {
        if !matches!(
            self.v.ty(tid)?,
            TypeRef::FnPtr { .. }
                | TypeRef::Dyn(_)
                | TypeRef::For { .. }
                | TypeRef::Ref { .. }
                | TypeRef::OutRef { .. }
                | TypeRef::Path(_)
        ) {
            return Ok(());
        }
        let before = self.out.closure_param_regions.len();
        let handled = self.types.callable_type_regions(
            self.v,
            tid,
            self.tys,
            expr,
            tc::ClosureParamRegion::WRITTEN_CALLABLE,
            &mut |r| self.out.closure_param_regions.push(r),
        );
        if !handled {
            self.out.closure_param_regions.truncate(before);
        }
        Ok(())
    }

    /// Collects all `region` names from any `TypeRef::InRegion { ty, region }` inside `root`,
    /// recording them for every binding pattern inside `pat` (or `pat` itself).
    fn record_pat_type_regions(&mut self, pat: PatId, root: TypeId) -> Result<(), Refused> using alloc: Alloc<'_> {
        let mut names = [Name(0); 16];
        let count = collect_type_regions(self.v, root, &mut names)?;
        if count == 0 {
            return Ok(());
        }
        let mut walk = RegionWalk::<PatId, 32>::new(pat, 128, "pattern regions");
        while let Some(p) = walk.pop()? {
            for &nm in names.iter().take(count) {
                self.out.pat_regions.push((p, nm));
            }
            match self.v.pat(p)? {
                Pat::Bind { sub: Some(s), .. } | Pat::Ref { inner: s, .. } | Pat::Box(s) => {
                    walk.push(s)?;
                }
                Pat::Tuple { elems, .. }
                | Pat::TupleStruct { elems, .. }
                | Pat::Slice { elems, .. }
                | Pat::Or { alts: elems }
                | Pat::InferredVariant { kind: InferredVariantPat::Tuple { elems, .. }, .. } => {
                    for &id in self.v.ids(elems)? {
                        walk.push(PatId(id))?;
                    }
                }
                Pat::Struct { fields, .. }
                | Pat::Record { fields, .. }
                | Pat::InferredVariant { kind: InferredVariantPat::Struct { fields, .. }, .. } => {
                    for &row in self.v.rows(fields)? {
                        walk.push(FieldPat::decode(row)?.pat)?;
                    }
                }
                Pat::Missing | Pat::Wild | Pat::Bind { sub: None, .. } | Pat::Lit(_)
                | Pat::NegLit(_) | Pat::Path(_) | Pat::Range { .. } | Pat::Rest
                | Pat::MacroCall { .. } | Pat::Regex { .. }
                | Pat::InferredVariant { kind: InferredVariantPat::Unit, .. } => {}
            }
        }
        Ok(())
    }

    fn record_expr_type_regions(&mut self, expr: ExprId, root: TypeId) -> Result<(), Refused> using alloc: Alloc<'_> {
        let mut names = [Name(0); 16];
        let count = collect_type_regions(self.v, root, &mut names)?;
        for &nm in names.iter().take(count) {
            self.out.expr_regions.push((expr, nm));
        }
        Ok(())
    }
}

/// Only an empty stack completes a walk. Running out of space or fuel with work
/// pending must never publish a partial set of region constraints.
struct RegionWalk<T, const N: usize> {
    stack: [T; N],
    len: usize,
    remaining: usize,
    limit: BadRow,
}

impl<T: Copy, const N: usize> RegionWalk<T, N> {
    fn new(root: T, steps: usize, column: &'static str) -> Self {
        const { assert!(N > 0); }
        Self { stack: [root; N], len: 1, remaining: steps, limit: BadRow { column, tag: u16::MAX } }
    }

    fn push(&mut self, node: T) -> Result<(), BadRow> {
        *self.stack.get_mut(self.len).ok_or(self.limit)? = node;
        self.len += 1;
        Ok(())
    }

    fn pop(&mut self) -> Result<Option<T>, BadRow> {
        if self.len == 0 {
            return Ok(None);
        }
        self.remaining = self.remaining.checked_sub(1).ok_or(self.limit)?;
        self.len -= 1;
        Ok(Some(*self.stack.get(self.len).ok_or(self.limit)?))
    }
}

/// Bounded iterative walk over `TypeRef` extracting all `region` names from any
/// `TypeRef::InRegion { ty, region }` inside `root` (including generic arguments, tuples,
/// arrays, slices, references, and unions).
pub fn collect_type_regions<const N: usize>(v: &ZirBodyView<'_>, root: TypeId, out: &mut [Name; N]) -> Result<usize, BadRow> {
    const { assert!(N <= 64); }
    #[derive(Clone, Copy)]
    enum Work {
        Ty(TypeId),
        Args(List),
        Bounds(List),
    }
    let mut walk = RegionWalk::<Work, 64>::new(Work::Ty(root), 512, "type regions");
    let mut count = 0usize;
    while let Some(work) = walk.pop()? {
        let ty = match work {
            Work::Ty(tid) => v.ty(tid)?,
            Work::Args(args) => {
                for &row in v.rows(args)?.iter().rev() {
                    match GenericArg::decode(row)? {
                        GenericArg::Type(t) => walk.push(Work::Ty(t))?,
                        GenericArg::AssocType { args, ty, .. } => {
                            walk.push(Work::Ty(ty))?;
                            if args.len != 0 {
                                walk.push(Work::Args(args))?;
                            }
                        }
                        GenericArg::AssocBound { args, bounds, .. } => {
                            walk.push(Work::Bounds(bounds))?;
                            if args.len != 0 {
                                walk.push(Work::Args(args))?;
                            }
                        }
                        GenericArg::AssocConst { args, .. } => {
                            if args.len != 0 {
                                walk.push(Work::Args(args))?;
                            }
                        }
                        GenericArg::Lifetime(_) | GenericArg::Const(_) => {}
                    }
                }
                continue;
            }
            Work::Bounds(bounds) => {
                for &row in v.rows(bounds)?.iter().rev() {
                    match Bound::decode(row)? {
                        Bound::Trait { ty, .. } => walk.push(Work::Ty(ty))?,
                        Bound::Lifetime(_) | Bound::Use(_) => {}
                    }
                }
                continue;
            }
        };
        match ty {
            TypeRef::InRegion { ty, region } => {
                let nm = Name(v.name(region)?);
                if !out.iter().take(count).any(|&name| name == nm) {
                    *out.get_mut(count).ok_or(BadRow { column: "type region names", tag: u16::MAX })? = nm;
                    count += 1;
                }
                walk.push(Work::Ty(ty))?;
            }
            TypeRef::Ref { inner, .. }
            | TypeRef::OutRef { inner, .. }
            | TypeRef::Ptr { inner, .. }
            | TypeRef::Slice(inner)
            | TypeRef::Array { elem: inner, .. }
            | TypeRef::For { inner, .. }
            | TypeRef::Pat { base: inner, .. }
            | TypeRef::Refined { base: inner, .. } => walk.push(Work::Ty(inner))?,
            TypeRef::Tuple(l) | TypeRef::Union(l) => {
                for &id in v.ids(l)?.iter().rev() {
                    walk.push(Work::Ty(TypeId(id)))?;
                }
            }
            TypeRef::Record(l) => {
                for &row in v.rows(l)?.iter().rev() {
                    let field = Field::decode(row)?;
                    if !field.omitted {
                        walk.push(Work::Ty(field.ty))?;
                    }
                }
            }
            TypeRef::FnPtr { params, ret, .. } => {
                if let Some(t) = ret {
                    walk.push(Work::Ty(t))?;
                }
                for &row in v.rows(params)?.iter().rev() {
                    if let Some(t) = Param::decode(row)?.ty {
                        walk.push(Work::Ty(t))?;
                    }
                }
            }
            TypeRef::Dyn(l) | TypeRef::Impl(l) => walk.push(Work::Bounds(l))?,
            TypeRef::Path(p) => {
                let path = v.path(p)?;
                for &row in v.rows(path.segments)?.iter().rev() {
                    let seg = Segment::decode(row)?;
                    if seg.parenthesized {
                        if let Some(ret) = seg.ty {
                            walk.push(Work::Ty(ret))?;
                        }
                    }
                    if seg.args.len != 0 {
                        walk.push(Work::Args(seg.args))?;
                    }
                    if let Some(trait_) = seg.trait_ {
                        walk.push(Work::Ty(trait_))?;
                    }
                    if !seg.parenthesized {
                        if let Some(anchor) = seg.ty {
                            walk.push(Work::Ty(anchor))?;
                        }
                    }
                }
            }
            TypeRef::Never | TypeRef::Infer | TypeRef::Macro(_) | TypeRef::Error => {}
        }
    }
    Ok(count)
}

/// Converts the body record `view` (filed as `owner`) to blaze-typeck's form, its written
/// types interned into `tys` by `types`; every column in `alloc`.
///
/// Each expression's and pattern's range is item-relative (rule 71): a node an expansion made
/// is at the macro call it came from ([`ZirBodyView::site`]). Callers read the spelling of an
/// expanded literal through the original ZIR body view.
pub fn to_typeck<'a>(
    view: &ZirBodyView<'_>,
    owner: ItemKey,
    tys: &mut PortableTys<'_>,
    types: &mut dyn Types,
) -> Result<Guarded<'a, TypeckBody>, Refused> using alloc: Alloc<'a> {
    let header = |word: usize| view.head.get(word).copied().ok_or(BadRow { column: "body header", tag: u16::MAX });
    if header(head::MODE)? == 0 {
        return Err(Refused::NoBody);
    }
    let Some((root, params)) = view.body() else { return Err(Refused::NoBody) };
    let ed = match header(head::EDITION)? {
        0 => blaze_surface::Edition::E2015,
        1 => blaze_surface::Edition::E2018,
        2 => blaze_surface::Edition::E2021,
        3 => blaze_surface::Edition::E2024,
        tag => return Err(BadRow { column: "body edition", tag: u16::try_from(tag).unwrap_or(u16::MAX) }.into()),
    };
    tys.body.clear();
    tys.body.fn_hazards = view.fn_hazards().or_else(|| {
        use blaze_zir::body::machine::sig;
        (view.head_opt(head::SYNTAX) == Some(u32::from(u16::from(blaze_zir::SyntaxKind::FN)))
            && view.head_opt(head::FLAGS).is_some_and(|flags| flags & sig::UNSAFE != 0))
            .then_some(blaze_zir::UnsafeHazards::Invalid)
    });
    let mut out = Guarded::new(TypeckBody {
        fn_mode: view.fn_mode(),
        exprs: Vec::with_capacity(view.exprs.len().min(INITIAL_ROWS)),
        expr_ranges: Vec::with_capacity(view.exprs.len().min(INITIAL_ROWS)),
        pats: Vec::with_capacity(view.pats.len().min(INITIAL_ROWS)),
        pat_ranges: Vec::with_capacity(view.pats.len().min(INITIAL_ROWS)),
        stmts: Vec::with_capacity(view.stmts.len().min(INITIAL_ROWS)),
        super_lets: blaze_zir::body::super_let::super_lets(view),
        ghost_lets: blaze_zir::body::super_let::ghost_lets(view),
        region_stmts: blaze_zir::body::super_let::region_stmts(view),
        with_stmts: blaze_zir::body::super_let::with_stmts(view),
        with_blocks: blaze_zir::body::super_let::with_blocks(view),
        ensures_ret: view.ensures_ret(),
        ..TypeckBody::empty(owner, edition(ed), root)
    }, alloc);
    for i in 0..view.exprs.len() {
        out.value_mut().expr_ranges.push(range(view.site(view.expr_range(ExprId(len(i)?))?)?));
    }
    for i in 0..view.pats.len() {
        out.value_mut().pat_ranges.push(range(view.site(view.pat_range(PatId(len(i)?))?)?));
    }
    let mut slice_rest = scratch_vec::<bool>(view.pats.len());
    slice_rest.resize(view.pats.len(), false);
    for i in 0..view.pats.len() {
        let Pat::Slice { elems, rest: Some(at) } = view.pat(PatId(len(i)?))? else { continue };
        let Some(&id) = view.ids(elems)?.get(idx(at)) else {
            return Err(Refused::Form { what: "a slice pattern's `..` past its list", range: view.site(view.pat_range(PatId(len(i)?))?)? });
        };
        let under = if let Pat::Bind { sub: Some(s), .. } = view.pat(PatId(id))? {
            Some(s)
        } else {
            None
        };
        for k in [Some(PatId(id)), under].into_iter().flatten() {
            *slice_rest.get_mut(k.ix()).ok_or(CheckError::Malformed(tc::Malformed::Pat(k)))? = true;
        }
    }
    let mut c = Conv {
        v: view,
        tys,
        types,
        out: out.value_mut(),
        slice_rest: &slice_rest,
        has_reflected_field: false,
        synth_spread_tuples: GuardedVec::with_capacity_in(0, alloc),
    };
    // An async fn's body: checked against its written return type, `()` when none is written.
    if header(head::FLAGS)? & blaze_zir::body::machine::sig::ASYNC != 0 {
        let output = match view.head_opt(head::TY) {
            Some(t) => c.ty(TypeId(t))?,
            None => {
                let none = c.tys.intern_list(&[]).map_err(Refused::Check)?;
                c.tys.intern(tc::PNode::Tuple(none)).map_err(Refused::Check)?
            }
        };
        c.out.coroutine = Some(tc::CoroutineKind::Async { output });
    }
    for &p in params {
        match (p != NONE).then_some(p) {
            Some(p) => c.out.params.push(PatId(p)),
            None => return Err(Refused::Form { what: "a parameter with no pattern", range: Default::default() }),
        }
    }
    for &id in view.requires()? {
        c.out.requires.push(ExprId(id));
    }
    for &id in view.ensures()? {
        c.out.ensures.push(ExprId(id));
    }
    for &id in view.decreases()? {
        c.out.decreases.push(ExprId(id));
    }
    for &id in view.recommends()? {
        c.out.recommends.push(ExprId(id));
    }
    // Each expression's edition is its first word's (rustc's `expr.span.edition()`): a word a
    // macro wrote is in its defining crate's edition (the mark's), any other the body's;
    // tracing's `valueset!` (2018) in a 2024 body. Ids ascend here, so the runs do.
    let body_edition = c.out.edition;
    for i in 0..view.exprs.len() {
        let id = ExprId(len(i)?);
        let mark = view.mark_of_expr(id)?;
        let ed = mark.map_or(body_edition, |m| edition(m.edition));
        push_run(&mut c.out.expr_editions, id, ed, body_edition);
        if let Some(origin) = view.is_pattern_expr(id) {
            c.tys.body.is_patterns.try_push((id, origin)).map_err(|r| tc::error::table_alloc(r.why))?;
        }
        let e = c.expr(id, mark.is_some())?;
        c.out.exprs.push(e);
    }
    for &(synth_id, elems, synth_range, synth_ed) in c.synth_spread_tuples.iter() {
        if synth_id.ix() != c.out.exprs.len() {
            return Err(CheckError::Malformed(tc::Malformed::Expr(synth_id)).into());
        }
        push_run(&mut c.out.expr_editions, synth_id, synth_ed, body_edition);
        c.out.exprs.push(tc::Expr::Tuple { elems });
        c.out.expr_ranges.push(synth_range);
    }
    // `[x; _]`'s `_` is no expression of the checker's body: its repeat has no count
    // (`Conv::expr`, `Expr::Repeat`), so the walk never reaches the node, and a node never
    // reached that is not a hole is the lowering's fault to the writeback
    // (`Malformed::Unreached`). It is a hole that carries no value, as a node a desugaring
    // orphans is (blaze-typeck writeback.rs, `Recs::holes`).
    for i in 0..view.exprs.len() {
        if let Some(tc::Expr::Repeat { count: None, .. }) = c.out.exprs.get(i) {
            if let Expr::Repeat { len: at, .. } = view.expr(ExprId(len(i)?))? {
                *c.out.exprs.get_mut(at.ix()).ok_or(CheckError::Malformed(tc::Malformed::Expr(at)))? = tc::Expr::Missing;
            }
        }
    }
    // Sort legacy arguments' terms for binary search (`BodyView::legacy_arg`). One argument is
    // one call's, so no id repeats.
    c.out.legacy_args.sort_unstable_by_key(|&(x, _)| x);
    for i in 0..view.pats.len() {
        let id = PatId(len(i)?);
        let ed = view.mark_of_pat(id)?.map_or(body_edition, |m| edition(m.edition));
        push_run(&mut c.out.pat_editions, id, ed, body_edition);
        let p = c.pat(id)?;
        c.out.pats.push(p);
    }
    for i in 0..view.stmts.len() {
        let s = c.stmt(StmtId(len(i)?))?;
        c.out.stmts.push(s);
    }
    c.tys.body.callables.sort_unstable_by_key(|row| row.0);
    c.out.closure_param_regions.sort_unstable();
    sort_regions(&mut c.out.pat_regions);
    sort_regions(&mut c.out.expr_regions);
    if !c.out.inline_fors.is_empty() {
        wire_inline_fors(c.out)?;
    }
    if c.out.exprs.len() > idx(crate::body::PAT_INT_BASE) {
        return Err(CheckError::Limit(crate::Limit::Table).into());
    }
    if c.has_reflected_field {
        for i in 0..view.exprs.len() {
            if matches!(view.expr(ExprId(len(i)?))?, Expr::ReflectedField { .. })
                && !matches!(c.out.exprs.get(i), Some(tc::Expr::Missing))
            {
                let r = view.expr_range(ExprId(len(i)?))?;
                return c.refuse("a reflected field access `x.[f]` outside a `for const` / `inline for` loop", r);
            }
        }
    }
    out.retain_occurrences(&tys.body)?;
    Ok(out)
}

fn sort_regions<I: Copy + Ord>(rows: &mut Vec<(I, Name)>) {
    rows.sort_unstable();
    rows.dedup();
}

/// Recognizes `zip_fields(lhs, rhs)` as an `inline for` iterable, returning `(lhs, rhs)`.
fn zip_fields_call(v: &ZirBodyView<'_>, iter: ExprId) -> Result<Option<(ExprId, ExprId)>, Refused> {
    let Expr::Call { callee, args } = v.expr(iter)? else {
        return Ok(None);
    };
    let Expr::Path(p) = v.expr(callee)? else {
        return Ok(None);
    };
    let path = v.path(p)?;
    if path.absolute || path.lang.is_some() {
        return Ok(None);
    }
    let [seg] = v.segments(path)? else {
        return Ok(None);
    };
    let s = Segment::decode(*seg)?;
    if s.kind != SegKind::Ident || s.has_args || s.parenthesized {
        return Ok(None);
    }
    let Some(name) = s.name else {
        return Ok(None);
    };
    if v.name_text(name)? != "zip_fields" {
        return Ok(None);
    }
    let [lhs, rhs] = *v.ids(args)? else {
        return Ok(None);
    };
    Ok(Some((ExprId(lhs), ExprId(rhs))))
}

/// Recognizes `<expected_name>::<T>()` as an `inline for` iterable, returning `T`.
fn type_iter_call(v: &ZirBodyView<'_>, iter: ExprId, expected_name: &str) -> Result<Option<TypeId>, Refused> {
    let Expr::Call { callee, args } = v.expr(iter)? else {
        return Ok(None);
    };
    if args.len != 0 {
        return Ok(None);
    }
    let Expr::Path(p) = v.expr(callee)? else {
        return Ok(None);
    };
    let path = v.path(p)?;
    if path.absolute || path.lang.is_some() {
        return Ok(None);
    }
    let [seg] = v.segments(path)? else {
        return Ok(None);
    };
    let s = Segment::decode(*seg)?;
    if s.kind != SegKind::Ident || !s.has_args || s.parenthesized {
        return Ok(None);
    }
    let Some(name) = s.name else {
        return Ok(None);
    };
    if v.name_text(name)? != expected_name {
        return Ok(None);
    }
    let [arg_row] = *v.rows(s.args)? else {
        return Ok(None);
    };
    let GenericArg::Type(ty_arg) = GenericArg::decode(arg_row)? else {
        return Ok(None);
    };
    Ok(Some(ty_arg))
}

/// Recognizes `variants::<T>()` as an `inline for` iterable, returning `T`.
fn variants_call(v: &ZirBodyView<'_>, iter: ExprId) -> Result<Option<TypeId>, Refused> {
    type_iter_call(v, iter, "variants")
}

/// Recognizes `fields::<T>()`, `fields_of::<T>()`, and qualified `..::reflect::fields_of::<T>()`
/// (such as `bstd::reflect::fields_of::<T>()` and `core::reflect::fields_of::<T>()`) as an
/// `inline for` / `for const` iterable, returning `T`.
fn fields_call(v: &ZirBodyView<'_>, iter: ExprId) -> Result<Option<TypeId>, Refused> {
    let Expr::Call { callee, args } = v.expr(iter)? else {
        return Ok(None);
    };
    if args.len != 0 {
        return Ok(None);
    }
    let Expr::Path(p) = v.expr(callee)? else {
        return Ok(None);
    };
    let path = v.path(p)?;
    if path.lang.is_some() {
        return Ok(None);
    }
    let segs = v.segments(path)?;
    let Some((last_raw, prefix)) = segs.split_last() else {
        return Ok(None);
    };
    let last = Segment::decode(*last_raw)?;
    if last.kind != SegKind::Ident || !last.has_args || last.parenthesized {
        return Ok(None);
    }
    let Some(last_name) = last.name else {
        return Ok(None);
    };
    let last_text = v.name_text(last_name)?;
    if prefix.is_empty() {
        if path.absolute || !matches!(last_text, "fields" | "fields_of") {
            return Ok(None);
        }
    } else {
        if last_text != "fields_of" {
            return Ok(None);
        }
        let Some(prev_raw) = prefix.last() else {
            return Ok(None);
        };
        let prev = Segment::decode(*prev_raw)?;
        let Some(prev_name) = prev.name else {
            return Ok(None);
        };
        if prev.kind != SegKind::Ident || prev.has_args || prev.parenthesized || v.name_text(prev_name)? != "reflect" {
            return Ok(None);
        }
        for &seg_raw in prefix {
            let seg = Segment::decode(seg_raw)?;
            if seg.has_args
                || seg.parenthesized
                || !matches!(
                    seg.kind,
                    SegKind::Ident | SegKind::Crate | SegKind::Super | SegKind::SelfMod | SegKind::DollarCrate
                )
            {
                return Ok(None);
            }
        }
    }
    let [arg_row] = *v.rows(last.args)? else {
        return Ok(None);
    };
    let GenericArg::Type(ty_arg) = GenericArg::decode(arg_row)? else {
        return Ok(None);
    };
    Ok(Some(ty_arg))
}

/// Prepares unexpanded `inline for pat in iter { body }` sites for the pre-unroll typeck pass:
/// replaces each single site with `{ iter; }`, each `zip_fields(lhs, rhs)` site with
/// `{ lhs; rhs; }` (blanking the synthetic `zip_fields` call and path callee so `blaze-typeck`
/// infers and records `expr_ty` for each iterable without resolving `zip_fields`), and each
/// `variants::<T>()` site with `{}` (blanking the synthetic `variants::<T>()` call and callee),
/// and blanks every unreachable expression and pattern inside `body` and `pat` to `Missing` so
/// writeback never reports `Unreached`.
fn wire_inline_fors(out: &mut TypeckBody) -> Result<(), Refused> using alloc: Alloc<'_> {
    enum Work {
        Expr(ExprId),
        Pat(PatId),
        Stmt(StmtId),
    }

    for &site in out.inline_fors.iter() {
        let malformed = |id| CheckError::Malformed(tc::Malformed::Expr(id));
        if !matches!(site.kind, InlineForKind::Single { .. }) {
            let call = out.exprs.get_mut(site.iter.ix()).ok_or_else(|| malformed(site.iter))?;
            let tc::Expr::Call { callee, .. } = core::mem::replace(call, tc::Expr::Missing) else {
                return Err(malformed(site.iter).into());
            };
            *out.exprs.get_mut(callee.ix()).ok_or_else(|| malformed(callee))? = tc::Expr::Missing;
        }
        let (stmts, tail) = match site.kind {
            InlineForKind::Single { iter } => {
                let site_range = *out.expr_ranges.get(site.expr.ix()).ok_or_else(|| malformed(site.expr))?;
                let loop_body_id = ExprId(len(out.exprs.len())?);
                out.exprs.push(tc::Expr::Block {
                    stmts: List::EMPTY,
                    tail: None,
                    scope: ScopeId(0),
                });
                out.expr_ranges.push(site_range);
                let loop_id = ExprId(len(out.exprs.len())?);
                out.exprs.push(tc::Expr::Loop { body: loop_body_id });
                out.expr_ranges.push(site_range);
                let stmt_id = StmtId(len(out.stmts.len())?);
                out.stmts.push(tc::Stmt::Expr { expr: iter, semi: true });
                let stmts = list_span(out.stmt_lists.len(), 1)?;
                out.stmt_lists.push(stmt_id);
                (stmts, Some(loop_id))
            }
            InlineForKind::Zip { lhs, rhs } => {
                let lhs_stmt = StmtId(len(out.stmts.len())?);
                out.stmts.push(tc::Stmt::Expr { expr: lhs, semi: true });
                let rhs_stmt = StmtId(len(out.stmts.len())?);
                out.stmts.push(tc::Stmt::Expr { expr: rhs, semi: true });
                let stmts = list_span(out.stmt_lists.len(), 2)?;
                out.stmt_lists.push(lhs_stmt);
                out.stmt_lists.push(rhs_stmt);
                (stmts, None)
            }
            InlineForKind::Variants { .. } | InlineForKind::Fields { .. } => (List::EMPTY, None),
        };
        *out.exprs.get_mut(site.expr.ix()).ok_or_else(|| malformed(site.expr))? =
            tc::Expr::Block { stmts, tail, scope: ScopeId(0) };
    }

    let mut work = scratch_vec::<Work>(out.inline_fors.len().saturating_mul(2));
    for site in out.inline_fors.iter() {
        work.push(Work::Expr(site.body));
        work.push(Work::Pat(site.pat));
    }

    while let Some(item) = work.pop() {
        match item {
            Work::Expr(id) => {
                let slot = out.exprs.get_mut(id.ix()).ok_or(CheckError::Malformed(tc::Malformed::Expr(id)))?;
                let expr = core::mem::replace(slot, tc::Expr::Missing);
                match expr {
                    tc::Expr::Missing
                    | tc::Expr::Lit(_)
                    | tc::Expr::Local(_)
                    | tc::Expr::Path(_)
                    | tc::Expr::Continue { .. }
                    | tc::Expr::Underscore
                    | tc::Expr::OffsetOf { .. } => {}
                    tc::Expr::Paren(x)
                    | tc::Expr::Loop { body: x }
                    | tc::Expr::Field { base: x, .. }
                    | tc::Expr::TupleField { base: x, .. }
                    | tc::Expr::Unary { operand: x, .. }
                    | tc::Expr::Ref { operand: x, .. }
                    | tc::Expr::RawRef { operand: x, .. }
                    | tc::Expr::OutRef { operand: x }
                    | tc::Expr::Cast { operand: x, .. }
                    | tc::Expr::Await(x)
                    | tc::Expr::Do(x)
                    | tc::Expr::Defer(x)
                    | tc::Expr::AsyncBlock { body: x, .. } => work.push(Work::Expr(x)),
                    tc::Expr::Break { value, .. } | tc::Expr::Return { value } => {
                        if let Some(x) = value {
                            work.push(Work::Expr(x));
                        }
                    }
                    tc::Expr::Become { value } => work.push(Work::Expr(value)),
                    tc::Expr::Block { stmts, tail, .. } | tc::Expr::ConstBlock { stmts, tail, .. } => {
                        for &s in tc::body::slice("stmt_lists", &out.stmt_lists, stmts)? {
                            work.push(Work::Stmt(s));
                        }
                        if let Some(t) = tail {
                            work.push(Work::Expr(t));
                        }
                    }
                    tc::Expr::If { cond, then, else_ } => {
                        work.push(Work::Expr(cond));
                        work.push(Work::Expr(then));
                        if let Some(e) = else_ {
                            work.push(Work::Expr(e));
                        }
                    }
                    tc::Expr::Let { pat, init } => {
                        work.push(Work::Pat(pat));
                        work.push(Work::Expr(init));
                    }
                    tc::Expr::Match { scrutinee, arms } => {
                        work.push(Work::Expr(scrutinee));
                        for arm in tc::body::slice("arms", &out.arms, arms)? {
                            work.push(Work::Pat(arm.pat));
                            if let Some(g) = arm.guard {
                                work.push(Work::Expr(g));
                            }
                            work.push(Work::Expr(arm.body));
                        }
                    }
                    tc::Expr::Call { callee, args } => {
                        work.push(Work::Expr(callee));
                        for &a in tc::body::slice("expr_lists", &out.expr_lists, args)? {
                            work.push(Work::Expr(a));
                        }
                    }
                    tc::Expr::MethodCall { receiver, args, .. } => {
                        work.push(Work::Expr(receiver));
                        for &a in tc::body::slice("expr_lists", &out.expr_lists, args)? {
                            work.push(Work::Expr(a));
                        }
                    }
                    tc::Expr::Binary { lhs, rhs, .. }
                    | tc::Expr::Assign { lhs, rhs }
                    | tc::Expr::AssignOp { lhs, rhs, .. }
                    | tc::Expr::Index { base: lhs, index: rhs } => {
                        work.push(Work::Expr(lhs));
                        work.push(Work::Expr(rhs));
                    }
                    tc::Expr::Tuple { elems }
                    | tc::Expr::Array { elems }
                    | tc::Expr::FormatArgs { args: elems, .. } => {
                        for &x in tc::body::slice("expr_lists", &out.expr_lists, elems)? {
                            work.push(Work::Expr(x));
                        }
                    }
                    tc::Expr::Repeat { elem, count, .. } => {
                        work.push(Work::Expr(elem));
                        if let Some(c) = count {
                            work.push(Work::Expr(c));
                        }
                    }
                    tc::Expr::Struct { fields, base, .. } | tc::Expr::Record { fields, base } => {
                        for fi in tc::body::slice("field_inits", &out.field_inits, fields)? {
                            work.push(Work::Expr(fi.expr));
                        }
                        if let Some(b) = base.expr() {
                            work.push(Work::Expr(b));
                        }
                    }
                    tc::Expr::Closure { params, body, .. } => {
                        for &p in tc::body::slice("pat_lists", &out.pat_lists, params)? {
                            work.push(Work::Pat(p));
                        }
                        work.push(Work::Expr(body));
                    }
                    tc::Expr::Asm { operands, .. } => {
                        for op in tc::body::slice("asm_operands", &out.asm_operands, operands)? {
                            work.push(Work::Expr(op.expr));
                            if let Some(o) = op.out_expr {
                                work.push(Work::Expr(o));
                            }
                        }
                    }
                }
            }
            Work::Pat(id) => {
                let slot = out.pats.get_mut(id.ix()).ok_or(CheckError::Malformed(tc::Malformed::Pat(id)))?;
                let pat = core::mem::replace(slot, tc::Pat::Missing);
                match pat {
                    tc::Pat::Missing
                    | tc::Pat::Wild
                    | tc::Pat::Lit(_)
                    | tc::Pat::NegLit(_)
                    | tc::Pat::Regex { .. }
                    | tc::Pat::Path(_) => {}
                    tc::Pat::Bind { sub, .. } => {
                        if let Some(s) = sub {
                            work.push(Work::Pat(s));
                        }
                    }
                    tc::Pat::Ref { inner, .. } => work.push(Work::Pat(inner)),
                    tc::Pat::Tuple { elems, .. }
                    | tc::Pat::TupleStruct { elems, .. }
                    | tc::Pat::Or { alts: elems }
                    | tc::Pat::Slice { elems, .. } => {
                        for &p in tc::body::slice("pat_lists", &out.pat_lists, elems)? {
                            work.push(Work::Pat(p));
                        }
                    }
                    tc::Pat::Struct { fields, .. } | tc::Pat::Record { fields, .. } => {
                        for fp in tc::body::slice("field_pats", &out.field_pats, fields)? {
                            work.push(Work::Pat(fp.pat));
                        }
                    }
                    tc::Pat::Range { lo, hi, .. } => {
                        if let Some(p) = lo {
                            work.push(Work::Pat(p));
                        }
                        if let Some(p) = hi {
                            work.push(Work::Pat(p));
                        }
                    }
                }
            }
            Work::Stmt(id) => {
                let &stmt = out.stmts.get(id.ix()).ok_or(CheckError::Malformed(tc::Malformed::Stmt(id)))?;
                match stmt {
                    tc::Stmt::Item => {}
                    tc::Stmt::Expr { expr, .. } => work.push(Work::Expr(expr)),
                    tc::Stmt::Let { pat, init, else_, .. } => {
                        work.push(Work::Pat(pat));
                        if let Some(x) = init {
                            work.push(Work::Expr(x));
                        }
                        if let Some(x) = else_ {
                            work.push(Work::Expr(x));
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Pattern types: `core::pattern_type!(T is PAT)` (typeck.md, "Pattern types")

/// One end of a range as written in a pattern type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PatEnd<'t> {
    /// An integer literal, its sign apart (`-1` is `{ neg: true, magnitude: 1 }`).
    Int { neg: bool, magnitude: u128 },
    /// A `char` literal, by its scalar value.
    Char(u32),
    /// A path to a constant (`HALF_USIZE`, `u32::MAX`): the caller evaluates it.
    Path(&'t str),
}

/// One range of a pattern type as written: `start..end`, `start..=end`, an end left open, or a
/// single literal (`start ..= start`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PatRange<'t> {
    pub start: Option<PatEnd<'t>>,
    pub end: Option<PatEnd<'t>>,
    pub inclusive: bool,
}

/// The input of `pattern_type!` read from its text: the base's text (the caller lowers it as a
/// type) and the pattern, `!null`, a finite const value set (`in CONST_SLICE`), or an or of
/// ranges (at most `crate::MAX_PATTERN_RANGES`).
#[derive(Clone, Copy, Debug)]
pub struct PatternTypeText<'t> {
    pub base: &'t str,
    pub not_null: bool,
    pub in_const: Option<&'t str>,
    pub ranges: [Option<PatRange<'t>>; crate::MAX_PATTERN_RANGES],
}

/// Reads `T is PAT`, the input of the pinned library's built-in `pattern_type!` (core/src/pat.rs;
/// the forms core writes are in typeck.md, "Pattern types": integer and `char` ranges with
/// literal or path ends, ors of them, and `!null`) or Blaze's finite const value-set pattern type
/// (`T is in CONST_SLICE`). A form outside these is `Refused::Form` naming it, at `range` (the
/// macro call's).
pub fn parse_pattern_type(input: &str, range: blaze_surface::Range) -> Result<PatternTypeText<'_>, Refused> {
    let refuse = |what: &'static str| Refused::Form { what, range };
    let at = word_at(input, "is").ok_or(refuse("a `pattern_type!` without `is`"))?;
    let base = input.get(..at).ok_or(refuse("an invalid pattern type boundary"))?.trim();
    let pat = input.get(at..).and_then(|s| s.strip_prefix("is"))
        .ok_or(refuse("an invalid pattern type boundary"))?.trim();
    if base.is_empty() {
        return Err(refuse("a `pattern_type!` without a base type"));
    }
    let mut out = PatternTypeText {
        base,
        not_null: false,
        in_const: None,
        ranges: [None; crate::MAX_PATTERN_RANGES],
    };
    if let Some(rest) = pat.strip_prefix('!') {
        if rest.trim() != "null" {
            return Err(refuse("a negated pattern other than `!null` in a pattern type"));
        }
        out.not_null = true;
        return Ok(out);
    }
    if let Some(rest) = pat.strip_prefix("in") {
        if rest.as_bytes().first().map_or(true, |&c| !(c.is_ascii_alphanumeric() || c == b'_')) {
            let expr = rest.trim();
            if expr.is_empty() {
                return Err(refuse("a finite value-set pattern type without a const expression after `in`"));
            }
            out.in_const = Some(expr);
            return Ok(out);
        }
    }
    for (i, alt) in pattern_alternatives(pat).enumerate() {
        let slot = out.ranges.get_mut(i).ok_or(refuse("a pattern type with more than 16 ranges"))?;
        let alt = alt.trim();
        let (start, end, inclusive) = match alt.split_once("..") {
            Some((start, rest)) => {
                let (inclusive, after) = match rest.strip_prefix('=') {
                    Some(after) => (true, after),
                    None => (false, rest),
                };
                let start = start.trim();
                let after = after.trim();
                let start = if start.is_empty() { None } else { Some(pat_end(start).ok_or(refuse("a range end in a pattern type that is not a literal or a path"))?) };
                let end = if after.is_empty() { None } else { Some(pat_end(after).ok_or(refuse("a range end in a pattern type that is not a literal or a path"))?) };
                if end.is_none() && inclusive {
                    return Err(refuse("an inclusive range with no end in a pattern type"));
                }
                (start, end, inclusive)
            }
            None => {
                let one = pat_end(alt).ok_or(refuse("a pattern in a pattern type that is not a range, a literal or `!null`"))?;
                (Some(one), Some(one), true)
            }
        };
        *slot = Some(PatRange { start, end, inclusive });
    }
    Ok(out)
}

/// Only unquoted pipes separate alternatives. Leave literal validation to pat_end.
fn pattern_alternatives(pat: &str) -> impl Iterator<Item = &str> {
    let mut quote = None;
    let mut escaped = false;
    pat.split(move |ch: char| {
        if let Some(delimiter) = quote {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == delimiter {
                quote = None;
            }
        } else if matches!(ch, '\'' | '"') {
            quote = Some(ch);
        } else {
            return ch == '|';
        }
        false
    })
}

/// The byte offset of `word` standing alone (not inside an identifier) in `text`.
fn word_at(text: &str, word: &str) -> Option<usize> {
    let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let bytes = text.as_bytes();
    for (at, _) in text.match_indices(word) {
        let before = at.checked_sub(1).and_then(|i| bytes.get(i)).map_or(true, |&c| !ident(c));
        let after = bytes.get(at + word.len()).map_or(true, |&c| !ident(c));
        if before && after {
            return Some(at);
        }
    }
    None
}

/// Range ends are integer, byte or character literals, or constant paths.
fn pat_end(text: &str) -> Option<PatEnd<'_>> {
    let text = text.trim();
    if let Some(body) = text.strip_prefix("b'") {
        let byte = byte_value(body.strip_suffix('\'')?)?;
        return Some(PatEnd::Int { neg: false, magnitude: u128::from(byte) });
    }
    if let Some(body) = text.strip_prefix('\'').and_then(|t| t.strip_suffix('\'')) {
        return char_value(body).map(PatEnd::Char);
    }
    let (neg, digits) = match text.strip_prefix('-') {
        Some(rest) => (true, rest.trim_start()),
        None => (false, text),
    };
    if digits.as_bytes().first().is_some_and(u8::is_ascii_digit) {
        return int_literal(digits).map(|(magnitude, _)| PatEnd::Int { neg, magnitude });
    }
    // Expanded tokens may have spaces beside `::`. Keep the original text for
    // resolution, but never accept separated identifiers as one segment.
    let path_char = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '$';
    let path = digits.strip_prefix("::").unwrap_or(digits);
    if !neg && path.split("::").all(|part| {
        let part = part.trim();
        !part.is_empty() && part.chars().all(path_char)
    }) {
        return Some(PatEnd::Path(digits));
    }
    None
}

/// Consume the digits and closing brace following a Unicode escape opener.
fn unicode_escape(chars: &mut impl Iterator<Item = char>) -> Option<char> {
    let mut digits = 0;
    let mut value = 0u32;
    for ch in chars {
        match ch {
            '}' if digits != 0 => return char::from_u32(value),
            '_' if digits != 0 => continue,
            _ if digits == 6 => return None,
            _ => {
                value = value * 16 + ch.to_digit(16)?;
                digits += 1;
            }
        }
    }
    None
}

/// Byte literals share character escapes, but allow all 256 hex values and no Unicode escapes.
fn byte_value(body: &str) -> Option<u8> {
    if let Some(hex) = body.strip_prefix("\\x") {
        let mut digits = hex.chars();
        let value = digits.next()?.to_digit(16)? * 16 + digits.next()?.to_digit(16)?;
        let Ok(byte) = u8::try_from(value) else { return None };
        return digits.next().is_none().then_some(byte);
    }
    match body.as_bytes() {
        b"\\n" => Some(b'\n'),
        b"\\r" => Some(b'\r'),
        b"\\t" => Some(b'\t'),
        b"\\0" => Some(b'\0'),
        b"\\\\" => Some(b'\\'),
        b"\\'" => Some(b'\''),
        b"\\\"" => Some(b'"'),
        &[byte] if byte.is_ascii() && !matches!(byte, b'\n' | b'\r' | b'\t' | b'\'' | b'\\') => Some(byte),
        _ => None,
    }
}

fn char_value(body: &str) -> Option<u32> {
    if let Some(hex) = body.strip_prefix("\\u{") {
        let mut chars = hex.chars();
        let scalar = unicode_escape(&mut chars)?;
        return chars.next().is_none().then_some(u32::from(scalar));
    }
    if body.is_ascii() {
        return byte_value(body).filter(u8::is_ascii).map(u32::from);
    }
    let mut chars = body.chars();
    let c = chars.next()?;
    chars.next().is_none().then_some(u32::from(c))
}

/// The pattern type `base is PAT` from what [`parse_pattern_type`] read, `base` already lowered
/// by the caller (`Types::ty`), as `blaze_typeck`'s canonical node. `pointer_bits` is the
/// target's pointer width (`usize`, `isize` and an address); `eval` gives the bits of a path end
/// (a constant of the base's type, evaluated by the caller's constant evaluator). A base that is
/// not an integer, `char`, raw pointer or (for `!null`) a generic parameter is `Refused::Form`.
pub fn pattern_type(
    tys: &mut PortableTys<'_>,
    base: PTy,
    text: &PatternTypeText<'_>,
    pointer_bits: u32,
    range: blaze_surface::Range,
    eval: &mut dyn FnMut(&str) -> Result<u128, Refused>,
) -> Result<PTy, Refused> {
    use crate::{IntTy, PNode, UintTy};
    let refuse = |what: &'static str| Refused::Form { what, range };
    if !(1..=128).contains(&pointer_bits) {
        return Err(refuse("a target pointer width outside 1..=128 bits"));
    }
    let width = |i: Option<IntTy>, u: Option<UintTy>| match (i, u) {
        (Some(IntTy::I8), _) | (_, Some(UintTy::U8)) => 8,
        (Some(IntTy::I16), _) | (_, Some(UintTy::U16)) => 16,
        (Some(IntTy::I32), _) | (_, Some(UintTy::U32)) => 32,
        (Some(IntTy::I64), _) | (_, Some(UintTy::U64)) => 64,
        (Some(IntTy::I128), _) | (_, Some(UintTy::U128)) => 128,
        (Some(IntTy::Bits(w)), _) | (_, Some(UintTy::Bits(w))) => u32::from(w.get()),
        (Some(IntTy::Isize) | None, Some(UintTy::Usize) | None) => pointer_bits,
    };
    if text.in_const.is_some() {
        return Err(refuse(
            "a finite const value-set pattern type (`T is in CONST_SLICE`) requires const-slice evaluation",
        ));
    }
    if text.not_null {
        // `!null` is every address but zero (pat.rs, non_null.rs `NonNull::pointer`).
        if !matches!(tys.view().node(base)?, PNode::Ptr(..) | PNode::Param(_)) {
            return Err(refuse("`!null` on a type that is not a raw pointer"));
        }
        let usize_ = tys.intern(PNode::Uint(UintTy::Usize))?;
        let max = if pointer_bits >= 128 { u128::MAX } else { (1u128 << pointer_bits) - 1 };
        return Ok(tys.pattern(base, usize_, pointer_bits, &[(1, max)])?);
    }
    // The base's width, signedness and value range (`char`'s is its scalar values).
    let base_node = tys.view().node(base)?;
    let char_base = matches!(base_node, PNode::Char);
    let (bits, signed, min, max) = match base_node {
        PNode::Int(i) => {
            let w = width(Some(i), None);
            let sign = 1u128.checked_shl(w - 1).ok_or(CheckError::Limit(tc::Limit::PatternRanges))?;
            (w, true, sign, sign - 1)
        }
        PNode::Uint(u) => {
            let w = width(None, Some(u));
            if w > 128 {
                return Err(CheckError::Limit(tc::Limit::PatternRanges).into());
            }
            (w, false, 0, if w >= 128 { u128::MAX } else { (1u128 << w) - 1 })
        }
        PNode::Char => (32, false, 0, 0x10_FFFF),
        PNode::Bool | PNode::Float(..) | PNode::Str | PNode::Never | PNode::Tuple(..) | PNode::Record(..)
        | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..)
        | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..)
        | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
        | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
        | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. }
        | PNode::ExAuto(..) | PNode::Foreign(..) => return Err(refuse("a range pattern type over a type that is not an integer or `char`")),
    };
    let mask = if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 };
    // Numeric order of two values' bits: a signed value's sign bit flipped.
    let key = |v: u128| if signed { v ^ (1u128 << (bits - 1)) } else { v };
    let mut value = |end: PatEnd<'_>| -> Result<u128, Refused> {
        Ok(match end {
            PatEnd::Int { .. } if char_base => return Err(refuse("an integer bound in a character pattern")),
            PatEnd::Int { neg: false, magnitude } if magnitude <= max => magnitude,
            PatEnd::Int { neg: true, magnitude } if signed && magnitude <= min => magnitude.wrapping_neg(),
            PatEnd::Int { neg: false, .. } => return Err(refuse("a pattern bound above the base type's maximum")),
            PatEnd::Int { neg: true, .. } if signed => return Err(refuse("a pattern bound below the base type's minimum")),
            PatEnd::Int { neg: true, .. } => return Err(refuse("a negative end in a pattern type over an unsigned base")),
            PatEnd::Char(c) if char_base && char::from_u32(c).is_some() => u128::from(c),
            PatEnd::Char(_) => return Err(refuse("an invalid character bound for this pattern type")),
            PatEnd::Path(p) => {
                let raw = eval(p)?;
                // Constant evaluators may return a sign-extended negative value.
                let extended = signed && (raw & min) != 0 && (raw | mask) == u128::MAX;
                if raw > mask && !extended {
                    return Err(refuse("a pattern constant outside the base type's width"));
                }
                if char_base {
                    let Ok(scalar) = u32::try_from(raw) else {
                        return Err(refuse("a character bound wider than 32 bits"));
                    };
                    char::from_u32(scalar).ok_or(refuse("a pattern constant that is not a Unicode scalar"))?;
                }
                raw
            }
        } & mask)
    };
    let mut pairs = [(0u128, 0u128); crate::MAX_PATTERN_RANGES];
    let mut n = 0;
    for r in text.ranges.iter().flatten() {
        let start = match r.start {
            Some(e) => value(e)?,
            None => min,
        };
        let end = match (r.end, r.inclusive) {
            (Some(e), true) => value(e)?,
            (Some(e), false) => {
                let e = value(e)?;
                if key(e) <= key(start) {
                    return Err(refuse("an empty range in a pattern type"));
                }
                e.wrapping_sub(1) & mask
            }
            (None, _) => max,
        };
        if key(start) > key(end) {
            return Err(refuse("an empty range in a pattern type"));
        }
        *pairs.get_mut(n).ok_or(CheckError::Limit(tc::Limit::PatternRanges))? = (start, end);
        n += 1;
    }
    let ranges = pairs.get(..n).ok_or(CheckError::Limit(tc::Limit::PatternRanges))?;
    Ok(tys.pattern(base, base, bits, ranges)?)
}

/// One `R: Lacks<field>` row-disjointness bound extracted from a signature's generic parameters
/// or `where` clauses.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct LoweredLacks<'a> {
    /// Text of the row type parameter (e.g. `"R"`).
    pub row_name: &'a str,
    /// Unquoted field name proven absent from the row tail (e.g. `"hp"`).
    pub field: &'a str,
}

/// Unquotes a Rust string literal (`"hp"` -> `Some("hp")`); returns `None` if not a quoted string.
fn unquote_str_lit(s: &str) -> Option<&str> {
    let inner = s.trim().strip_prefix('"')?.strip_suffix('"')?;
    if !inner.is_empty() && !inner.contains('\\') && !inner.contains('"') {
        Some(inner)
    } else {
        None
    }
}

/// If `bound` is a `Lacks<...>` bound (`Lacks<"hp">`, `Lacks<hp>`, `Lacks<"a", "b">`), appends
/// each lacked field name to `out` and returns `true`; otherwise returns `false`.
pub fn lacks_fields_of_bound<'a>(
    view: &ZirBodyView<'a>,
    bound: Bound,
    out: &mut Vec<&'a str>,
) -> Result<bool, Refused> using alloc: Alloc<'_> {
    visit_lacks_fields(view, bound, |field| out.push(field))
}

fn visit_lacks_fields<'a>(
    view: &ZirBodyView<'a>,
    bound: Bound,
    mut emit: impl FnMut(&'a str),
) -> Result<bool, Refused> {
    let Bound::Trait { ty, .. } = bound else { return Ok(false) };
    let TypeRef::Path(path_idx) = view.ty(ty)? else { return Ok(false) };
    let path = view.path(path_idx)?;
    let segs = view.rows(path.segments)?;
    let Some(&last_row) = segs.last() else { return Ok(false) };
    let seg = Segment::decode(last_row)?;
    let Some(seg_name) = seg.name else { return Ok(false) };
    if view.name_text(seg_name)? != "Lacks" {
        return Ok(false);
    }
    for &arg_row in view.rows(seg.args)? {
        match GenericArg::decode(arg_row)? {
            GenericArg::Const(c) => {
                let raw = view.text_at(view.const_range(c)?)?;
                if let Some(field) = unquote_str_lit(raw) {
                    emit(field);
                }
            }
            GenericArg::Type(t) => {
                let raw = view.text_at(view.type_range(t)?)?.trim();
                if let Some(field) = unquote_str_lit(raw) {
                    emit(field);
                } else if !raw.is_empty() {
                    emit(raw);
                }
            }
            GenericArg::Lifetime(_) | GenericArg::AssocType { .. }
            | GenericArg::AssocConst { .. } | GenericArg::AssocBound { .. } => {}
        }
    }
    Ok(true)
}

/// Extracts every `Lacks<field>` row-disjointness predicate declared on `view`'s generic
/// parameters (`fn f<R: Lacks<"hp">>`) and `where` clauses (`where R: Lacks<"hp">`).
pub fn extract_lacks_bounds<'a, 'v>(
    view: &ZirBodyView<'v>,
) -> Result<Guarded<'a, Vec<LoweredLacks<'v>>>, Refused> using alloc: Alloc<'a> {
    let mut out = Guarded::new(Vec::<LoweredLacks<'v>>::new(), alloc);
    let mut append = |row_name: &'v str, bounds: List| -> Result<(), Refused> {
        for &brow in view.rows(bounds)? {
            visit_lacks_fields(view, Bound::decode(brow)?, |field| {
                out.value_mut().push(LoweredLacks { row_name, field });
            })?;
        }
        Ok(())
    };

    for &row in view.rows(view.list(head::GENERICS))? {
        if let GenericParam::Type { name, bounds, .. } = GenericParam::decode(row)? {
            append(view.name_text(name)?, bounds)?;
        }
    }

    for &row in view.rows(view.list(head::WHERE))? {
        if let WherePred::Type { ty, bounds, .. } = WherePred::decode(row)? {
            append(view.text_at(view.type_range(ty)?)?.trim(), bounds)?;
        }
    }

    Ok(out)
}

/// Lowers a `TypeRef::Record(fields)` (closed `{ a: A, b: B }`, spread `{ ..Base, c: C }`,
/// omission `{ ..Base, -b }`, or open row-polymorphic `{ a: A, b: B, ..R }`) into `tys` in
/// deterministic canonical UTF-8 field order, registering its [`tc::RecordSchema`] (closed or
/// open) on `tys`.
///
/// Closed records intern `PNode::Record(closed_schema, [f0, .., fn])`; open records intern
/// `PNode::Record(open_schema, [f0, .., fn, tail_ty])` where `tail_ty` is the row variable `R`.
pub fn lower_record_type_ref(
    view: &ZirBodyView<'_>,
    fields: List,
    range: blaze_surface::Range,
    types: &mut dyn Types,
    tys: &mut PortableTys<'_>,
) -> Result<PTy, Refused> {
    with alloc = tys.alloc() { lower_record_type_in(view, fields, range, types, tys) }
}

fn lower_record_type_in(
    view: &ZirBodyView<'_>,
    fields: List,
    range: blaze_surface::Range,
    types: &mut dyn Types,
    tys: &mut PortableTys<'_>,
) -> Result<PTy, Refused> using alloc: Alloc<'_> {
    let rows = view.rows(fields)?;
    use blaze_hash::cap::Map;

    // Override and omit by name in expected O(1). Canonical order is set after merging.
    let mut merged = LinearGuard::new(
        Map::<Name, (Option<&str>, PTy)>::with_capacity(rows.len().min(INITIAL_ROWS)),
        move |map: Map<Name, (Option<&str>, PTy)>| map.drop_with(alloc),
    );
    let mut row_tail: Option<PTy> = None;

    for &row in rows {
        let f = Field::decode(row)?;
        if f.omitted {
            let Some(nm) = f.name else {
                return Err(Refused::Form {
                    what: "record type omission `-field` is missing a field name",
                    range,
                });
            };
            let raw = view.name_text(nm)?;
            let text = raw.strip_prefix("r#").unwrap_or(raw);
            let name = Name::of(text);
            if merged.remove(&name).is_none() {
                return Err(Refused::Form {
                    what: "record type omits a field that is not present in the merged spread",
                    range: view.site(view.name_range(nm)?)?,
                });
            }
            continue;
        }
        let kid_ty = types.ty(view, f.ty, tys)?;
        match f.name {
            Some(nm) => {
                let raw = view.name_text(nm)?;
                let text = raw.strip_prefix("r#").unwrap_or(raw);
                let name = Name::of(text);
                types.note_record_field_name(name, text);
                let _ = merged.insert(name, (Some(text), kid_ty));
            }
            None => {
                let tv = tys.view();
                if let tc::PNode::Record(base_schema, base_list) = tv.node(kid_ty)? {
                    let base_names = tv.record_names(base_schema).ok_or(Refused::Form {
                        what: "record spread target has no registered schema",
                        range,
                    })?;
                    let base_tys = tv.list(base_list)?;
                    let explicit_n = base_names.len();
                    if tc::RecordSchema::is_open_arity(explicit_n, base_list.len) {
                        if row_tail.is_some() {
                            return Err(Refused::Form {
                                what: "record type cannot have more than one open row tail (`..R`)",
                                range,
                            });
                        }
                        let Some(&tail) = base_tys.get(explicit_n) else {
                            return Err(Refused::Form {
                                what: "record spread missing open row tail",
                                range,
                            });
                        };
                        row_tail = Some(tail);
                    } else if base_tys.len() != explicit_n {
                        return Err(Refused::Form {
                            what: "record spread field count mismatch",
                            range,
                        });
                    }
                    for (&bnm, &bty) in base_names.iter().zip(base_tys.iter()) {
                        if let Some(slot) = merged.get_mut(&bnm) {
                            slot.1 = bty;
                        } else {
                            let _ = merged.insert(bnm, (None, bty));
                        }
                    }
                } else {
                    if row_tail.is_some() {
                        return Err(Refused::Form {
                            what: "record type cannot have more than one open row tail (`..R`)",
                            range,
                        });
                    }
                    row_tail = Some(kid_ty);
                }
            }
        }
    }

    // Resolve every spread field's real UTF-8 text before sorting so `{ ..A, ..B, c: C }`,
    // `{ c: C, ..B, ..A }`, and `{ a: ..., b: ..., c: C }` ALWAYS produce the exact same
    // canonical UTF-8 field layout and `RecordSchema` hash.
    let mut resolved = scratch_vec::<(&str, Name, PTy)>(merged.len());
    for (&nm, &(opt_text, fty)) in merged.iter() {
        let text = match opt_text {
            Some(t) => t,
            None => match types.record_field_name(nm) {
                Some(t) => t,
                None => match view.name_text_of(nm)? {
                    Some(t) => t,
                    None => {
                        return Err(Refused::Form {
                            what: "record spread field name is not registered",
                            range,
                        });
                    }
                },
            },
        };
        resolved.push((text, nm, fty));
    }

    resolved.sort_unstable_by(|a, b| a.0.cmp(b.0).then_with(|| a.1.cmp(&b.1)));
    let mut sorted_names = scratch_vec::<Name>(resolved.len());
    let mut sorted_tys = scratch_vec::<PTy>(resolved.len() + usize::from(row_tail.is_some()));
    for &(_, nm, fty) in resolved.iter() {
        sorted_names.push(nm);
        sorted_tys.push(fty);
    }
    let schema = match row_tail {
        Some(tail_ty) => {
            sorted_tys.push(tail_ty);
            tc::RecordSchema::of_open_sorted_names(&sorted_names)
        }
        None => tc::RecordSchema::of_sorted_names(&sorted_names),
    };
    tys.register_record_schema(schema, &sorted_names)
        .map_err(Refused::Check)?;
    let list = tys.intern_list(&sorted_tys)?;
    Ok(tys.intern(tc::PNode::Record(schema, list))?)
}

#[cfg(test)]
mod record_ops_tests {
    use super::{
        Alloc, BadRow, ConstIdx, DropWith, ExprId, FnMode, IntTy, Name, PTy, PatEnd, PatRange,
        PortableTys, Refused, TypeId, TypeRef, Types, UintTy, ZirBodyView, collect_type_regions,
        head, lower_record_type_ref, parse_pattern_type, pat_end, pattern_alternatives, scratch_vec, tc,
        to_typeck, verification_mode,
    };
    use crate::tests::{present, success};
    use blaze_own::cap;
    use blaze_zir::body::form::FloatTy;

    #[test]
    fn only_unquoted_pipes_separate_pattern_alternatives() {
        let range = blaze_surface::Range { start: 0, end: 0 };
        let parsed = success(parse_pattern_type(r#"char is '\'' | '|' | '\\' | '\x7c' | '\"'"#, range));
        for (slot, ch) in parsed.ranges.iter().zip(['\'', '|', '\\', '|', '"']) {
            let end = Some(PatEnd::Char(u32::from(ch)));
            assert_eq!(*slot, Some(PatRange { start: end, end, inclusive: true }));
        }
        assert!(pattern_alternatives(r#""a\"|b"|'|'"#).eq([r#""a\"|b""#, "'|'"]));
    }

    #[test]
    fn byte_pattern_ends_require_one_byte_and_valid_escapes() {
        for (text, byte) in [
            ("b'a'", b'a'), (r"b'\x00'", 0), (r"b'\xFf'", 255),
            (r"b'\n'", b'\n'), (r"b'\r'", b'\r'), (r"b'\t'", b'\t'), (r"b'\0'", 0),
            (r"b'\''", b'\''), (r#"b'\"'"#, b'"'), (r"b'\\'", b'\\'),
        ] {
            assert_eq!(pat_end(text), Some(PatEnd::Int { neg: false, magnitude: u128::from(byte) }));
        }
        for text in [
            "b''", "b'ab'", "b'é'", "b'''", "b'\t'", r"b'\q'", r"b'\u{41}'",
            r"b'\x0'", r"b'\x000'", r"b'\xgg'", r"'\xff'",
        ] {
            assert_eq!(pat_end(text), None, "{text}");
        }
    }

    struct TestCfg;
    impl blaze_zir::body::Cfg for TestCfg {
        fn atom(&mut self, _: &str, _: Option<&str>) -> blaze_zir::body::CfgAnswer {
            blaze_zir::body::CfgAnswer::Yes
        }
    }

    #[test]
    fn byte_arithmetic_keeps_exact_operand_magnitudes() -> Result<(), &'static str> {
        use blaze_zir::body::{NoModule, lower_body_with_extensions};
        let alloc = blaze_own::testing::heap().alloc();
        let lowered = success(lower_body_with_extensions(
            r"fn f() { b'A' + 1u8; b'\xff' - 1u8; }",
            blaze_surface::Edition::E2024, blaze_zir::Extensions::ALL_BLAZE, &mut TestCfg, &mut NoModule, alloc,
        ));
        let source = lowered.view();
        assert!(source.diags.is_empty(), "{:?}", source.diags);
        let mut tys = PortableTys::new_in(alloc);
        let mut env = RecordTestTypes::new(alloc);
        let body = success(with alloc = alloc { to_typeck(&source, tc::ItemKey(1), &mut tys, &mut env) });
        let input = body.view(tys.view());
        let operands = input.exprs.iter().filter_map(|expr| {
            let tc::Expr::Binary { lhs, rhs, .. } = expr else { return None };
            Some((input.call_arg_int(*lhs), input.call_arg_int(*rhs)))
        });
        assert!(operands.eq([(Some(65), Some(1)), (Some(255), Some(1))]));
        Ok(())
    }

    #[test]
    fn copied_body_keeps_scopes_and_both_is_lowerings() -> Result<(), &'static str> {
        use blaze_zir::body::{NoModule, lower_body_with_extensions};
        let alloc = blaze_own::testing::heap().alloc();
        let lowered = success(lower_body_with_extensions(
            "unsafe(ptr) fn f(cb: fn[&](u8) -> bool / e) { proof { true; } unsafe(bounds) { if x is Some(v) { v; } x is Some(y) } }",
            blaze_surface::Edition::E2024, blaze_zir::Extensions::ALL_BLAZE, &mut TestCfg, &mut NoModule, alloc,
        ));
        let source = lowered.view();
        assert!(source.diags.is_empty(), "{:?}", source.diags);
        let mut tys = PortableTys::new_in(alloc);
        let mut env = RecordTestTypes::new(alloc);
        let body = success(with alloc = alloc { to_typeck(&source, tc::ItemKey(1), &mut tys, &mut env) });
        let mut copy = success(blaze_own::CloneIn::try_clone_in(&body, alloc));
        let fork = success(tys.fork_in(alloc));
        tys.clear();
        assert_eq!(tys.view().fn_hazards, None);
        let input = copy.view(fork.view());
        assert!(matches!(input.fn_hazards(), Some(blaze_zir::UnsafeHazards::Scoped(_))));
        assert_eq!(input.fn_hazards(), source.fn_hazards());
        assert_eq!(input.params.len(), 1);
        let &[block] = input.unsafe_blocks else { return Err("missing unsafe block") };
        assert_eq!(input.block_hazards(block), source.block_hazards(block));
        assert_ne!(input.block_hazards(block), input.fn_hazards());
        let mut chains = 0;
        let mut matches = 0;
        for i in 0..source.exprs.len() {
            let Ok(index) = u32::try_from(i) else { return Err("expression index") };
            let id = ExprId(index);
            assert_eq!(input.is_pattern_expr(id), source.is_pattern_expr(id));
            if let Some(origin) = input.is_pattern_expr(id) {
                if origin.in_condition_chain { chains += 1 } else { matches += 1 }
            }
        }
        assert_eq!((chains, matches), (1, 1));
        assert!(tc::project_owned_body(&mut copy, alloc));
        let cached = copy.view(tc::PTys::EMPTY);
        assert_eq!(cached.fn_hazards(), source.fn_hazards());
        let &[runtime] = cached.unsafe_blocks else { return Err("missing projected unsafe block") };
        assert_eq!(cached.source_expr(runtime), block);
        assert_eq!(cached.block_hazards(runtime), source.block_hazards(block));
        assert_eq!(cached.types.is_patterns.len(), 2);
        Ok(())
    }

    #[test]
    fn copied_item_keeps_callback_contract_from_signature() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let file = super::Guarded::new(success(with alloc = alloc {
            blaze_zir::lower_file(
                b"fn run(x: u8, cb: fn[&](u8) -> bool / e) / e { cb(x); }",
                blaze_zir::Edition::Edition2024,
                blaze_zir::Extensions::ALL_BLAZE,
            )
        }), alloc);
        let view = file.view();
        let item = (0..view.item_kind.len()).find(|&i| view.item_name_text(i) == "run").ok_or("missing run")?;
        let mut tys = PortableTys::new_in(alloc);
        let mut env = RecordTestTypes::new(alloc);
        let body = success(with alloc = alloc {
            super::lower_zir_item_to_typeck(
                view, item, tc::ItemKey(1), &mut TestCfg, &mut blaze_zir::body::NoModule, &mut tys, &mut env,
            )
        });
        let copy = with alloc = alloc { body.copy_in() };
        let kept = success(tys.keep_in(alloc));
        tys.clear();
        let input = copy.view(success(kept.view(&tys)));
        let &[(1, (capture, row))] = input.types.param_callables else { return Err("missing callback") };
        assert_eq!(capture, blaze_ty::CallableCapture::Ref);
        assert_eq!(row.vars(), &[blaze_ty::effect_ty::EffectVar(0)]);
        Ok(())
    }

    fn alias_regions<const N: usize>(src: &str, out: &mut [Name; N]) -> Result<usize, BadRow> {
        let lowered = success(blaze_zir::body::lower_signature_with_extensions(
            src,
            blaze_surface::Edition::E2024,
            blaze_zir::Extensions::ALL_BLAZE,
            &mut TestCfg,
            blaze_own::testing::heap().alloc(),
        ));
        let view = lowered.view();
        assert!(view.diags.is_empty(), "{:?}", view.diags);
        let root = TypeId(present(view.head_opt(head::TY)));
        collect_type_regions(&view, root, out)
    }

    #[test]
    fn out_ref_regions_deduplicate_at_capacity_and_reject_a_new_name() {
        let mut out = [Name(0); 1];
        assert_eq!(alias_regions("type A = &out (u8 in a, u8 in a);", &mut out), Ok(1));
        assert_eq!(out, [Name::of("a")]);
        assert!(alias_regions("type A = &out (u8 in a, u8 in b);", &mut out).is_err());
    }

    #[test]
    fn region_walk_requires_space_and_fuel_for_the_last_child() {
        let alloc = blaze_own::testing::heap().alloc();
        // Each nested tuple costs 31 steps. The last pair straddles 512
        // visited types while keeping fewer than 64 pending at every step.
        for (nested, leaves, complete) in [(0, 64, true), (0, 65, false), (16, 15, true), (16, 16, false)] {
            let mut src = cap::String::new();
            with alloc = alloc {
                src.push_str("type A = (");
                for _ in 0..nested {
                    src.push_str("(");
                    for _ in 0..30 {
                        src.push_str("u8,");
                    }
                    src.push_str("),");
                }
                for _ in 0..leaves {
                    src.push_str("u8,");
                }
                src.push_str(");");
            }
            let result = alias_regions(src.as_str(), &mut [Name(0); 1]);
            src.drop_with(alloc);
            assert_eq!(result.is_ok(), complete, "{nested} tuples and {leaves} leaves");
        }
    }

    struct RecordTestTypes<'a> {
        aliases: cap::Vec<(Name, PTy)>,
        field_names: cap::Vec<(Name, usize, usize)>,
        text: cap::String,
        alloc: Alloc<'a>,
    }

    impl Drop for RecordTestTypes<'_> {
        fn drop(&mut self) {
            blaze_own::replace_linear(&mut self.aliases, cap::Vec::new()).drop_with(self.alloc);
            blaze_own::replace_linear(&mut self.field_names, cap::Vec::new()).drop_with(self.alloc);
            blaze_own::replace_linear(&mut self.text, cap::String::new()).drop_with(self.alloc);
        }
    }

    impl<'a> RecordTestTypes<'a> {
        fn new(alloc: Alloc<'a>) -> Self {
            Self {
                aliases: cap::Vec::new(),
                field_names: cap::Vec::new(),
                text: cap::String::new(),
                alloc,
            }
        }

        fn define_alias(&mut self, name: &str, ty: PTy) {
            with alloc = self.alloc { self.aliases.push((Name::of(name), ty)); }
        }

        fn lower_alias_sig(&mut self, src: &str, tys: &mut PortableTys<'_>) -> Result<PTy, Refused> {
            let lowered = success(blaze_zir::body::lower_signature_with_extensions(
                src,
                blaze_surface::Edition::E2024,
                blaze_zir::Extensions::ALL_BLAZE,
                &mut TestCfg,
                self.alloc,
            ));
            let view = lowered.view();
            assert!(view.diags.is_empty(), "diags: {:?}", view.diags);
            let root = TypeId(present(view.head_opt(head::TY)));
            self.ty(&view, root, tys)
        }
    }

    impl Types for RecordTestTypes<'_> {
        fn ty(&mut self, view: &ZirBodyView<'_>, t: TypeId, tys: &mut PortableTys<'_>) -> Result<PTy, Refused> {
            let range = view.site(view.type_range(t)?)?;
            match view.ty(t)? {
                TypeRef::Record(fields) => lower_record_type_ref(view, fields, range, self, tys),
                TypeRef::Union(members) => {
                    let ids = view.ids(members)?;
                    with alloc = self.alloc {
                        let mut out = scratch_vec::<PTy>(ids.len());
                        for &id in ids {
                            out.push(self.ty(view, TypeId(id), tys)?);
                        }
                        let list = tys.intern_list(&out)?;
                        Ok(tys.intern(tc::PNode::Union(list))?)
                    }
                }
                TypeRef::Path(p) => {
                    let raw = view.text_at(view.path_range(p)?)?.trim();
                    let pty = match raw {
                        "i32" => tys.intern(tc::PNode::Int(IntTy::I32))?,
                        "u8" => tys.intern(tc::PNode::Uint(UintTy::U8))?,
                        "u16" => tys.intern(tc::PNode::Uint(UintTy::U16))?,
                        "bool" => tys.intern(tc::PNode::Bool)?,
                        "f32" => tys.intern(tc::PNode::Float(FloatTy::F32))?,
                        other => {
                            let key = Name::of(other);
                            if let Some(&(_, ty)) = self.aliases.iter().find(|&&(nm, _)| nm == key) {
                                ty
                            } else {
                                return Err(Refused::Form { what: "unknown test type path", range });
                            }
                        }
                    };
                    Ok(pty)
                }
                TypeRef::Ref { .. } | TypeRef::OutRef { .. } | TypeRef::Ptr { .. } | TypeRef::Tuple(..)
                | TypeRef::Array { .. } | TypeRef::Slice(..) | TypeRef::FnPtr { .. } | TypeRef::Dyn(..) | TypeRef::Impl(..)
                | TypeRef::Never | TypeRef::Infer | TypeRef::Macro(..) | TypeRef::For { .. } | TypeRef::Pat { .. }
                | TypeRef::InRegion { .. } | TypeRef::Refined { .. } | TypeRef::Error => Err(Refused::Form { what: "unsupported test type ref", range }),
            }
        }

        fn repeat_len(&mut self, view: &ZirBodyView<'_>, len: ExprId) -> Result<u64, Refused> {
            Err(Refused::Form { what: "unused repeat_len", range: view.site(view.expr_range(len)?)? })
        }

        fn const_arg(&mut self, view: &ZirBodyView<'_>, c: ConstIdx, _tys: &mut PortableTys<'_>) -> Result<PTy, Refused> {
            Err(Refused::Form { what: "unused const_arg", range: view.site(view.const_range(c)?)? })
        }

        fn note_record_field_name(&mut self, name: Name, text: &str) {
            if !self.field_names.iter().any(|(nm, _, _)| *nm == name) {
                with alloc = self.alloc {
                    let start = self.text.len();
                    self.text.push_str(text);
                    self.field_names.push((name, start, self.text.len()));
                }
            }
        }

        fn record_field_name(&self, name: Name) -> Option<&str> {
            self.field_names.iter().find(|(nm, _, _)| *nm == name)
                .map(|&(_, start, end)| &self.text.as_str()[start..end])
        }
    }

    /// Use the real parser, body lowerer and inference engine. Only the other items' heads
    /// come from the fixture, so a dropped qualifier or block marker fails the test.
    fn check_modes(src: &str, mode: blaze_zir::FnMode) -> Result<tc::Checked<'static>, &'static str> {
        struct VerifyCfg;
        impl blaze_zir::body::Cfg for VerifyCfg {
            fn atom(&mut self, _: &str, _: Option<&str>) -> blaze_zir::body::CfgAnswer {
                blaze_zir::body::CfgAnswer::Yes
            }

            fn verification_enabled(&self) -> blaze_zir::VerificationEnabled {
                blaze_zir::VerificationEnabled::Enabled
            }
        }

        let mut fx = tc::fixture::Fx::new();
        let unit = fx.unit();
        let boolean = fx.ty(tc::PNode::Bool);
        // The executable closure control must resolve Copy when it consumes x.
        let sized = fx.tr("Sized", 1, Default::default(), &[]);
        fx.lang(tc::LangItem::Sized, sized);
        let copy = fx.tr("Copy", 1, Default::default(), &[]);
        fx.lang(tc::LangItem::Copy, copy);
        fx.imp("impl Copy for bool", 0, boolean, Some((copy, &[])), &[], Default::default());
        let owner = fx.func("f", 0, &[], unit, Default::default());
        fx.set_fn_mode(owner, mode);
        let predicate = fx.func("predicate", 0, &[], boolean, Default::default());
        fx.set_fn_mode(predicate, FnMode::Spec);
        let ghost = fx.func("ghost_predicate", 0, &[], boolean, Default::default());
        use blaze_zir::SyntaxKind as K;
        let ghost_mode = verification_mode(&mut [K::GHOST_KW, K::FN_KW].into_iter()).ok_or("ghost fn mode")?;
        fx.set_fn_mode(ghost, ghost_mode);
        let lemma = fx.func("lemma", 0, &[], unit, Default::default());
        fx.set_fn_mode(lemma, FnMode::Proof);
        fx.func("runtime", 0, &[], boolean, Default::default());
        let signature = fx.list(&[boolean]);
        let pointer = fx.ty(tc::PNode::FnPtr(signature, tc::FnPtrHeader::RUST));
        fx.func("take_ptr", 0, &[pointer], unit, Default::default());
        let unit_signature = fx.list(&[unit]);
        let unit_pointer = fx.ty(tc::PNode::FnPtr(unit_signature, tc::FnPtrHeader::RUST));
        fx.func("take_unit_ptr", 0, &[unit_pointer], unit, Default::default());
        let imp = fx.imp("impl bool", 0, boolean, None, &[], Default::default());
        let method = fx.impl_fn(imp, "logical", true, &[boolean], boolean);
        fx.set_fn_mode(method, FnMode::Spec);
        let proof_method = fx.impl_fn(imp, "establish", true, &[boolean], unit);
        fx.set_fn_mode(proof_method, FnMode::Proof);
        fx.impl_fn(imp, "observe", true, &[boolean], boolean);
        fx.finish();

        let alloc = blaze_own::testing::heap().alloc();
        let lowered = success(blaze_zir::body::lower_body_with_extensions(
            src,
            blaze_surface::Edition::E2024,
            blaze_zir::Extensions::ALL_BLAZE,
            &mut VerifyCfg,
            &mut blaze_zir::body::NoModule,
            alloc,
        ));
        let view = lowered.view();
        assert!(view.diags.is_empty(), "{src}: {:?}", view.diags);
        let mut tys = PortableTys::new_in(alloc);
        let mut env = RecordTestTypes::new(alloc);
        let body = success(with alloc = alloc { to_typeck(&view, owner, &mut tys, &mut env) });
        let body = with alloc = alloc { body.copy_in() };
        assert_eq!(body.fn_mode, mode, "{src}");
        let mut cx = tc::InferCtx::new_in(alloc);
        let input = body.view(tys.view());
        let checked = match success(tc::check(&input, &fx, &mut cx, &tc::Needs::new_in(alloc), alloc)) {
            tc::Outcome::Done(checked) => checked,
            tc::Outcome::Need(_) => return Err("unexpected verification dependency"),
        };
        {
            let projection = with alloc = alloc { tc::project_exec(&input, &checked) };
            match mode {
                FnMode::Spec | FnMode::Proof => assert!(matches!(projection, Ok(None)), "{src}"),
                FnMode::Exec if checked.diags.is_empty() => {
                    let exec = success(projection).ok_or("executable owner")?;
                    let runtime = exec.body();
                    assert!(!runtime.needs_erasure(), "{src}");
                    assert_eq!(runtime.exprs.len(), exec.checked().expr_ty.len(), "{src}");
                    assert_eq!(runtime.pats.len(), exec.checked().local_ty.len(), "{src}");
                    assert_eq!(runtime.source_expr(runtime.root), input.root, "{src}");
                }
                FnMode::Exec => assert!(matches!(
                    projection,
                    Err(tc::CheckError::Malformed(tc::Malformed::ExecProjection { owner: rejected })) if rejected == owner
                ), "{src}"),
            }
        }
        Ok(checked)
    }

    #[test]
    fn byte_range_exhausts_u8_and_narrows_union() -> Result<(), &'static str> {
        let direct = check_modes(r"fn f() { match b'a' { b'\x00'..=b'\xff' => () } }", FnMode::Exec)?;
        assert!(direct.diags.is_empty(), "{:?}", direct.diags);

        let mut fx = tc::fixture::Fx::new();
        let byte = fx.u8();
        let flag = fx.ty(tc::PNode::Bool);
        let members = fx.list(&[byte, flag]);
        let union = fx.ty(tc::PNode::Union(members));
        let unit = fx.unit();
        let owner = fx.func("f", 0, &[union], unit, Default::default());
        fx.finish();

        let alloc = blaze_own::testing::heap().alloc();
        let lowered = success(blaze_zir::body::lower_body_with_extensions(
            r"fn f(x: u8 | bool) { match x { byte @ b'\x00'..=b'\xff' => (), rest => () } }",
            blaze_surface::Edition::E2024,
            blaze_zir::Extensions::ALL_BLAZE,
            &mut TestCfg,
            &mut blaze_zir::body::NoModule,
            alloc,
        ));
        let view = lowered.view();
        assert!(view.diags.is_empty(), "{:?}", view.diags);
        let mut tys = PortableTys::new_in(alloc);
        let mut env = RecordTestTypes::new(alloc);
        let mut body = success(with alloc = alloc { to_typeck(&view, owner, &mut tys, &mut env) });
        let [first, rest] = body.arms.as_slice() else { return Err("expected two match arms") };
        let (first, rest) = (first.pat, rest.pat);
        // The parser accepts either a type annotation or an @ payload. Supply only the
        // union member annotation here, keeping the parsed payload and its evidence intact.
        let Some(tc::Pat::Bind { sub: Some(_), ty, .. }) = body.value_mut().pats.get_mut(first.ix()) else {
            return Err("expected a byte binding with a range payload");
        };
        *ty = Some(success(tys.intern(tc::PNode::Uint(UintTy::U8))));
        let input = body.view(tys.view());
        let mut cx = tc::InferCtx::new_in(alloc);
        let tc::Outcome::Done(checked) = success(tc::check(&input, &fx, &mut cx, &tc::Needs::new_in(alloc), alloc)) else {
            return Err("unexpected union dependency");
        };
        assert!(checked.diags.is_empty(), "{:?}", checked.diags);
        assert_eq!(checked.union_pat_of(rest), Some(tc::UnionPat::Variant(1)));
        let residual = present(checked.local_ty.get(rest.ix()).copied());
        assert_eq!(checked.types.view().node(residual), Ok(tc::PNode::Bool));
        Ok(())
    }

    #[test]
    fn ghost_and_spec_functions_share_one_erased_mode() {
        use blaze_zir::SyntaxKind as K;
        for qualifier in [K::GHOST_KW, K::SPEC_KW] {
            let mut signature = [qualifier, K::FN_KW, K::IDENT].into_iter();
            assert_eq!(verification_mode(&mut signature), Some(FnMode::Spec));
            assert_eq!(signature.next(), Some(K::IDENT));
        }
        assert_eq!(verification_mode(&mut [K::FN_KW, K::GHOST_KW].into_iter()), None);
    }

    #[test]
    fn mode_violations_are_diagnosed_at_the_source_boundary() -> Result<(), &'static str> {
        use blaze_zir::FnMode::{Exec, Proof, Spec};
        use crate::DiagCode::{InvalidDecreases, ModeCall, ModeControl, ModeMutation, ModeRead};

        for (mode, src, want) in [
            (Exec, "fn f() { predicate(); }", ModeCall),
            (Exec, "fn f() { ghost_predicate(); }", ModeCall),
            (Exec, "fn f() { ghost let x = ghost_predicate(); let y = x; }", ModeRead),
            (Exec, "fn f() { let mut x = false; ghost { x = ghost_predicate(); } }", ModeMutation),
            (Exec, "fn f() { lemma(); }", ModeCall),
            (Exec, "fn f() { true.logical(); }", ModeCall),
            (Exec, "fn f() { true.establish(); }", ModeCall),
            (Exec, "fn f() { take_ptr(predicate); }", ModeCall),
            (Exec, "fn f() { take_unit_ptr(lemma); }", ModeCall),
            (Exec, "fn f() { ghost let (x, y) = (1, 2); let z = y; }", ModeRead),
            (Exec, "fn f() { ghost let x = runtime(); }", ModeCall),
            (Spec, "spec fn f() { runtime(); }", ModeCall),
            (Spec, "spec fn f() { lemma(); }", ModeCall),
            (Spec, "spec fn f() { true.observe(); }", ModeCall),
            (Spec, "spec fn f() { true.establish(); }", ModeCall),
            (Spec, "spec fn f() { let mut x = 1; x = 2; }", ModeMutation),
            (Spec, "spec fn f() { let mut x = 1; x += 2; }", ModeMutation),
            (Spec, "spec fn f() { let mut x = 1; let y = &mut x; }", ModeMutation),
            (Spec, "spec fn f() { proof {} }", ModeControl),
            (Spec, "spec fn f() requires ({ return; true }) {}", ModeControl),
            (Proof, "proof fn f() { runtime(); }", ModeCall),
            (Proof, "proof fn f() { true.observe(); }", ModeCall),
            (Exec, "fn f() { let mut x = 0; proof { x = 1; } }", ModeMutation),
            (Exec, "fn f() { let mut x = 0; proof { let r = &mut x; } }", ModeMutation),
            (Exec, "fn f() { let mut x = 1; let r = &mut x; proof { let p = r; *p = 2; } }", ModeMutation),
            (Exec, "fn f() { proof { return; } }", ModeControl),
            (Exec, "fn f() { ghost { return true; } }", ModeControl),
            (Exec, "fn f() requires runtime() {}", ModeCall),
            (Exec, "fn f() recommends 1 {}", tc::DiagCode::Mismatch),
            (Exec, "fn f() ensures runtime() {}", ModeCall),
            (Exec, "fn f() recommends runtime() {}", ModeCall),
            (Exec, "fn f() decreases runtime() {}", ModeCall),
            (Exec, "fn f() decreases true {}", InvalidDecreases),
            (Exec, "fn f() decreases (1, false) {}", InvalidDecreases),
        ] {
            let checked = check_modes(src, mode)?;
            assert!(checked.diags.iter().any(|d| d.code == want), "{src}: {:?}", checked.diags);
        }
        Ok(())
    }

    #[test]
    fn verification_blocks_restore_exec_and_hide_their_tail_values() -> Result<(), &'static str> {
        use blaze_zir::FnMode::{Exec, Proof, Spec};

        for (mode, src) in [
            (Proof, "proof fn f() { predicate(); lemma(); ghost { predicate(); } }"),
            (Proof, "proof fn f() { ghost_predicate(); }"),
            (Exec, "fn f() requires(ghost_predicate()) ensures(ghost_predicate()) {
                ghost let x = ghost_predicate(); ghost { ghost_predicate(); x }
            }"),
            (Proof, "proof fn f() { true.establish(); true.logical(); }"),
            (Proof, "proof fn f() { let mut x = 1; x = 2; }"),
            (Spec, "spec fn f() { predicate(); true.logical(); }"),
            (Exec, "fn f() { true.observe(); }"),
            (Exec, "fn f() { ghost let x = predicate(); proof { lemma(); x }; runtime(); ghost { x } }"),
            (Exec, "fn f() { let x = runtime(); ghost { x }; proof { x } }"),
            (Exec, "fn f() { let x = 1; ghost let y: u8 = x; let z: u8 = x; }"),
            (Exec, "fn f() requires predicate() recommends true ensures predicate() decreases (1, 2) {}"),
        ] {
            let checked = check_modes(src, mode)?;
            assert!(checked.diags.is_empty(), "{src}: {:?}", checked.diags);
        }
        Ok(())
    }

    #[test]
    fn a_ghost_annotation_cannot_choose_a_runtime_integer_type() -> Result<(), &'static str> {
        let checked = check_modes(
            "fn f() { let x = 1; ghost let y: u8 = x; }",
            blaze_zir::FnMode::Exec,
        )?;
        assert!(checked.diags.iter().any(|d| d.code == tc::DiagCode::Mismatch), "{:?}", checked.diags);
        // The first binding is x. Runtime integer fallback must still choose i32.
        let first = checked.local_ty.first().copied().ok_or("runtime binding")?;
        assert_eq!(checked.types.view().node(first), Ok(tc::PNode::Int(IntTy::I32)));
        Ok(())
    }

    #[test]
    fn verification_reads_do_not_capture_runtime_places() -> Result<(), &'static str> {
        let checked = check_modes(
            "fn f() { let x = true; let c = || { ghost { x }; proof { x }; }; }",
            blaze_zir::FnMode::Exec,
        )?;
        assert!(checked.diags.is_empty(), "{:?}", checked.diags);
        assert_eq!(checked.closures.len(), 1);
        assert_eq!(checked.captures.len(), 0);
        assert_eq!(checked.capture_places.len(), 0);
        assert_eq!(checked.capture_projs.len(), 0);

        let control = check_modes("fn f() { let x = true; let c = || x; }", blaze_zir::FnMode::Exec)?;
        assert!(control.diags.is_empty(), "{:?}", control.diags);
        assert_eq!(control.captures.len(), 1);
        Ok(())
    }

    #[test]
    fn record_spread_canonical_utf8_order_matches_explicit_record() -> Result<(), Refused> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut tys = PortableTys::new_in(alloc);
        let mut env = RecordTestTypes::new(alloc);

        // Deliberately spread fields whose UTF-8 names span both sides of `c` (`a` < `c` < `z`),
        // which previously broke when spreads pushed `""` as their sort key (zir.rs:3299).
        let a_ty = env.lower_alias_sig("type A = { z: u8 };", &mut tys)?;
        env.define_alias("A", a_ty);
        let b_ty = env.lower_alias_sig("type B = { a: bool };", &mut tys)?;
        env.define_alias("B", b_ty);

        let spread_ab_c = env.lower_alias_sig("type R1 = { ..A, ..B, c: i32 };", &mut tys)?;
        let spread_c_ba = env.lower_alias_sig("type R2 = { c: i32, ..B, ..A };", &mut tys)?;
        let explicit_abc = env.lower_alias_sig("type R3 = { a: bool, c: i32, z: u8 };", &mut tys)?;

        assert_eq!(spread_ab_c, spread_c_ba, "{{ ..A, ..B, c: i32 }} must equal {{ c: i32, ..B, ..A }}");
        assert_eq!(spread_ab_c, explicit_abc, "{{ ..A, ..B, c: i32 }} must equal explicit {{ a: bool, c: i32, z: u8 }}");

        let tv = tys.view();
        let tc::PNode::Record(schema, flist) = tv.node(spread_ab_c)? else {
            panic!("expected PNode::Record");
        };
        assert_eq!(
            tv.record_names(schema),
            Some(&[Name::of("a"), Name::of("c"), Name::of("z")][..]),
            "canonical field order must be UTF-8 sorted [a, c, z]"
        );
        let bool_ty = tys.intern(tc::PNode::Bool)?;
        let i32_ty = tys.intern(tc::PNode::Int(IntTy::I32))?;
        let u8_ty = tys.intern(tc::PNode::Uint(UintTy::U8))?;
        assert_eq!(tys.view().list(flist)?, &[bool_ty, i32_ty, u8_ty]);
        Ok(())
    }

    #[test]
    fn record_type_omission_removes_fields_and_rejects_missing_field() -> Result<(), Refused> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut tys = PortableTys::new_in(alloc);
        let mut env = RecordTestTypes::new(alloc);

        let a_ty = env.lower_alias_sig("type A = { a: i32, b: u8, x: f32 };", &mut tys)?;
        env.define_alias("A", a_ty);
        let b_ty = env.lower_alias_sig("type B = { b: u16, z: i32 };", &mut tys)?;
        env.define_alias("B", b_ty);

        let omit_b = env.lower_alias_sig("type Narrow = { ..A, -b };", &mut tys)?;
        let expect_narrow = env.lower_alias_sig("type ExpectNarrow = { a: i32, x: f32 };", &mut tys)?;
        assert_eq!(omit_b, expect_narrow);

        let composed = env.lower_alias_sig("type Composed = { ..A, ..B, -x, -b, y: bool };", &mut tys)?;
        let expect_composed = env.lower_alias_sig("type ExpectComposed = { a: i32, y: bool, z: i32 };", &mut tys)?;
        assert_eq!(composed, expect_composed);

        // Omitting a nonexistent field `-nope` must produce a clear refusal, never silently ignore typos.
        let err = env.lower_alias_sig("type Bad = { ..A, -nope };", &mut tys);
        assert!(
            matches!(err, Err(Refused::Form { what, .. }) if what.contains("omits a field that is not present")),
            "expected omission error on `-nope`, got {err:?}"
        );
        Ok(())
    }

    #[test]
    fn record_merge_and_omission_inside_structural_union_type() -> Result<(), Refused> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut tys = PortableTys::new_in(alloc);
        let mut env = RecordTestTypes::new(alloc);

        let a_ty = env.lower_alias_sig("type A = { a: i32, b: u8 };", &mut tys)?;
        env.define_alias("A", a_ty);
        let c_ty = env.lower_alias_sig("type C = { c: bool };", &mut tys)?;
        env.define_alias("C", c_ty);

        let union_ty = env
            .lower_alias_sig("type U = { ..A, -b } | { ..C, d: i32 };", &mut tys)?;
        let expect_lhs = env.lower_alias_sig("type L = { a: i32 };", &mut tys)?;
        let expect_rhs = env.lower_alias_sig("type R = { c: bool, d: i32 };", &mut tys)?;

        let tv = tys.view();
        let tc::PNode::Union(members) = tv.node(union_ty)? else {
            panic!("expected PNode::Union");
        };
        assert_eq!(tv.list(members)?, &[expect_lhs, expect_rhs]);
        Ok(())
    }
}
