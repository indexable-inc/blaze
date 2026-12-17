//! The struct, enum or union a builtin derive is of, read from the item's tokens: its name,
//! generic parameters, `where` predicates, variants and fields, and the `T::Assoc` path types of
//! its field types, each as indices into the item's stream. Nothing is copied: the derive
//! writer copies the tokens it names.
//!
//! Every element is the parser's (extent.rs [`crate::extent::item`], one parse of the item):
//! a field, variant, parameter or predicate ends where the grammar ends it, never at a comma
//! counted outside `<..>`, so `T = HashMap<K, V>`, `f: u8 = g::<A, B>()` and `A = 1 << 2` are
//! each one element. Malformed input is a typed refusal ([`NotAnAdt::Syntax`]) naming the
//! element, never a silent cut.

use core::{mem::size_of, ops::Range};

use blaze_own::Alloc;
use blaze_own::cap::Vec;
use crate::guarded::{Guarded, guard};
use parser::SyntaxKind;

use crate::{
    extent::{ExtentError, Tree},
    limit::OUTPUT_BYTES,
    tokens::{Delim, Raw, Spacing, TokenKind, TokenStream},
};

/// What a derive is of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum AdtKind {
    Struct,
    /// `default_variant` is the first variant marked `#[default]`, by index.
    Enum {
        default_variant: Option<usize>,
    },
    Union,
}

/// How a struct's or a variant's fields are written.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum FieldsKind {
    Record,
    Tuple,
    Unit,
}

/// One field: its name token (a record field's) and its position in its variant, and the
/// tokens of its type.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Field {
    pub(crate) name: Option<usize>,
    pub(crate) index: usize,
    pub(crate) ty: Range<usize>,
    /// The field declares a default value (`a: u8 = 1`, RFC 3681): `derive(Default)` takes it.
    pub(crate) defaulted: bool,
}

/// A struct's fields or an enum's variant: `fields` indexes [`Adt::fields`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Variant {
    /// The variant's name token; the type's for a struct.
    pub(crate) name: usize,
    pub(crate) kind: FieldsKind,
    pub(crate) fields: Range<usize>,
}

impl Variant {
    pub(crate) fn is_empty(&self) -> bool {
        self.fields.is_empty()
    }
}

/// What a generic parameter is.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum ParamKind {
    Lifetime,
    /// A type parameter and its bounds, if it writes any.
    Type {
        bounds: Option<Range<usize>>,
    },
    /// A const parameter and its type.
    Const {
        ty: Range<usize>,
    },
}

/// One generic parameter: its declaration without attributes (a lifetime's with its bounds),
/// its name (a lifetime's `'` and name, two tokens) and its kind.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Param {
    pub(crate) decl: Range<usize>,
    pub(crate) name: Range<usize>,
    pub(crate) kind: ParamKind,
}

/// The item a derive is of, by token indices of its stream.
pub(crate) struct Adt<'a> {
    pub(crate) name: usize,
    pub(crate) kind: AdtKind,
    /// One for a struct, none for a union.
    variants: Guarded<'a, Vec<Variant>>,
    /// The fields of every variant, a variant's together; a union's.
    fields: Guarded<'a, Vec<Field>>,
    params: Guarded<'a, Vec<Param>>,
    /// Each `where` predicate, without its comma.
    predicates: Guarded<'a, Vec<Range<usize>>>,
    /// Each path type of a field's type with two segments or more whose first is a type
    /// parameter (`T::Assoc`, `T::A::B`): what rustc's derives bound by the trait too
    /// (rustc_builtin_macros `find_type_parameters`), in preorder.
    assoc: Guarded<'a, Vec<Range<usize>>>,
    /// `#[repr(packed)]` (`packed(N)` too), `#[repr(wire)]` (`wire(vN)` too), or `#[blaze::bits]`:
    /// the fields may have no natural alignment of their own, so derives copy them out instead of
    /// taking references.
    pub(crate) packed: bool,
    /// `#[blaze::immovable]`: address-stable immovable ADT (never `Copy`).
    pub(crate) immovable: bool,
    /// `#[blaze::linear]` or `#[blaze::must_handle]`: linear/must-handle obligation (never `Copy`).
    pub(crate) linear_or_must_handle: bool,
}

impl Adt<'_> {
    pub(crate) fn variants(&self) -> &[Variant] {
        &self.variants.0
    }

    pub(crate) fn fields(&self) -> &[Field] {
        &self.fields.0
    }

    pub(crate) fn params(&self) -> &[Param] {
        &self.params.0
    }

    pub(crate) fn predicates(&self) -> &[Range<usize>] {
        &self.predicates.0
    }

    pub(crate) fn assoc(&self) -> &[Range<usize>] {
        &self.assoc.0
    }

    pub(crate) fn is_enum(&self) -> bool {
        matches!(self.kind, AdtKind::Enum { .. })
    }

    pub(crate) fn packed_struct(&self) -> bool {
        self.packed && self.kind == AdtKind::Struct
    }

    pub(crate) fn is_empty_enum(&self) -> bool {
        self.is_enum() && self.variants().is_empty()
    }
}

/// Why the item is not one a derive can be of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum NotAnAdt {
    /// The item is not a struct, an enum or a union.
    WrongKind,
    /// The item, or a variant of it, has no name.
    NoName,
    /// A field, variant or parameter the parser took has a part missing.
    Malformed,
    /// The item does not parse: the element and token it stops at.
    Syntax(ExtentError),
}

impl NotAnAdt {
    pub(crate) fn message(self) -> &'static str {
        match self {
            NotAnAdt::WrongKind => "expected struct, enum or union",
            NotAnAdt::NoName => "missing name",
            NotAnAdt::Malformed => "the item does not read as a struct, an enum or a union",
            NotAnAdt::Syntax(error) => error.what.refused(),
        }
    }
}

/// Reads the derive's item, `stream`, in `alloc`.
pub(crate) fn read<'a>(stream: &TokenStream<'_>, alloc: Alloc<'a>) -> Result<Adt<'a>, NotAnAdt> {
    with alloc = alloc {
        read_in(stream)
    }
}

fn read_in<'a>(stream: &TokenStream<'_>) -> Result<Adt<'a>, NotAnAdt> using alloc: Alloc<'a> {
    let tree = crate::extent::item(stream, alloc).map_err(NotAnAdt::Syntax)?;
    let r = Reader { stream, tree: &tree };
    let root = 0;
    let root_kind = tree.kind(root);
    let kind = if root_kind == SyntaxKind::STRUCT {
        AdtKind::Struct
    } else if root_kind == SyntaxKind::ENUM {
        AdtKind::Enum { default_variant: None }
    } else if root_kind == SyntaxKind::UNION {
        AdtKind::Union
    } else {
        return Err(NotAnAdt::WrongKind);
    };
    let name = tree.token(tree.child(root, SyntaxKind::NAME).ok_or(NotAnAdt::NoName)?);
    let mut packed = false;
    let mut immovable = false;
    let mut linear_or_must_handle = false;
    let mut predicate_cap = 0usize;
    for child in tree.children(root) {
        if tree.kind(child) == SyntaxKind::ATTR {
            packed |= r.is_packed(child);
            immovable |= r.is_blaze_attr(child, "immovable");
            linear_or_must_handle |= r.is_blaze_attr(child, "linear") || r.is_blaze_attr(child, "must_handle");
        } else if tree.kind(child) == SyntaxKind::WHERE_CLAUSE {
            predicate_cap += tree.children(child).filter(|&c| tree.kind(c) == SyntaxKind::WHERE_PRED).count();
        }
    }
    let param_cap = tree
        .child(root, SyntaxKind::GENERIC_PARAM_LIST)
        .map_or(0, |list| {
            tree.children(list)
                .filter(|&c| matches!(tree.kind(c), SyntaxKind::LIFETIME_PARAM | SyntaxKind::TYPE_PARAM | SyntaxKind::CONST_PARAM))
                .count()
        });
    let (variant_cap, field_cap) = match kind {
        AdtKind::Struct => (1, r.count_fields(root)),
        AdtKind::Union => (0, r.count_fields(root)),
        AdtKind::Enum { .. } => {
            let list = tree.child(root, SyntaxKind::VARIANT_LIST).ok_or(NotAnAdt::Malformed)?;
            let mut vcap = 0usize;
            let mut fcap = 0usize;
            for variant in tree.children(list).filter(|&c| tree.kind(c) == SyntaxKind::VARIANT) {
                vcap += 1;
                fcap += r.count_fields(variant);
            }
            (vcap, fcap)
        }
    };
    let mut adt = Adt {
        name,
        kind,
        variants: guard(Vec::with_capacity(variant_cap.min(OUTPUT_BYTES / size_of::<Variant>())), alloc),
        fields: guard(Vec::with_capacity(field_cap.min(OUTPUT_BYTES / size_of::<Field>())), alloc),
        params: guard(Vec::with_capacity(param_cap.min(OUTPUT_BYTES / size_of::<Param>())), alloc),
        predicates: guard(Vec::with_capacity(predicate_cap.min(OUTPUT_BYTES / size_of::<Range<usize>>())), alloc),
        assoc: guard(Vec::new(), alloc),
        packed,
        immovable,
        linear_or_must_handle,
    };
    if let Some(list) = tree.child(root, SyntaxKind::GENERIC_PARAM_LIST) {
        for param in tree.children(list) {
            if let Some(param) = r.param(param)? {
                adt.params.0.push(param);
            }
        }
    }
    for clause in tree.children(root).filter(|&c| tree.kind(c) == SyntaxKind::WHERE_CLAUSE) {
        for predicate in tree.children(clause).filter(|&c| tree.kind(c) == SyntaxKind::WHERE_PRED) {
            adt.predicates.0.push(tree.range(predicate));
        }
    }
    match &mut adt.kind {
        AdtKind::Struct => {
            let fields = r.fields(root, &mut adt.fields.0, &adt.params.0, &mut adt.assoc.0)?;
            adt.variants.0.push(Variant { name, kind: fields, fields: 0..adt.fields.0.len() });
        }
        AdtKind::Union => {
            r.fields(root, &mut adt.fields.0, &adt.params.0, &mut adt.assoc.0)?;
        }
        AdtKind::Enum { default_variant } => {
            let list = tree.child(root, SyntaxKind::VARIANT_LIST).ok_or(NotAnAdt::Malformed)?;
            for variant in tree.children(list).filter(|&c| tree.kind(c) == SyntaxKind::VARIANT) {
                let name = tree.token(tree.child(variant, SyntaxKind::NAME).ok_or(NotAnAdt::NoName)?);
                let start = adt.fields.0.len();
                let fields = r.fields(variant, &mut adt.fields.0, &adt.params.0, &mut adt.assoc.0)?;
                if default_variant.is_none() && r.is_default(variant) {
                    *default_variant = Some(adt.variants.0.len());
                }
                adt.variants.0.push(Variant { name, kind: fields, fields: start..adt.fields.0.len() });
            }
        }
    }
    Ok(adt)
}

struct Reader<'s, 't> {
    stream: &'s TokenStream<'s>,
    tree: &'s Tree<'t>,
}

impl Reader<'_, '_> {
    /// The keyword or plain name `word` at `at` (not `r#word`).
    fn word(&self, at: usize, word: &str) -> bool {
        matches!(self.stream.tokens().get(at).map(|t| t.kind), Some(TokenKind::Ident { raw: Raw::No, .. }))
            && self.stream.text_at(at) == word
    }

    /// The node's first child node (not token) that is none of `not`: a field's or a const
    /// parameter's type.
    fn other_child(&self, node: usize, not: &[SyntaxKind]) -> Option<usize> {
        let t = self.tree;
        t.children(node).find(|&c| !t.is_token(c) && !not.contains(&t.kind(c)))
    }

    /// The fields of `owner` (the item, or a variant): its record or tuple field list, or none;
    /// each field type's path types bounded as rustc's derives bound them to `assoc`
    /// ([`Reader::assoc_types`]), `params` read already.
    fn fields(
        &self,
        owner: usize,
        fields: &mut Vec<Field>,
        params: &[Param],
        assoc: &mut Vec<Range<usize>>,
    ) -> Result<FieldsKind, NotAnAdt> using alloc: Alloc<'_> {
        let t = self.tree;
        let (list, kind) = match (t.child(owner, SyntaxKind::RECORD_FIELD_LIST), t.child(owner, SyntaxKind::TUPLE_FIELD_LIST)) {
            (Some(list), _) => (list, FieldsKind::Record),
            (None, Some(list)) => (list, FieldsKind::Tuple),
            (None, None) => return Ok(FieldsKind::Unit),
        };
        let first = fields.len();
        for field in t.children(list).filter(|&c| matches!(t.kind(c), SyntaxKind::RECORD_FIELD | SyntaxKind::TUPLE_FIELD)) {
            let name = match kind {
                FieldsKind::Record => Some(t.token(t.child(field, SyntaxKind::NAME).ok_or(NotAnAdt::NoName)?)),
                FieldsKind::Tuple | FieldsKind::Unit => None,
            };
            let ty = self
                .other_child(field, &[SyntaxKind::ATTR, SyntaxKind::VISIBILITY, SyntaxKind::MUT_RESTRICTION, SyntaxKind::NAME, SyntaxKind::CONST_ARG])
                .ok_or(NotAnAdt::Malformed)?;
            let defaulted = t.child(field, SyntaxKind::CONST_ARG).is_some();
            fields.push(Field { name, index: fields.len() - first, ty: t.range(ty), defaulted });
            self.assoc_types(ty, params, assoc);
        }
        Ok(kind)
    }

    /// One child of a generic parameter list: a parameter, or `None` for its `<`, `>` and
    /// commas.
    fn param(&self, node: usize) -> Result<Option<Param>, NotAnAdt> {
        let t = self.tree;
        let kind = t.kind(node);
        if !matches!(kind, SyntaxKind::LIFETIME_PARAM | SyntaxKind::TYPE_PARAM | SyntaxKind::CONST_PARAM) {
            return Ok(None);
        }
        let decl_start = t.children(node).find(|&c| t.kind(c) != SyntaxKind::ATTR).ok_or(NotAnAdt::Malformed)?;
        let decl = t.range(decl_start).start..t.range(node).end;
        let named = |child: SyntaxKind| t.child(node, child).map(|c| t.range(c)).ok_or(NotAnAdt::Malformed);
        let param = if kind == SyntaxKind::LIFETIME_PARAM {
            Param { decl, name: named(SyntaxKind::LIFETIME)?, kind: ParamKind::Lifetime }
        } else if kind == SyntaxKind::TYPE_PARAM {
            let bounds = t.child(node, SyntaxKind::TYPE_BOUND_LIST).map(|c| t.range(c)).filter(|r| !r.is_empty());
            Param { decl, name: named(SyntaxKind::NAME)?, kind: ParamKind::Type { bounds } }
        } else {
            let ty = self.other_child(node, &[SyntaxKind::ATTR, SyntaxKind::NAME, SyntaxKind::CONST_ARG]).ok_or(NotAnAdt::Malformed)?;
            Param { decl, name: named(SyntaxKind::NAME)?, kind: ParamKind::Const { ty: t.range(ty) } }
        };
        Ok(Some(param))
    }

    /// The inside of the attribute node `attr` (`#[inside]`), as tokens: its meta node,
    /// without the invisible groups that are all of it (`#[$attr]` of a `$attr:meta`
    /// fragment); empty when the attribute holds no meta.
    fn attr_inside(&self, attr: usize) -> Range<usize> {
        crate::extent::meta_of(self.stream, self.tree, attr)
    }

    /// `#[default]` among the variant's attributes.
    fn is_default(&self, variant: usize) -> bool {
        let t = self.tree;
        t.children(variant).filter(|&c| t.kind(c) == SyntaxKind::ATTR).any(|attr| {
            let inside = self.attr_inside(attr);
            inside.len() == 1 && self.word(inside.start, "default")
        })
    }

    /// Counts the fields of `owner` without allocating, so `fields` is pre-sized once on the bump
    /// arena instead of doubling interleaved with `variants` and `assoc`.
    fn count_fields(&self, owner: usize) -> usize {
        let t = self.tree;
        let list = t.child(owner, SyntaxKind::RECORD_FIELD_LIST).or_else(|| t.child(owner, SyntaxKind::TUPLE_FIELD_LIST));
        match list {
            Some(list) => t.children(list).filter(|&c| matches!(t.kind(c), SyntaxKind::RECORD_FIELD | SyntaxKind::TUPLE_FIELD)).count(),
            None => 0,
        }
    }

    /// `repr(.. packed ..)`, `repr(.. wire ..)`, or `blaze::bits`, the attribute node `attr`.
    fn is_packed(&self, attr: usize) -> bool {
        let inside = self.attr_inside(attr);
        let at = inside.start;
        if inside.len() >= 3
            && self.word(at, "repr")
            && matches!(self.stream.tokens().get(at + 1).map(|t| t.kind), Some(TokenKind::Open(Delim::Paren)))
        {
            return (at + 2..inside.end).any(|it| self.word(it, "packed") || self.word(it, "wire"));
        }
        self.is_blaze_attr(attr, "bits")
    }

    /// `blaze::<name>` or `::blaze::<name>`, strictly bounded within the attribute node `attr`.
    fn is_blaze_attr(&self, attr: usize, name: &str) -> bool {
        let inside = self.attr_inside(attr);
        let mut at = inside.start;
        let tokens = self.stream.tokens();
        let is_sep = |pos: usize| {
            pos + 1 < inside.end
                && matches!(tokens.get(pos).map(|t| t.kind), Some(TokenKind::Punct { char: ':', spacing: Spacing::Joint }))
                && matches!(tokens.get(pos + 1).map(|t| t.kind), Some(TokenKind::Punct { char: ':', .. }))
        };
        if is_sep(at) {
            at += 2;
        }
        at + 3 < inside.end && self.word(at, "blaze") && is_sep(at + 1) && self.word(at + 3, name)
    }

    /// Each path type of the fields' types that rustc's `find_type_parameters` bounds (its
    /// `visit_ty`): two segments or more, the first a type parameter's name written alone (not
    /// `::T`, not `<T as Tr>`), not a trait of a bound and not the trait of a qualified path.
    fn assoc_types(&self, ty: usize, params: &[Param], assoc: &mut Vec<Range<usize>>) using alloc: Alloc<'_> {
        let t = self.tree;
        let is_type_param = |at: usize| {
            params.iter().any(|p| {
                matches!(p.kind, ParamKind::Type { .. })
                    && blaze_unicode::eq_canonical(self.stream.text_at(p.name.start), self.stream.text_at(at))
            })
        };
        if !params.iter().any(|p| matches!(p.kind, ParamKind::Type { .. })) {
            return;
        }
        for node in core::iter::once(ty).chain(t.descendants(ty)) {
            if t.kind(node) != SyntaxKind::PATH_TYPE || self.trait_position(node) {
                continue;
            }
            let Some(mut path) = t.child(node, SyntaxKind::PATH) else { continue };
            let mut qualified = false;
            while let Some(qualifier) = t.child(path, SyntaxKind::PATH) {
                path = qualifier;
                qualified = true;
            }
            let first = t.child(path, SyntaxKind::PATH_SEGMENT).and_then(|segment| t.children(segment).next());
            let named = first.map_or(false, |f| t.kind(f) == SyntaxKind::NAME_REF && is_type_param(t.token(f)));
            if qualified && named {
                assoc.push(t.range(node));
            }
        }
    }

    /// Whether the path type `node` stands where a trait does: a bound's, or after `as` in a
    /// qualified path's `<T as Tr>`.
    fn trait_position(&self, node: usize) -> bool {
        let t = self.tree;
        let Some(parent) = t.parent(node) else { return false };
        t.kind(parent) == SyntaxKind::TYPE_BOUND
            || (t.kind(parent) == SyntaxKind::PATH_SEGMENT
                && t.children(parent).take_while(|&c| c != node).any(|c| t.kind(c) == SyntaxKind::AS_KW))
    }
}
