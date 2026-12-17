//! A function's ground implementation and the schemas at its call boundary.
//! Owners and type handles are lookup keys only. The world supplies the same
//! transitive, instance-specialized identity used by code reflection.

#![forbid(unsafe_code)]

use core::fmt;

use blaze_ids::Hasher;
use blaze_own::{Alloc, AllocFailure};
use blaze_own::cap::BTreeSet;
use blaze_typeck::{ItemKey, List, Mutbl, PNode, PTy, PTys};

use crate::guarded::guard;
use crate::schema_hash::{MAX_TY_WALK, SchemaFacts, SchemaHashError, hash_type_schema};

pub const FN_CODE_DOMAIN: &str = "blaze.fn_code_hash.v1";

/// Ground signature and environment, in declaration and capture order respectively.
#[derive(Clone, Copy, Debug)]
pub struct FnCode<'a> {
    /// Transitive implementation specialized by closure ordinal and ground arguments.
    pub body_hash: [u8; 32],
    /// Layout size of the callable itself, including any captured state.
    pub size_bytes: u64,
    pub params: &'a [PTy],
    pub output: PTy,
    pub captures: &'a [PTy],
}

/// The world resolves the instance, measures its environment and
/// records its implementation dependencies before lending its ground types.
pub trait FnCodeFacts: SchemaFacts {
    fn fn_code(
        &self,
        owner: ItemKey,
        ordinal: Option<u32>,
        args: List,
    ) -> Result<FnCode<'_>, FnCodeHashError>;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnCodeHashError {
    NotCallable,
    RuntimeState { size_bytes: u64 },
    FunctionPointer,
    Dynamic,
    Unresolved,
    InvalidArguments,
    AmbiguousProjection,
    MissingWorld,
    MissingBody,
    InvalidSignature,
    /// The external code provider could not allocate.
    Alloc,
    /// Local dependency traversal could not grow its work set.
    Scratch(AllocFailure),
    TypeTable(blaze_typeck::CheckError),
    Schema(SchemaHashError),
}

impl FnCodeHashError {
    pub const fn what(&self) -> &'static str {
        match self {
            Self::NotCallable => "code reflection requires a concrete function item or closure",
            Self::RuntimeState { .. } => "function code hash requires a zero-sized callable. Pass captured values in the cache key",
            Self::FunctionPointer => "a fn pointer does not identify a concrete implementation",
            Self::Dynamic => "a dynamic trait object does not identify a concrete implementation",
            Self::Unresolved => "code reflection requires fully resolved generic arguments",
            Self::InvalidArguments | Self::TypeTable(_) => "malformed type or cyclic arguments in code reflection",
            Self::AmbiguousProjection => "cannot uniquely encode a trait-object projection",
            Self::MissingWorld => "world supplies no function code or signature facts",
            Self::MissingBody => "missing transitive implementation hash for function or closure",
            Self::InvalidSignature => "invalid function signature or closure environment",
            Self::Alloc | Self::Scratch(_) => "allocator refused code reflection scratch space",
            Self::Schema(err) => err.what(),
        }
    }
}

impl fmt::Display for FnCodeHashError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Self::Scratch(err) = self {
            return write!(f, "function code hash: scratch allocation: {err}");
        }
        if let Self::TypeTable(err) = self {
            return write!(f, "function code hash: invalid arguments: {err}");
        }
        if let Self::Schema(err) = self {
            return write!(f, "function code hash: {err}");
        }
        write!(f, "function code hash: {}", self.what())
    }
}

impl core::error::Error for FnCodeHashError {}

/// Extract a callable's lookup key before resolving associated functions.
pub fn callable(
    tys: PTys<'_>,
    root: PTy,
) -> Result<(ItemKey, Option<u32>, List), FnCodeHashError> {
    match tys.node(root).map_err(FnCodeHashError::TypeTable)? {
        PNode::FnDef(item, args) => Ok((item, None, args)),
        PNode::Closure { owner, ordinal, args } => Ok((owner, Some(ordinal), args)),
        PNode::FnPtr(..) => Err(FnCodeHashError::FunctionPointer),
        PNode::Dynamic(..) => Err(FnCodeHashError::Dynamic),
        PNode::Param(..) | PNode::ConstParam(..) | PNode::Infer | PNode::Error
        | PNode::Alias { .. } | PNode::Opaque(..) => Err(FnCodeHashError::Unresolved),
        PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..)
        | PNode::Str | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..)
        | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..)
        | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::Future(..)
        | PNode::Coroutine { .. } | PNode::ConstValue { .. } | PNode::ExTrait(..)
        | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => {
            Err(FnCodeHashError::NotCallable)
        }
    }
}

/// Validate the argument DAG and report nominal owners whose defining units
/// may supply implementations. Children precede parents in a portable table,
/// so popping the greatest pending index visits each distinct type once.
pub fn visit_arguments(
    args: List,
    tys: PTys<'_>,
    alloc: Alloc<'_>,
    mut owner: impl FnMut(ItemKey),
) -> Result<(), FnCodeHashError> {
    // PTys::children_of takes an infallible Extend. Preserve the first refusal.
    struct Children<F>(F, Result<(), FnCodeHashError>);
    impl<F: FnMut(PTy) -> Result<(), FnCodeHashError>> Extend<PTy> for Children<F> {
        fn extend<I: IntoIterator<Item = PTy>>(&mut self, children: I) {
            if self.1.is_ok() {
                self.1 = children.into_iter().try_for_each(&mut self.0);
            }
        }
    }

    let mut pending = guard(BTreeSet::new(), alloc);
    with alloc = alloc {
        for &arg in tys.list(args).map_err(FnCodeHashError::TypeTable)? {
            pending.0.try_insert(arg).map_err(|err| FnCodeHashError::Scratch(err.why))?;
        }
        while let Some(ty) = pending.0.pop_last() {
            let node = tys.node(ty).map_err(FnCodeHashError::TypeTable)?;
            match node {
                PNode::Adt(key, _) | PNode::FnDef(key, _)
                | PNode::Closure { owner: key, .. } | PNode::Coroutine { owner: key, .. }
                | PNode::ExTrait(key, _) | PNode::ExAuto(key) => owner(key),
                // Reflection requires a resolved argument. The instance digest
                // distinguishes projections, but does not resolve their bindings.
                PNode::ExProj { .. } => return Err(FnCodeHashError::AmbiguousProjection),
                PNode::Infer | PNode::Error | PNode::Param(_) | PNode::ConstParam(_)
                | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Foreign(_) | PNode::Future(..) => {
                    return Err(FnCodeHashError::Unresolved);
                }
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..)
                | PNode::Str | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..)
                | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..)
                | PNode::Slice(..) | PNode::Pat(..) | PNode::ConstValue { .. } | PNode::Dynamic(..)
                | PNode::FnPtr(..) => {}
            }
            let mut children = Children(
                |child: PTy| {
                    if child >= ty {
                        return Err(FnCodeHashError::InvalidArguments);
                    }
                    with alloc = alloc {
                        pending.0.try_insert(child).map_err(|err| FnCodeHashError::Scratch(err.why))?;
                    }
                    Ok(())
                },
                Ok(()),
            );
            tys.children_of(node, &mut children).map_err(FnCodeHashError::TypeTable)?;
            children.1?;
        }
    }
    Ok(())
}

/// Borrowed inputs such as the cache's &K describe a calling convention.
/// Frame each reference and hash the persisted schema of the referent.
fn signature_type(
    h: &mut Hasher,
    facts: &impl FnCodeFacts,
    tys: PTys<'_>,
    mut ty: PTy,
    alloc: Alloc<'_>,
) -> Result<(), FnCodeHashError> {
    let mut remaining = MAX_TY_WALK;
    while let Some(&PNode::Ref(kind, inner)) = tys.get(ty) {
        if inner >= ty || remaining == 0 {
            return Err(FnCodeHashError::InvalidSignature);
        }
        remaining -= 1;
        h.update(&[match kind {
            Mutbl::Not => 1,
            Mutbl::Mut => 2,
        }]);
        ty = inner;
    }
    h.update(&[0]);
    h.update(&hash_type_schema(facts, tys, ty, alloc).map_err(FnCodeHashError::Schema)?);
    Ok(())
}

/// Hash the callable kind, transitive instance, ordered parameters, return
/// schema and ordered environment. Counts delimit variable-arity groups.
pub fn hash_fn_code(
    facts: &impl FnCodeFacts,
    tys: PTys<'_>,
    root: PTy,
    alloc: Alloc<'_>,
) -> Result<[u8; 32], FnCodeHashError> {
    let (owner, ordinal, args) = callable(tys, root)?;
    visit_arguments(args, tys, alloc, |_| {})?;
    let code = facts.fn_code(owner, ordinal, args)?;
    if code.size_bytes != 0 {
        return Err(FnCodeHashError::RuntimeState { size_bytes: code.size_bytes });
    }
    if code.body_hash == [0; 32] {
        return Err(FnCodeHashError::MissingBody);
    }
    if ordinal.is_none() && !code.captures.is_empty() {
        return Err(FnCodeHashError::InvalidSignature);
    }
    let mut h = Hasher::new(FN_CODE_DOMAIN);
    h.update(&[u8::from(ordinal.is_some())]);
    h.update(&code.body_hash);
    for group in [code.params, core::slice::from_ref(&code.output), code.captures] {
        let count = u32::try_from(group.len()).map_err(|_| FnCodeHashError::InvalidSignature)?;
        h.update(&count.to_le_bytes());
        for &ty in group {
            signature_type(&mut h, facts, tys, ty, alloc)?;
        }
    }
    Ok(h.finish().0)
}

#[cfg(test)]
mod tests {
    use blaze_typeck::{FnPtrHeader, UintTy};

    use super::{
        FnCode, FnCodeFacts, FnCodeHashError, ItemKey, List, Mutbl, PNode, PTy, PTys,
        SchemaFacts, SchemaHashError, hash_fn_code,
    };
    use crate::schema_hash::{AdtSchemaInfo, FieldSchemaInfo, VariantSchemaInfo};

    const OWNER: ItemKey = ItemKey(7);
    const U32: PTy = PTy(0);
    const BOOL: PTy = PTy(1);
    const ITEM: PTy = PTy(2);
    const CLOSURE: PTy = PTy(3);
    const NODES: &[PNode] = &[
        PNode::Uint(UintTy::U32),
        PNode::Bool,
        PNode::FnDef(OWNER, List::EMPTY),
        PNode::Closure { owner: OWNER, ordinal: 0, args: List::EMPTY },
        PNode::Ref(Mutbl::Not, U32),
        PNode::Ref(Mutbl::Mut, U32),
        PNode::Tuple(List::EMPTY),
        PNode::Tuple(List { start: 0, len: 1 }),
    ];
    const CODE: FnCode<'static> = FnCode {
        body_hash: [1; 32],
        size_bytes: 0,
        params: &[U32],
        output: BOOL,
        captures: &[],
    };
    const NO_ADT: SchemaHashError = SchemaHashError::FactsFailed { what: "mock has no ADTs" };

    struct Mock(FnCode<'static>);

    impl FnCodeFacts for Mock {
        fn fn_code(
            &self,
            owner: ItemKey,
            ordinal: Option<u32>,
            args: List,
        ) -> Result<FnCode<'_>, FnCodeHashError> {
            assert_eq!(owner, OWNER);
            assert!(matches!(ordinal, None | Some(0)));
            assert_eq!(args, List::EMPTY);
            Ok(self.0)
        }
    }

    impl SchemaFacts for Mock {
        fn adt_info(&self, _: ItemKey, _: &[PTy]) -> Result<AdtSchemaInfo, SchemaHashError> {
            Err(NO_ADT)
        }

        fn item_path(&self, _: ItemKey, _: &mut dyn FnMut(&str)) -> Result<(), SchemaHashError> {
            Err(NO_ADT)
        }

        fn variant_info(
            &self, _: ItemKey, _: &[PTy], _: u32,
        ) -> Result<VariantSchemaInfo, SchemaHashError> {
            Err(NO_ADT)
        }

        fn field_info(
            &self, _: ItemKey, _: &[PTy], _: u32, _: u32,
        ) -> Result<FieldSchemaInfo, SchemaHashError> {
            Err(NO_ADT)
        }
    }

    #[test]
    fn commits_to_implementation_and_ground_call_boundary() {
        let heap = blaze_own::testing::heap();
        let tys = PTys::flat(NODES, &[PTy(6)]);
        let hash = |root, code| match hash_fn_code(&Mock(code), tys, root, heap.alloc()) {
            Ok(digest) => digest,
            Err(err) => panic!("hashing fixture failed: {err:?}"),
        };
        let initial = hash(ITEM, CODE);
        assert_eq!(initial, hash(ITEM, CODE));
        // An unrelated type and a different interning order must not enter the digest.
        let reordered = [PNode::Char, PNode::Bool, PNode::Uint(UintTy::U32), NODES[2]];
        let moved = Mock(FnCode { params: &[PTy(2)], ..CODE });
        assert_eq!(
            Ok(initial),
            hash_fn_code(&moved, PTys::flat(&reordered, &[]), PTy(3), heap.alloc()),
        );
        assert_ne!(initial, hash(CLOSURE, CODE));
        assert_ne!(initial, hash(ITEM, FnCode { body_hash: [2; 32], ..CODE }));
        assert_ne!(initial, hash(ITEM, FnCode { output: U32, ..CODE }));
        assert_ne!(initial, hash(ITEM, FnCode { params: &[BOOL], ..CODE }));
        let borrowed = hash(ITEM, FnCode { params: &[PTy(4)], ..CODE });
        assert_ne!(initial, borrowed);
        assert_ne!(borrowed, hash(ITEM, FnCode { params: &[PTy(5)], ..CODE }));
        // Distinct zero-sized environments: one captures (), one captures ((),).
        let unit = hash(CLOSURE, FnCode { captures: &[PTy(6)], ..CODE });
        assert_ne!(unit, hash(CLOSURE, FnCode { captures: &[PTy(7)], ..CODE }));
        assert_ne!(unit, hash(CLOSURE, CODE));
    }

    #[test]
    fn refuses_non_items_and_unresolved_nested_arguments_before_asking_world() {
        let heap = blaze_own::testing::heap();
        let one = List { start: 0, len: 1 };
        let nodes = [
            PNode::Uint(UintTy::U32),
            PNode::Adt(OWNER, List::EMPTY),
            PNode::Param(0),
            PNode::Ref(Mutbl::Not, PTy(2)),
            PNode::FnDef(OWNER, one),
            PNode::FnPtr(List { start: 1, len: 1 }, FnPtrHeader::RUST),
            PNode::ExTrait(OWNER, List::EMPTY),
            PNode::Dynamic(List { start: 2, len: 1 }),
        ];
        let tys = PTys::flat(&nodes, &[PTy(3), U32, PTy(6)]);
        for (ty, refusal) in [
            (U32, FnCodeHashError::NotCallable),
            (PTy(1), FnCodeHashError::NotCallable),
            (PTy(2), FnCodeHashError::Unresolved),
            (PTy(3), FnCodeHashError::NotCallable),
            (PTy(4), FnCodeHashError::Unresolved),
            (PTy(5), FnCodeHashError::FunctionPointer),
            (PTy(7), FnCodeHashError::Dynamic),
        ] {
            assert_eq!(hash_fn_code(&Mock(CODE), tys, ty, heap.alloc()), Err(refusal));
        }
    }

    #[test]
    fn refuses_missing_implementation_and_preserves_schema_failures() {
        let heap = blaze_own::testing::heap();
        let tys = PTys::flat(NODES, &[PTy(6)]);
        let captured = Mock(FnCode { size_bytes: 4, captures: &[U32], ..CODE });
        assert_eq!(
            hash_fn_code(&captured, tys, CLOSURE, heap.alloc()),
            Err(FnCodeHashError::RuntimeState { size_bytes: 4 }),
        );
        let missing = Mock(FnCode { body_hash: [0; 32], ..CODE });
        assert_eq!(
            hash_fn_code(&missing, tys, ITEM, heap.alloc()),
            Err(FnCodeHashError::MissingBody),
        );
        let nodes = [PNode::Adt(OWNER, List::EMPTY), PNode::Bool, NODES[2]];
        assert_eq!(
            hash_fn_code(&Mock(CODE), PTys::flat(&nodes, &[]), ITEM, heap.alloc()),
            Err(FnCodeHashError::Schema(NO_ADT)),
        );
    }
}
