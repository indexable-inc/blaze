//! `harness-native-flecs`: `harness-native`'s relational ECS API backed natively by Blaze's `blaze-ecs`.
//!
//! Zero external C Flecs (`flecs.c` / `hyperion-ecs-sys`) and zero `.flecs` script parsing:
//! entities, archetypes, `ChildOf`/`IsA` prefab hierarchies, queries, phased systems, observers,
//! recipe-driven JSON reflection, mutable world tokens, and native Rust reactive templates run
//! directly on `crates/blaze-ecs/`.
#![feature(thread_local)]

mod checked;
pub(crate) mod engine;
mod entity;
pub mod host;
pub mod migrate;
mod query;
mod reflect;
mod script;
mod string;
mod system;
mod world;

pub use checked::{FlecsError, checked, clear_error, take_error};
pub use entity::{Entity, EntityPath, EntityView};
pub use harness_native_flecs_derive::{Component, Layout};
pub use query::{Query, QueryBuilder, QueryTuple, Term};
pub use reflect::{HOST_OWNED, MemberError, ReflectError};
pub use script::{Prop, PropDef, PropKind, PropValues, SetPropsError, TemplateApplyFn};
pub use string::ScriptString;
pub use system::{Event, ObserverBuilder, Phase, SystemBuilder, TableIter};
pub use world::{ComponentView, World, WorldRef};

use crate::engine::{ResolvedId, WorldCore};
use blaze_ecs::Entity as EcsEntity;
use ::core::marker::PhantomData;
use hyperion_api_layouts::ApiComponent;
use hyperion_layout::layout::Layout as LayoutTrait;

#[doc(hidden)]
pub mod __private {
    pub use crate::migrate::{Golden, GoldenField};
    pub use hyperion_api_layouts::ApiComponent;
    pub use hyperion_layout::layout::{EnumKind, Field, Form, Layout, Prim, Proof, Recipe, Variant, raw_name, serialize};
    pub use inventory;

    pub fn layout_proof<T: Layout>() -> Option<Proof<T>> {
        // SAFETY: ScriptString's Str recipe describes the whole value. Reflection
        // reads and replaces it as ScriptString, preserving ownership and validity.
        let string = unsafe { Proof::<crate::ScriptString>::new() };
        string.prove::<T>()
    }
}

pub mod prelude {
    pub use crate::flecs;
    pub use crate::{
        Component, ComponentId, Entity, EntityView, Get, IntoId, Layout, Phase, Prop, PropDef, PropKind,
        PropValues, Query, QueryBuilder, ScriptString, TableIter, TemplateApplyFn, VarValue, World, WorldRef,
    };
}

/// Run a callback on a borrowed component (`get::<&T>` or `get::<&mut T>`).
pub trait Get<R> {
    fn try_get<Q: Access>(self, f: impl FnOnce(Q::Out<'_>) -> R) -> Option<R>;
    fn get<Q: Access>(self, f: impl FnOnce(Q::Out<'_>) -> R) -> R;
}

/// Ties a builder or query to its world's borrow and its query type.
pub(crate) type Marker<'a, Q> = PhantomData<(&'a (), fn() -> Q)>;

/// Any type that can be stored as a reflected scene variable (`define_const` / `define_mut_var` / `var`).
pub trait VarValue: LayoutTrait + Clone + 'static {}

impl<T: LayoutTrait + Clone + 'static> VarValue for T {}

/// A component type registered in a world: world name, layout recipe, `Default`, and `Clone`.
pub trait ComponentId: ApiComponent + Default + Clone + 'static {
    /// Component token resolved lazily against the world it is used on.
    #[must_use]
    fn id() -> Comp<Self> {
        Comp(PhantomData)
    }
}

impl<T: ApiComponent + Default + Clone + 'static> ComponentId for T {}

/// [`ComponentId::id`]: component `T`, resolved against a [`World`] when passed to [`IntoId`].
pub struct Comp<T>(PhantomData<fn() -> T>);

impl<T> Clone for Comp<T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for Comp<T> {}

/// Something that resolves to an entity, component, builtin, or `(rel, target)` pair inside a world.
pub trait IntoId: Copy {
    fn into_id(self, core: &mut WorldCore) -> ResolvedId;
}

impl IntoId for u64 {
    fn into_id(self, core: &mut WorldCore) -> ResolvedId {
        core.resolve_entity_id(EcsEntity::from_raw(self))
    }
}

impl<T: ComponentId> IntoId for Comp<T> {
    fn into_id(self, core: &mut WorldCore) -> ResolvedId {
        match core.resolve_comp::<T>() {
            Some(idx) => {
                let c = &core.comps[idx];
                ResolvedId::Component { cid: c.cid, entity: c.entity }
            }
            None => ResolvedId::Null,
        }
    }
}

impl<A: IntoId, B: IntoId> IntoId for (A, B) {
    fn into_id(self, core: &mut WorldCore) -> ResolvedId {
        let Some(r) = self.0.into_id(core).as_entity() else {
            return ResolvedId::Null;
        };
        let Some(t) = self.1.into_id(core).as_entity() else {
            return ResolvedId::Null;
        };
        ResolvedId::Pair(r, t)
    }
}

/// Built-in Flecs 4.2 relationship/trait identifiers mapped directly to `blaze_ecs::Builtins`.
pub mod flecs {
    use super::Builtin;

    /// Wildcard `*` id for matching any pair relationship or target.
    pub struct Wildcard;
    impl Wildcard {
        pub const ID: Builtin = Builtin::Wildcard;
    }

    /// Preserve explicit/insertion child order on a parent entity.
    pub struct OrderedChildren;
    impl OrderedChildren {
        pub const ID: Builtin = Builtin::OrderedChildren;
    }

    /// Parent-child hierarchy relationship (`ChildOf`).
    pub struct ChildOf;
    impl ChildOf {
        pub const ID: Builtin = Builtin::ChildOf;
    }

    /// Prefab inheritance relationship (`IsA`).
    pub struct IsA;
    impl IsA {
        pub const ID: Builtin = Builtin::IsA;
    }

    /// Tag marking a prefab entity (excluded from default queries).
    pub struct Prefab;
    impl Prefab {
        pub const ID: Builtin = Builtin::Prefab;
    }

    /// Tag marking a module scope entity (`flecs::core::Module`).
    pub struct Module;
    impl Module {
        pub const ID: Builtin = Builtin::Module;
    }

    /// Cleanup policy for `on_delete` / `on_delete_target`.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Cleanup {
        Remove,
        Delete,
        Panic,
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum TraitKind {
        Exclusive,
        Symmetric,
        Transitive,
        Reflexive,
        Acyclic,
        Traversable,
        PairIsTag,
        Relationship,
        Target,
        Trait,
        Final,
        Singleton,
        Inherit,
        DontInherit,
        Copy,
        Sparse,
        DontFragment,
        CanToggle,
        Inheritable,
    }

    /// Marker trait for [`ComponentView::add_trait`](crate::ComponentView::add_trait).
    pub trait FlecsTrait {
        const TRAIT: TraitKind;
    }

    macro_rules! traits {
        ($($(#[$doc:meta])* $name:ident),* $(,)?) => {$(
            $(#[$doc])*
            pub struct $name;
            impl FlecsTrait for $name {
                const TRAIT: TraitKind = TraitKind::$name;
            }
        )*};
    }

    traits! {
        Exclusive,
        Symmetric,
        Transitive,
        Reflexive,
        Acyclic,
        Traversable,
        PairIsTag,
        Relationship,
        Target,
        Trait,
        Final,
        Singleton,
        Inherit,
        DontInherit,
        Copy,
        Sparse,
        DontFragment,
        CanToggle,
        Inheritable,
    }
}

#[derive(Clone, Copy)]
pub enum Builtin {
    Wildcard,
    OrderedChildren,
    ChildOf,
    IsA,
    Prefab,
    Module,
}

impl IntoId for Builtin {
    fn into_id(self, core: &mut WorldCore) -> ResolvedId {
        let b = core.ecs().builtins();
        let e = match self {
            Builtin::Wildcard => b.wildcard,
            Builtin::OrderedChildren => b.ordered_children,
            Builtin::ChildOf => b.child_of,
            Builtin::IsA => b.is_a,
            Builtin::Prefab => b.prefab,
            Builtin::Module => core.module_tag,
        };
        ResolvedId::Entity(e)
    }
}

impl WorldCore {
    // Dense and sparse getters may first borrow the entire column as a slice.
    // Distinct entities can therefore conflict, even without prefab inheritance.
    pub(crate) fn can_borrow(&self, idx: usize, mutable: bool) -> bool {
        self.can_borrow_type(self.comps[idx].type_id, mutable)
    }

    fn can_borrow_type(&self, ty: core::any::TypeId, mutable: bool) -> bool {
        self.active_borrows.iter().all(|&(other, exclusive)| ty != other || !(mutable || exclusive))
    }
}

// Safe callers rely on ptr returning a genuine C and MUT describing out.
mod sealed {
    pub trait Access {}
    impl<T: super::ComponentId> Access for &T {}
    impl<T: super::ComponentId> Access for &mut T {}
}

/// Component borrow mode (`&T` or `&mut T`) for `get`, `try_cloned`, queries, systems, and observers.
pub trait Access: sealed::Access {
    type C: 'static;
    type Out<'x>: ::core::ops::Deref<Target = Self::C>;
    const MUT: bool;
    fn resolved(core: &mut WorldCore) -> ResolvedId;
    fn ptr(core: &mut WorldCore, entity: EcsEntity) -> Option<*mut Self::C>;
    /// # Safety
    /// `p` must point to a live `Self::C` that outlives `'x` without conflicting borrows.
    // SAFETY: the raw pointer carries no lifetime. The query scope must cover
    // 'x and enforce the borrow mode indicated by MUT.
    unsafe fn out<'x>(p: *mut Self::C) -> Self::Out<'x>;
}

impl<T: ComponentId> Access for &T {
    type C = T;
    type Out<'x> = &'x T;
    const MUT: bool = false;

    fn resolved(core: &mut WorldCore) -> ResolvedId {
        match core.resolve_comp::<T>() {
            Some(idx) => {
                let c = &core.comps[idx];
                ResolvedId::Component { cid: c.cid, entity: c.entity }
            }
            None => ResolvedId::Null,
        }
    }

    fn ptr(core: &mut WorldCore, entity: EcsEntity) -> Option<*mut T> {
        let idx = core.resolve_comp::<T>()?;
        if !core.can_borrow(idx, false) {
            return None;
        }
        let p = (core.comps[idx].get_inherited_ptr)(core.ecs(), entity, core.alloc);
        (!p.is_null()).then_some(p.cast())
    }

    // SAFETY: inherited storage may be shared by several entities. This
    // projection only reads it and requires writers to stay excluded.
    unsafe fn out<'x>(p: *mut T) -> &'x T {
        // SAFETY: the caller guarantees an initialized, aligned T that stays
        // live and shared without conflicting access for 'x.
        unsafe { &*p }
    }
}

impl<T: ComponentId> Access for &mut T {
    type C = T;
    type Out<'x> = &'x mut T;
    const MUT: bool = true;

    fn resolved(core: &mut WorldCore) -> ResolvedId {
        match core.resolve_comp::<T>() {
            Some(idx) => {
                let c = &core.comps[idx];
                ResolvedId::Component { cid: c.cid, entity: c.entity }
            }
            None => ResolvedId::Null,
        }
    }

    fn ptr(core: &mut WorldCore, entity: EcsEntity) -> Option<*mut T> {
        let idx = core.resolve_comp::<T>()?;
        if !core.can_borrow(idx, true) {
            return None;
        }
        let p = (core.comps[idx].get_mut_ptr)(core.ecs_mut(), entity);
        (!p.is_null()).then_some(p.cast())
    }

    // SAFETY: only an exclusive lookup can supply this pointer. A shared
    // inherited lookup cannot be upgraded by casting its result.
    unsafe fn out<'x>(p: *mut T) -> &'x mut T {
        // SAFETY: the caller guarantees an initialized, aligned T with
        // exclusive access through this pointer for 'x.
        unsafe { &mut *p }
    }
}
