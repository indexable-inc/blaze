//! Flecs 4.2 Prefabs, `SlotOf`, Cached Recursive [`TreeSpawner`], `OnInstantiate` policies
//! (`Copy` / `Inherit` / `DontInherit`), and Reactive Templates & Prefab Variants.

use core::marker::PhantomData;

use blaze_own::cap::{FlatMap as CapFlatMap, String as CapString, Vec as CapVec};
use blaze_own::{ABox, Alloc, Arena, Box as OwnBox, Bump, DropWith};

use super::error::EcsError;
use super::guarded::{
    bump_flatmap_linear_key, dismiss, drop_flatmap_linear_key, guard, push_linear_in,
};
use super::id::{ComponentId, Entity};
use super::world::World;

/// One flattened node inside a cached [`TreeSpawner`] blueprint.
#[blaze::linear]
pub(crate) struct TreeNodeSpec {
    /// Original prefab entity for this node in the blueprint tree.
    pub(crate) prefab_node: Entity,
    /// Parent index in `TreeSpawner::nodes` (`None` for the root prefab).
    pub(crate) parent_idx: Option<usize>,
    /// Whether this child uses Flecs 4.2 non-fragmenting `Parent` storage (`true`) or `ChildOf` (`false`).
    pub(crate) use_parent_component: bool,
    /// Optional slot name if this child is linked via `(SlotOf, owner_prefab)`.
    pub(crate) slot_name: Option<CapString>,
    /// Index in `TreeSpawner::nodes` of the ancestor owning this slot (usually `0`, the root).
    pub(crate) slot_owner_idx: Option<usize>,
    /// Components with `OnInstantiate::Copy` to copy directly from `source_entity`.
    pub(crate) copy_components: CapVec<(ComponentId, Entity)>,
    /// Tags to replicate on the instance (excluding `Prefab`).
    pub(crate) tags: CapVec<Entity>,
    /// Non-hierarchy pairs `(rel, target)` to replicate (internal targets mapped via `target_node_idx`).
    pub(crate) pairs: CapVec<(Entity, Entity, Option<usize>)>,
}

impl<'a> DropWith<Alloc<'a>> for TreeNodeSpec {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { slot_name, copy_components, tags, pairs, .. } = self;
        slot_name.drop_with(cx);
        copy_components.drop_with(cx);
        tags.drop_with(cx);
        pairs.drop_with(cx);
    }
}

impl<'a> DropWith<Bump<'a>> for TreeNodeSpec {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { slot_name, copy_components, tags, pairs, .. } = self;
        slot_name.drop_with(cx);
        copy_components.drop_with(cx);
        tags.drop_with(cx);
        pairs.drop_with(cx);
    }
}

impl<'a> DropWith<Arena<'a>> for TreeNodeSpec {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { slot_name, copy_components, tags, pairs, .. } = self;
        slot_name.drop_with(cx);
        copy_components.drop_with(cx);
        tags.drop_with(cx);
        pairs.drop_with(cx);
    }
}

/// Cached recursive Flecs 4.2 prefab tree spawner.
///
/// Compiled once per `(root_prefab, structure_epoch)` and reused across arbitrarily many
/// [`World::instantiate_tree`] calls in a single linear pass with zero re-traversal.
#[blaze::linear]
pub struct TreeSpawner {
    pub(crate) root_prefab: Entity,
    pub(crate) structure_epoch: u64,
    pub(crate) nodes: CapVec<TreeNodeSpec>,
}

impl TreeSpawner {
    /// Root prefab entity compiled into this spawner.
    #[inline]
    pub const fn root_prefab(&self) -> Entity {
        self.root_prefab
    }

    /// Number of entities spawned per instantiation of this tree.
    #[inline]
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Free all backing buffers via `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for TreeSpawner {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { nodes, .. } = self;
        nodes.drop_with_alloc_elems(cx);
    }
}

impl<'a> DropWith<Bump<'a>> for TreeSpawner {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { nodes, .. } = self;
        nodes.drop_in_bump_each(cx);
    }
}

impl<'a> DropWith<Arena<'a>> for TreeSpawner {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { nodes, .. } = self;
        nodes.drop_in_bump_each(cx);
    }
}

/// Result handle returned by [`World::instantiate_tree`], providing O(log S) lookup of resolved
/// prefab slots (`instance.slot("body") -> Option<Entity>`).
#[blaze::linear]
pub struct TreeInstance {
    pub root: Entity,
    pub entities: CapVec<Entity>,
    pub(crate) slots: CapFlatMap<CapString, Entity>,
}

impl TreeInstance {
    /// Look up the instantiated child entity bound to prefab slot `name` (e.g. `"body"`).
    #[inline]
    pub fn slot(&self, name: &str) -> Option<Entity> {
        self.slots.get(name).copied()
    }

    /// Number of entities spawned in this tree (including the root).
    #[inline]
    pub fn len(&self) -> usize {
        self.entities.len()
    }

    /// Whether the instance contains zero entities.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entities.is_empty()
    }

    /// Free the handle's metadata buffers (the spawned entities remain live in `World`).
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for TreeInstance {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { entities, slots, .. } = self;
        entities.drop_with(cx);
        drop_flatmap_linear_key(slots, cx);
    }
}

impl<'a> DropWith<Bump<'a>> for TreeInstance {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { entities, slots, .. } = self;
        entities.drop_with(cx);
        bump_flatmap_linear_key(slots, cx);
    }
}

impl<'a> DropWith<Arena<'a>> for TreeInstance {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { entities, slots, .. } = self;
        entities.drop_with(cx);
        bump_flatmap_linear_key(slots, cx);
    }
}

/// Type-erased reactive template computation (`Prop -> TargetComp`) registered on a template prefab.
pub(crate) trait AnyTemplateApply<'a> {
    fn apply(
        &self,
        world: &mut World<'a>,
        root: Entity,
        target: Entity,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a>;
}

struct TypedTemplateApply<Prop: 'static, Out: 'static, F: Fn(&Prop) -> Out> {
    compute: F,
    _marker: PhantomData<fn(&Prop) -> Out>,
}

impl<'a, Prop: 'static, Out: 'static, F: Fn(&Prop) -> Out> AnyTemplateApply<'a>
    for TypedTemplateApply<Prop, Out, F>
{
    fn apply(
        &self,
        world: &mut World<'a>,
        root: Entity,
        target: Entity,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let Some(prop_ref) = world.get_inherited::<Prop>(root)? else {
            return Ok(());
        };
        let computed = (self.compute)(prop_ref);
        world.set_immediate(target, computed)
    }
}

/// Registered reactive template rule on a template prefab (`Prop -> Out` on `slot_name`).
#[blaze::linear]
pub(crate) struct TemplateBindingRule<'a> {
    pub(crate) template_prefab: Entity,
    pub(crate) prop_cid: ComponentId,
    pub(crate) slot_name: CapString,
    pub(crate) applier: Option<ABox<'a, dyn AnyTemplateApply<'a> + 'a>>,
}

impl<'a> DropWith<Alloc<'a>> for TemplateBindingRule<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { slot_name, applier, .. } = self;
        drop(applier);
        slot_name.drop_with(cx);
    }
}

impl<'a> DropWith<Bump<'a>> for TemplateBindingRule<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { slot_name, applier, .. } = self;
        drop(applier);
        slot_name.drop_with(cx);
    }
}

impl<'a> DropWith<Arena<'a>> for TemplateBindingRule<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { slot_name, applier, .. } = self;
        drop(applier);
        slot_name.drop_with(cx);
    }
}

/// Active reactive template link on a live instantiated root entity.
#[derive(Clone, Copy)]
pub(crate) struct ActiveTemplateBinding {
    pub(crate) rule_idx: usize,
    pub(crate) prop_cid: ComponentId,
    pub(crate) target_entity: Entity,
}

/// Push a reactive template binding rule (`Prop -> Out`) onto `rules`.
#[inline]
pub(crate) fn push_template_rule<'a, Prop: 'static, Out: 'static, F: Fn(&Prop) -> Out + 'a>(
    rules: &mut CapVec<TemplateBindingRule<'a>>,
    template_prefab: Entity,
    prop_cid: ComponentId,
    slot_name: &str,
    compute: F,
) -> Result<(), EcsError>
using alloc: Alloc<'a> {
    let name = guard(CapString::try_from_str(slot_name)?, alloc);
    let boxed: ABox<'a, TypedTemplateApply<Prop, Out, F>> =
        OwnBox::try_new_in(TypedTemplateApply { compute, _marker: PhantomData }, alloc)
            .map_err(|r| EcsError::Alloc(r.why))?;
    let applier: ABox<'a, dyn AnyTemplateApply<'a> + 'a> = boxed;
    let rule = TemplateBindingRule {
        template_prefab,
        prop_cid,
        slot_name: dismiss(name),
        applier: Some(applier),
    };
    push_linear_in(rules, rule)
}
