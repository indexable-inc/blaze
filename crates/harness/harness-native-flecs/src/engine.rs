//! Internal runtime core bridging `harness-native-flecs` onto `blaze_ecs::World<'static>`.
//!
//! All entity storage, archetypes, SoA columns, `(ChildOf, parent)` / `(IsA, prefab)` relations,
//! pairs, sparse/toggleable traits, and deferral live inside `blaze_ecs::World<'static>`.
//! Scoped hierarchical entity names (`a::b::c`), typed world variables (`define_mut_var`),
//! native reactive templates (`define_template`), phased systems, and observers layer cleanly on top.
use crate::checked::record_error;
use crate::flecs::Cleanup;
use crate::script::{Prop, PropDef, PropValues, SetPropsError, TemplateApplyFn};
use crate::system::{Event, Phase};
use crate::{ComponentId, EntityView, WorldRef};
use blaze_ecs::{ComponentId as EcsCompId, EcsError, Entity as EcsEntity, Id as EcsId, OnDeletePolicy, OnInstantiate};
use blaze_ecs::guarded::{GuardedIn, guard_in};
use blaze_own::Alloc;
use bstd::safety::ScopeGuard;
use core::any::{Any, TypeId};
use core::cell::RefCell;
use hyperion_layout::layout::{Layout, Recipe};
use std::collections::{HashMap, HashSet, VecDeque};
use std::rc::{Rc, Weak};

/// Only for an infallible API with no valid return value.
pub(crate) fn fatal_error(message: &str) -> ! {
    use std::io::Write;
    let _ = writeln!(std::io::stderr(), "harness-native-flecs: {message}");
    std::process::abort()
}

const MAX_OBSERVER_DEPTH: u32 = 32;
const MAX_ISA_DEPTH: usize = 64;

/// Resolved ECS identifier inside a [`WorldCore`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ResolvedId {
    Null,
    Entity(EcsEntity),
    Component { cid: EcsCompId, entity: EcsEntity },
    Pair(EcsEntity, EcsEntity),
}

impl ResolvedId {
    #[inline]
    pub(crate) fn as_entity(self) -> Option<EcsEntity> {
        match self {
            ResolvedId::Entity(e) | ResolvedId::Component { entity: e, .. } => Some(e),
            ResolvedId::Null | ResolvedId::Pair(_, _) => None,
        }
    }
}

/// Filter term used by queries, systems, and observers.
#[derive(Clone, Copy, Debug)]
pub enum FilterTerm {
    With(ResolvedId),
    Without(ResolvedId),
    WithUp { id: ResolvedId, rel: ResolvedId },
    WithoutUp { id: ResolvedId, rel: ResolvedId },
    /// Observer-only filter: matched when evaluating the observer, does not trigger it.
    Filter(ResolvedId),
}

type RemovePairData = fn(&mut blaze_ecs::World<'static>, EcsEntity, EcsEntity, Alloc<'static>);

/// Type-erased metadata and operations for one registered component `T`.
pub(crate) struct CompEntry {
    pub(crate) name: &'static str,
    pub(crate) type_id: TypeId,
    pub(crate) cid: EcsCompId,
    pub(crate) entity: EcsEntity,
    pub(crate) size: usize,
    pub(crate) recipe: &'static Recipe,
    pub(crate) layout_proven: bool,
    pub(crate) layout_hash: u64,
    pub(crate) host_owned: bool,
    pub(crate) on_instantiate: OnInstantiate,
    pub(crate) set_default: fn(&mut blaze_ecs::World<'static>, EcsEntity, Alloc<'static>) -> Result<(), EcsError>,
    pub(crate) clone_to: fn(&mut blaze_ecs::World<'static>, EcsEntity, EcsEntity, Alloc<'static>) -> bool,
    pub(crate) clone_pair_to:
        fn(&mut blaze_ecs::World<'static>, EcsEntity, EcsEntity, EcsEntity, Alloc<'static>) -> bool,
    pub(crate) remove_pair_data: RemovePairData,
    pub(crate) set_on_instantiate:
        fn(&mut blaze_ecs::World<'static>, OnInstantiate, Alloc<'static>) -> Result<EcsCompId, EcsError>,
    pub(crate) mark_sparse: fn(&mut blaze_ecs::World<'static>, Alloc<'static>) -> Result<EcsCompId, EcsError>,
    pub(crate) mark_toggleable: fn(&mut blaze_ecs::World<'static>, Alloc<'static>) -> Result<EcsCompId, EcsError>,
    pub(crate) get_mut_ptr: fn(&mut blaze_ecs::World<'static>, EcsEntity) -> *mut u8,
    #[cfg(feature = "json")]
    pub(crate) patch_json: crate::reflect::PatchJson,
    pub(crate) ensure_mut_ptr: fn(&mut blaze_ecs::World<'static>, EcsEntity, Alloc<'static>) -> *mut u8,
    pub(crate) get_inherited_ptr: fn(&blaze_ecs::World<'static>, EcsEntity, Alloc<'static>) -> *mut u8,
    pub(crate) has_comp: fn(&blaze_ecs::World<'static>, EcsEntity) -> bool,
}

fn comp_set_default<T: ComponentId>(
    ecs: &mut blaze_ecs::World<'static>, e: EcsEntity, alloc: Alloc<'static>,
) -> Result<(), EcsError> {
    with alloc = alloc {
        ecs.set::<T>(e, T::default())
    }
}

fn comp_clone_to<T: ComponentId>(
    ecs: &mut blaze_ecs::World<'static>,
    src: EcsEntity,
    dst: EcsEntity,
    alloc: Alloc<'static>,
) -> bool {
    let val = match ecs.get::<T>(src) {
        Ok(Some(v)) => v.clone(),
        Ok(None) | Err(_) => return false,
    };
    with alloc = alloc {
        if let Err(e) = ecs.set::<T>(dst, val) {
            record_error(-1, &format!("{e}"));
            return false;
        }
    }
    true
}

fn comp_clone_pair_to<T: ComponentId>(
    ecs: &mut blaze_ecs::World<'static>,
    src: EcsEntity,
    dst: EcsEntity,
    target: EcsEntity,
    alloc: Alloc<'static>,
) -> bool {
    let val = match ecs.get_pair::<T>(src, target) {
        Ok(Some(v)) => v.clone(),
        Ok(None) | Err(_) => return false,
    };
    with alloc = alloc {
        if let Err(e) = ecs.set_pair::<T>(dst, target, val) {
            record_error(-1, &format!("{e}"));
            return false;
        }
    }
    true
}

fn comp_remove_pair_data<T: ComponentId>(
    ecs: &mut blaze_ecs::World<'static>,
    entity: EcsEntity,
    target: EcsEntity,
    alloc: Alloc<'static>,
) {
    with alloc = alloc {
        if let Err(error) = ecs.remove_pair_data::<T>(entity, target) {
            record_error(-1, &format!("remove pair data: {error}"));
        }
    }
}

fn comp_set_on_instantiate<T: ComponentId>(
    ecs: &mut blaze_ecs::World<'static>,
    policy: OnInstantiate,
    alloc: Alloc<'static>,
) -> Result<EcsCompId, EcsError> {
    with alloc = alloc { ecs.set_on_instantiate::<T>(policy) }
}

fn comp_mark_sparse<T: ComponentId>(
    ecs: &mut blaze_ecs::World<'static>, alloc: Alloc<'static>,
) -> Result<EcsCompId, EcsError> {
    with alloc = alloc { ecs.mark_component_sparse::<T>() }
}

fn comp_mark_toggleable<T: ComponentId>(
    ecs: &mut blaze_ecs::World<'static>, alloc: Alloc<'static>,
) -> Result<EcsCompId, EcsError> {
    with alloc = alloc { ecs.mark_component_toggleable::<T>() }
}

fn comp_get_mut_ptr<T: ComponentId>(ecs: &mut blaze_ecs::World<'static>, e: EcsEntity) -> *mut u8 {
    match ecs.get_mut::<T>(e) {
        Ok(Some(v)) => core::ptr::from_mut(v).cast(),
        Ok(None) | Err(_) => core::ptr::null_mut(),
    }
}

fn comp_ensure_mut_ptr<T: ComponentId>(
    ecs: &mut blaze_ecs::World<'static>,
    e: EcsEntity,
    alloc: Alloc<'static>,
) -> *mut u8 {
    match ecs.has::<T>(e) {
        Ok(true) => {}
        // A queued default cannot be patched now. Do not leave it behind
        // after reporting a failed reflection write.
        Ok(false) if ecs.is_deferred() => return core::ptr::null_mut(),
        Ok(false) => {
            with alloc = alloc {
                if let Err(error) = ecs.set::<T>(e, T::default()) {
                    record_error(-1, &format!("{error}"));
                    return core::ptr::null_mut();
                }
            }
        }
        Err(error) => {
            record_error(-1, &format!("{error}"));
            return core::ptr::null_mut();
        }
    }
    comp_get_mut_ptr::<T>(ecs, e)
}

fn comp_get_inherited_ptr<T: ComponentId>(
    ecs: &blaze_ecs::World<'static>,
    e: EcsEntity,
    alloc: Alloc<'static>,
) -> *mut u8 {
    with alloc = alloc {
        match ecs.get_inherited::<T>(e) {
            Ok(Some(v)) => core::ptr::from_ref(v).cast_mut().cast(),
            Ok(None) | Err(_) => core::ptr::null_mut(),
        }
    }
}

fn comp_has<T: ComponentId>(ecs: &blaze_ecs::World<'static>, e: EcsEntity) -> bool {
    ecs.has::<T>(e).unwrap_or(false)
}

/// Stored world variable (`const` / `export const` / `export mut`).
pub(crate) struct VarEntry {
    pub(crate) type_id: TypeId,
    pub(crate) mutable: bool,
    pub(crate) recipe: &'static Recipe,
    pub(crate) layout_proven: bool,
    pub(crate) value: Rc<dyn Any>,
    pub(crate) ptr_fn: fn(&dyn Any) -> *const u8,
    pub(crate) ptr_mut_fn: fn(&mut dyn Any) -> *mut u8,
}

fn var_ptr<T: 'static>(v: &dyn Any) -> *const u8 {
    v.downcast_ref::<T>().map_or(core::ptr::null(), |x| core::ptr::from_ref(x).cast())
}

fn var_ptr_mut<T: 'static>(v: &mut dyn Any) -> *mut u8 {
    v.downcast_mut::<T>().map_or(core::ptr::null_mut(), |x| core::ptr::from_mut(x).cast())
}

/// Native reactive template entry.
pub(crate) struct TemplateEntry {
    pub(crate) props: &'static [PropDef],
    pub(crate) apply: TemplateApplyFn,
}

/// Registered system entry executed in [`WorldCore::progress_time`] or [`WorldCore::run_system`].
pub(crate) struct SystemEntry {
    pub(crate) entity: EcsEntity,
    pub(crate) phase: Phase,
    pub(crate) manual: bool,
    pub(crate) runner: Rc<RefCell<Box<dyn FnMut(&RefCell<WorldCore>, f32)>>>,
}

pub(crate) type ObserverRunner = dyn Fn(&RefCell<WorldCore>, &PendingObserver);

#[derive(Clone)]
pub(crate) struct PendingObserver {
    pub(crate) runner: Weak<ObserverRunner>,
    pub(crate) entity: EcsEntity,
    pub(crate) event: Event,
    pub(crate) target: Option<EcsEntity>,
    depth: u32,
}

impl PendingObserver {
    pub(crate) fn deliver(
        world: &RefCell<WorldCore>, runner: Weak<ObserverRunner>, entity: EcsEntity,
        event: Event, target: Option<EcsEntity>,
    ) {
        let depth = world.borrow().observer_depth;
        Self { runner, entity, event, target, depth }.run(world);
    }

    pub(crate) fn run(self, world: &RefCell<WorldCore>) {
        // A replacement must never receive events for the old registration.
        let Some(run) = self.runner.upgrade() else { return };
        if self.depth >= MAX_OBSERVER_DEPTH {
            record_error(-1, "observer recursion limit reached");
            return;
        }
        let previous = core::mem::replace(&mut world.borrow_mut().observer_depth, self.depth + 1);
        let _depth = ScopeGuard::new(previous, |old| world.borrow_mut().observer_depth = old);
        run(world, &self);
    }

    pub(crate) fn enqueue(&self, world: &RefCell<WorldCore>) {
        let mut core = world.borrow_mut();
        if !core.ecs().is_deferred() {
            record_error(-1, "recursive observer outside a row defer scope");
            return;
        }
        core.pending_observers.push_back(self.clone());
    }
}

/// Registered observer entry for OnAdd / OnSet / OnRemove.
pub(crate) struct ObserverEntry {
    pub(crate) entity: EcsEntity,
    pub(crate) events: Vec<Event>,
    pub(crate) trigger_ids: Vec<ResolvedId>,
    pub(crate) runner: Rc<ObserverRunner>,
}

/// Heap-pinned ECS world state behind [`crate::World`] and [`WorldRef`].
pub(crate) struct WorldCore {
    pub(crate) alloc: Alloc<'static>,
    ecs: GuardedIn<'static, blaze_ecs::World<'static>>,
    pub(crate) module_tag: EcsEntity,
    pub(crate) host_owned_tag: EcsEntity,

    pub(crate) comps: Vec<CompEntry>,
    pub(crate) comps_by_type: HashMap<TypeId, usize>,
    pub(crate) comps_by_name: HashMap<&'static str, usize>,
    pub(crate) comps_by_entity: HashMap<EcsEntity, usize>,
    pub(crate) comps_by_cid: HashMap<EcsCompId, usize>,
    pub(crate) with_rules: HashMap<ResolvedId, Vec<ResolvedId>>,
    pub(crate) data_pairs: HashMap<EcsEntity, Vec<(usize, EcsEntity)>>,

    pub(crate) names: HashMap<EcsEntity, String>,
    pub(crate) children_by_name: HashMap<(EcsEntity, String), EcsEntity>,
    pub(crate) aliases: HashMap<String, EcsEntity>,

    pub(crate) vars: HashMap<String, VarEntry>,
    pub(crate) var_listeners: HashMap<String, Vec<Box<dyn FnMut(WorldRef<'_>)>>>,

    pub(crate) templates: HashMap<EcsEntity, TemplateEntry>,
    pub(crate) template_instances: HashMap<(EcsEntity, EcsEntity), PropValues>,

    pub(crate) systems: Vec<SystemEntry>,
    pub(crate) observers: Vec<ObserverEntry>,
    pub(crate) observer_depth: u32,
    pub(crate) pending_observers: VecDeque<PendingObserver>,
    pub(crate) pending_pair_removals: Vec<(usize, RemovePairData, EcsEntity, EcsEntity)>,
    pending_despawns: HashMap<EcsEntity, EcsEntity>,
    pub(crate) active_borrows: Vec<(TypeId, bool)>,
    active_with: HashSet<(EcsEntity, ResolvedId)>,
}

impl Drop for WorldCore {
    fn drop(&mut self) {
        self.systems.clear();
        self.observers.clear();
        self.var_listeners.clear();
        self.vars.clear();
        self.templates.clear();
        self.template_instances.clear();
    }
}

impl WorldCore {
    pub(crate) fn try_new(alloc: Alloc<'static>) -> Result<Box<RefCell<Self>>, crate::FlecsError> {
        let ecs = with alloc = alloc {
            blaze_ecs::World::new().map_err(|error| crate::FlecsError::new(-1, &format!("blaze-ecs World::new: {error}")))?
        };
        let mut core = Self {
            alloc,
            ecs: guard_in(ecs, alloc),
            module_tag: EcsEntity::NULL,
            host_owned_tag: EcsEntity::NULL,
            comps: Vec::new(),
            comps_by_type: HashMap::new(),
            comps_by_name: HashMap::new(),
            comps_by_entity: HashMap::new(),
            comps_by_cid: HashMap::new(),
            with_rules: HashMap::new(),
            data_pairs: HashMap::new(),
            names: HashMap::new(),
            children_by_name: HashMap::new(),
            aliases: HashMap::new(),
            vars: HashMap::new(),
            var_listeners: HashMap::new(),
            templates: HashMap::new(),
            template_instances: HashMap::new(),
            systems: Vec::new(),
            observers: Vec::new(),
            observer_depth: 0,
            pending_observers: VecDeque::new(),
            pending_pair_removals: Vec::new(),
            pending_despawns: HashMap::new(),
            active_borrows: Vec::new(),
            active_with: HashSet::new(),
        };
        let module_tag = core.ensure_named_path("flecs::core::Module");
        core.module_tag = module_tag;
        let host_owned_tag = core.ensure_named_path("den::HostOwned");
        if module_tag.is_null() || host_owned_tag.is_null() {
            return Err(crate::FlecsError::new(-1, "failed to initialize ECS builtin paths"));
        }
        core.host_owned_tag = host_owned_tag;
        // Register builtin aliases so query expressions & lookups by bare name work cleanly.
        let b = core.ecs().builtins();
        core.aliases.insert("Prefab".to_owned(), b.prefab);
        core.aliases.insert("ChildOf".to_owned(), b.child_of);
        core.aliases.insert("IsA".to_owned(), b.is_a);
        core.aliases.insert("OrderedChildren".to_owned(), b.ordered_children);
        core.aliases.insert("Wildcard".to_owned(), b.wildcard);
        core.aliases.insert("Module".to_owned(), module_tag);
        Ok(Box::new(RefCell::new(core)))
    }

    #[inline]
    pub(crate) fn ecs(&self) -> &blaze_ecs::World<'static> {
        &self.ecs.0
    }

    #[inline]
    pub(crate) fn ecs_mut(&mut self) -> &mut blaze_ecs::World<'static> {
        &mut self.ecs.0
    }

    pub(crate) fn spawn_entity(&mut self) -> EcsEntity {
        let alloc = self.alloc;
        with alloc = alloc {
            match self.ecs_mut().spawn() {
                Ok(entity) => entity,
                Err(error) => {
                    record_error(-1, &format!("blaze-ecs spawn failed: {error}"));
                    EcsEntity::NULL
                }
            }
        }
    }

    pub(crate) fn is_alive(&self, e: EcsEntity) -> bool {
        !e.is_null() && self.ecs().is_alive(e)
    }

    pub(crate) fn parent_of(&self, e: EcsEntity) -> Option<EcsEntity> {
        if !self.is_alive(e) {
            return None;
        }
        self.ecs().parent_of(e).ok().flatten()
    }

    pub(crate) fn children_of(&self, parent: EcsEntity) -> Vec<EcsEntity> {
        if !self.is_alive(parent) {
            return Vec::new();
        }
        self.ecs()
            .children_slice(parent)
            .iter()
            .copied()
            .filter(|&c| self.is_alive(c))
            .collect()
    }

    /// Normalize a path written with `.` or `::` into segments.
    fn split_path(path: &str) -> Vec<&str> {
        if path.contains("::") {
            path.split("::").filter(|s| !s.is_empty()).collect()
        } else {
            path.split('.').filter(|s| !s.is_empty()).collect()
        }
    }

    pub(crate) fn ensure_named_path(&mut self, path: &str) -> EcsEntity {
        if path.as_bytes().contains(&0) {
            record_error(-1, "entity path contains NUL");
            return EcsEntity::NULL;
        }
        let segs = Self::split_path(path);
        if segs.is_empty() {
            return self.spawn_entity();
        }
        let mut parent = EcsEntity::NULL;
        for seg in segs {
            let key = (parent, seg.to_owned());
            if let Some(&existing) = self.children_by_name.get(&key) {
                if self.is_alive(existing) {
                    parent = existing;
                    continue;
                }
                self.children_by_name.remove(&key);
            }
            let e = self.spawn_entity();
            if e.is_null() {
                return e;
            }
            if !parent.is_null() {
                let child_of = self.ecs().child_of();
                let alloc = self.alloc;
                with alloc = alloc {
                    if let Err(error) = self.ecs_mut().add_pair(e, child_of, parent) {
                        match self.ecs_mut().despawn(e) {
                            Ok(()) => record_error(-1, &format!("register child of {path}: {error}")),
                            Err(cleanup) => record_error(-1, &format!("register child of {path}: {error}, cleanup: {cleanup}")),
                        }
                        return EcsEntity::NULL;
                    }
                }
            }
            self.names.insert(e, seg.to_owned());
            self.children_by_name.insert(key, e);
            parent = e;
        }
        parent
    }

    pub(crate) fn lookup_path(&self, path: &str) -> Option<EcsEntity> {
        if path.is_empty() || path.as_bytes().contains(&0) {
            return None;
        }
        let segs = Self::split_path(path);
        if segs.is_empty() {
            return None;
        }
        if let [name] = segs.as_slice() {
            let name = *name;
            if let Some(&e) = self.children_by_name.get(&(EcsEntity::NULL, name.to_owned())) {
                if self.is_alive(e) {
                    return Some(e);
                }
            }
            if let Some(&e) = self.aliases.get(name) {
                if self.is_alive(e) {
                    return Some(e);
                }
            }
            return None;
        }
        let mut parent = EcsEntity::NULL;
        for seg in segs {
            let &next = self.children_by_name.get(&(parent, seg.to_owned()))?;
            if !self.is_alive(next) {
                return None;
            }
            parent = next;
        }
        Some(parent)
    }

    pub(crate) fn lookup_child(&self, parent: EcsEntity, name: &str) -> Option<EcsEntity> {
        if !self.is_alive(parent) || name.is_empty() || name.as_bytes().contains(&0) {
            return None;
        }
        self.children_by_name
            .get(&(parent, name.to_owned()))
            .copied()
            .filter(|&c| self.is_alive(c))
    }

    pub(crate) fn set_entity_name(&mut self, e: EcsEntity, name: &str) {
        if !self.is_alive(e) {
            return;
        }
        if name.as_bytes().contains(&0) {
            record_error(-1, "entity name contains NUL");
            return;
        }
        let parent = self.parent_of(e).unwrap_or(EcsEntity::NULL);
        if let Some(old) = self.names.remove(&e) {
            if self.children_by_name.get(&(parent, old.clone())).copied() == Some(e) {
                self.children_by_name.remove(&(parent, old));
            }
        }
        if !name.is_empty() {
            self.names.insert(e, name.to_owned());
            self.children_by_name.insert((parent, name.to_owned()), e);
        }
    }

    pub(crate) fn entity_name(&self, e: EcsEntity) -> String {
        if !self.is_alive(e) {
            return String::new();
        }
        self.names.get(&e).cloned().unwrap_or_default()
    }

    pub(crate) fn entity_path_into<P: blaze_text::Put + ?Sized>(&self, e: EcsEntity, out: &mut P) {
        use blaze_text::Writes;
        if !self.is_alive(e) {
            out.str("#").int(e.raw()).str(" (not alive)");
            return;
        }
        let mut parts: Vec<&str> = Vec::new();
        let mut cur = e;
        let mut steps = 0usize;
        while !cur.is_null() && steps < MAX_ISA_DEPTH {
            steps += 1;
            if let Some(n) = self.names.get(&cur) {
                parts.push(n.as_str());
            } else {
                break;
            }
            match self.parent_of(cur) {
                Some(p) => cur = p,
                None => break,
            }
        }
        if parts.is_empty() {
            out.str("#").int(e.raw());
            return;
        }
        parts.reverse();
        for (i, seg) in parts.iter().enumerate() {
            if i > 0 {
                out.str(".");
            }
            out.str(seg);
        }
    }

    pub(crate) fn reparent(&mut self, child: EcsEntity, new_parent: EcsEntity) -> Result<(), EcsError> {
        let old_parent = self.parent_of(child).unwrap_or(EcsEntity::NULL);
        let child_of = self.ecs().child_of();
        let alloc = self.alloc;
        with alloc = alloc {
            self.ecs_mut().add_pair(child, child_of, new_parent)?;
        }
        if let Some(name) = self.names.get(&child).cloned() {
            if self.children_by_name.get(&(old_parent, name.clone())).copied() == Some(child) {
                self.children_by_name.remove(&(old_parent, name.clone()));
            }
            self.children_by_name.insert((new_parent, name), child);
        }
        Ok(())
    }

    pub(crate) fn register_comp<T: ComponentId>(&mut self) -> Option<usize> {
        let tid = TypeId::of::<T>();
        if let Some(&idx) = self.comps_by_type.get(&tid) {
            return Some(idx);
        }
        let hash = T::RECIPE.hash();
        if let Some(&idx) = self.comps_by_name.get(T::NAME) {
            let existing = self.comps.get(idx)?;
            if existing.type_id != tid || existing.layout_hash != hash {
                record_error(-1, &format!("component {} registered with conflicting type or layout", T::NAME));
                return None;
            }
            self.comps_by_type.insert(tid, idx);
            return Some(idx);
        }
        let alloc = self.alloc;
        let cid = with alloc = alloc {
            match self.ecs_mut().register_component::<T>(T::NAME) {
                // A prior attempt can have registered T before a path allocation failed.
                Ok(cid) | Err(EcsError::ComponentAlreadyRegistered(cid)) => cid,
                Err(error) => {
                    record_error(-1, &format!("register component {}: {error}", T::NAME));
                    return None;
                }
            }
        };
        let entity = self.ensure_named_path(T::NAME);
        if entity.is_null() {
            record_error(-1, &format!("failed to register component path {}", T::NAME));
            return None;
        }
        let host_tag = self.host_owned_tag;
        with alloc = alloc {
            // Reflection enforces CompEntry::host_owned even if the ECS
            // cannot mirror the policy as a tag.
            if let Err(error) = self.ecs_mut().add_tag(entity, host_tag) {
                record_error(-1, &format!("register HostOwned tag for {}: {error}", T::NAME));
            }
        }
        let idx = self.comps.len();
        self.comps.push(CompEntry {
            name: T::NAME,
            type_id: tid,
            cid,
            entity,
            size: size_of::<T>(),
            recipe: T::RECIPE,
            layout_proven: crate::__private::layout_proof::<T>().is_some(),
            layout_hash: hash,
            host_owned: true,
            on_instantiate: OnInstantiate::Copy,
            set_default: comp_set_default::<T>,
            clone_to: comp_clone_to::<T>,
            clone_pair_to: comp_clone_pair_to::<T>,
            remove_pair_data: comp_remove_pair_data::<T>,
            set_on_instantiate: comp_set_on_instantiate::<T>,
            mark_sparse: comp_mark_sparse::<T>,
            mark_toggleable: comp_mark_toggleable::<T>,
            get_mut_ptr: comp_get_mut_ptr::<T>,
            #[cfg(feature = "json")]
            patch_json: crate::reflect::patch_json::<T>,
            ensure_mut_ptr: comp_ensure_mut_ptr::<T>,
            get_inherited_ptr: comp_get_inherited_ptr::<T>,
            has_comp: comp_has::<T>,
        });
        self.comps_by_type.insert(tid, idx);
        self.comps_by_name.insert(T::NAME, idx);
        self.comps_by_entity.insert(entity, idx);
        self.comps_by_cid.insert(cid, idx);
        Some(idx)
    }

    pub(crate) fn resolve_comp<T: ComponentId>(&mut self) -> Option<usize> {
        let tid = TypeId::of::<T>();
        if let Some(&idx) = self.comps_by_type.get(&tid) {
            return Some(idx);
        }
        if crate::host::is_host() {
            return self.register_comp::<T>();
        }
        // An erased getter returns a pointer to the registered Rust type. A
        // matching component name alone cannot justify casting it to T.
        self.comps_by_name.get(T::NAME).copied().filter(|&idx| self.comps.get(idx).is_some_and(|entry| entry.type_id == tid))
    }

    pub(crate) fn resolve_entity_id(&self, e: EcsEntity) -> ResolvedId {
        if e.is_null() {
            return ResolvedId::Null;
        }
        if let Some(&idx) = self.comps_by_entity.get(&e) {
            let Some(c) = self.comps.get(idx) else { return ResolvedId::Null };
            return ResolvedId::Component { cid: c.cid, entity: c.entity };
        }
        ResolvedId::Entity(e)
    }

    pub(crate) fn set_component<T: ComponentId>(ptr: &RefCell<WorldCore>, entity: EcsEntity, value: T) {
        let (cid, comp_entity, had) = {
            let core_mut = &mut *ptr.borrow_mut();
            if !core_mut.is_alive(entity) {
                return;
            }
            let Some(idx) = core_mut.resolve_comp::<T>() else {
                return;
            };
            let Some(entry) = core_mut.comps.get(idx) else { return };
            let cid = entry.cid;
            let comp_entity = entry.entity;
            let had = core_mut.ecs().has::<T>(entity).unwrap_or(false);
            let alloc = core_mut.alloc;
            with alloc = alloc {
                if let Err(e) = core_mut.ecs_mut().set::<T>(entity, value) {
                    record_error(-1, &format!("{e}"));
                    return;
                }
            }
            (cid, comp_entity, had)
        };
        let resolved = ResolvedId::Component { cid, entity: comp_entity };
        if !had {
            Self::apply_with_rules(ptr, entity, resolved);
            Self::fire_observers(ptr, entity, Event::OnAdd, resolved, None);
        }
        Self::fire_observers(ptr, entity, Event::OnSet, resolved, None);
    }

    pub(crate) fn set_component_pair<T: ComponentId>(
        ptr: &RefCell<WorldCore>,
        entity: EcsEntity,
        target: EcsEntity,
        value: T,
    ) {
        let core_mut = &mut *ptr.borrow_mut();
        if !core_mut.is_alive(entity) || !core_mut.is_alive(target) {
            return;
        }
        let Some(idx) = core_mut.resolve_comp::<T>() else {
            return;
        };
        let Some(entry) = core_mut.comps.get(idx) else { return };
        let rel_entity = entry.entity;
        let alloc = core_mut.alloc;
        with alloc = alloc {
            if let Err(e) = core_mut.ecs_mut().set_pair::<T>(entity, target, value) {
                record_error(-1, &format!("{e}"));
                return;
            }
        }
        core_mut.attach_data_pair(entity, idx, rel_entity, target);
    }

    // set_pair already stored or queued the data. Retain its cleanup record
    // even if adding the separate harness relationship is refused.
    fn attach_data_pair(&mut self, entity: EcsEntity, idx: usize, relation: EcsEntity, target: EcsEntity) -> bool {
        let list = self.data_pairs.entry(entity).or_default();
        if !list.contains(&(idx, target)) {
            list.push((idx, target));
        }
        let alloc = self.alloc;
        let attached = with alloc = alloc { self.ecs_mut().add_pair(entity, relation, target) };
        if let Err(error) = attached {
            record_error(-1, &format!("attach data pair: {error}"));
            return false;
        }
        true
    }

    pub(crate) fn get_component_pair<T: ComponentId>(&self, entity: EcsEntity, target: EcsEntity) -> Option<&T> {
        if !self.is_alive(entity) || !self.is_alive(target) {
            return None;
        }
        if let Ok(Some(v)) = self.ecs().get_pair::<T>(entity, target) {
            return Some(v);
        }
        // Walk IsA prefab ancestors if not owned directly.
        let mut queue = Vec::new();
        let mut visited = HashSet::new();
        queue.push(entity);
        visited.insert(entity);
        let mut head = 0;
        let is_a = self.ecs().is_a();
        while head < queue.len() && head < MAX_ISA_DEPTH {
            let Some(&cur) = queue.get(head) else { break };
            head += 1;
            if cur != entity {
                if let Ok(Some(v)) = self.ecs().get_pair::<T>(cur, target) {
                    return Some(v);
                }
            }
            let targets = self.targets_of(cur, is_a);
            for t in targets {
                if visited.insert(t) {
                    queue.push(t);
                }
            }
        }
        None
    }

    fn normalize_id(&self, id: ResolvedId) -> ResolvedId {
        match id {
            ResolvedId::Entity(tag) => self
                .comps_by_entity
                .get(&tag)
                .and_then(|&idx| self.comps.get(idx))
                .map_or(id, |entry| ResolvedId::Component { cid: entry.cid, entity: tag }),
            ResolvedId::Null | ResolvedId::Component { .. } | ResolvedId::Pair(_, _) => id,
        }
    }

    /// Add one id without applying its `With` rules or firing `OnAdd` observers.
    /// Returns `Some((resolved, pair_target))` when a non-`ChildOf` id was newly added.
    fn add_id_only(
        ptr: &RefCell<WorldCore>,
        entity: EcsEntity,
        id: ResolvedId,
    ) -> Option<(ResolvedId, Option<EcsEntity>)> {
        let id = ptr.borrow().normalize_id(id);
        match id {
            ResolvedId::Null => None,
            ResolvedId::Component { cid, entity: comp_entity } => {
                let had = {
                    let core_mut = &mut *ptr.borrow_mut();
                    if !core_mut.is_alive(entity) {
                        return None;
                    }
                    let &idx = core_mut.comps_by_cid.get(&cid)?;
                    let entry = core_mut.comps.get(idx)?;
                    let has_fn = entry.has_comp;
                    let had = has_fn(core_mut.ecs(), entity);
                    if !had {
                        let set_default = entry.set_default;
                        let alloc = core_mut.alloc;
                        if let Err(e) = set_default(core_mut.ecs_mut(), entity, alloc) {
                            record_error(-1, &format!("{e}"));
                            return None;
                        }
                    }
                    had
                };
                (!had).then_some((ResolvedId::Component { cid, entity: comp_entity }, None))
            }
            ResolvedId::Entity(tag) => {
                let added = {
                    let core_mut = &mut *ptr.borrow_mut();
                    if !core_mut.is_alive(entity) || !core_mut.is_alive(tag) {
                        return None;
                    }
                    let had = core_mut.ecs().has_tag(entity, tag).unwrap_or(false);
                    if had {
                        false
                    } else {
                        let alloc = core_mut.alloc;
                        let res = with alloc = alloc {
                            core_mut.ecs_mut().add_tag(entity, tag)
                        };
                        match res {
                            Ok(()) => true,
                            Err(e) => {
                                record_error(-1, &format!("{e}"));
                                false
                            }
                        }
                    }
                };
                added.then_some((ResolvedId::Entity(tag), None))
            }
            ResolvedId::Pair(rel, target) => {
                let (is_child_of, is_isa, added) = {
                    let core_mut = &mut *ptr.borrow_mut();
                    if !core_mut.is_alive(entity) || !core_mut.is_alive(rel) || !core_mut.is_alive(target) {
                        return None;
                    }
                    let child_of = core_mut.ecs().child_of();
                    let is_a = core_mut.ecs().is_a();
                    if rel == child_of {
                        match core_mut.reparent(entity, target) {
                            Ok(()) => (true, false, true),
                            Err(e) => {
                                record_error(-1, &format!("{e}"));
                                (true, false, false)
                            }
                        }
                    } else {
                        let had = core_mut.ecs().has_pair(entity, rel, target).unwrap_or(false);
                        let alloc = core_mut.alloc;
                        let res = with alloc = alloc {
                            core_mut.ecs_mut().add_pair(entity, rel, target)
                        };
                        match res {
                            Ok(()) => (false, rel == is_a, !had),
                            Err(e) => {
                                record_error(-1, &format!("{e}"));
                                (false, false, false)
                            }
                        }
                    }
                };
                if is_isa && added {
                    Self::instantiate_from_prefab(ptr, entity, target);
                }
                (added && !is_child_of).then_some((ResolvedId::Pair(rel, target), Some(target)))
            }
        }
    }

    pub(crate) fn add_id(ptr: &RefCell<WorldCore>, entity: EcsEntity, id: ResolvedId) {
        let Some((resolved, pair_target)) = Self::add_id_only(ptr, entity, id) else {
            return;
        };
        Self::apply_with_rules(ptr, entity, resolved);
        Self::fire_observers(ptr, entity, Event::OnAdd, resolved, pair_target);
    }

    fn apply_with_rules(ptr: &RefCell<WorldCore>, entity: EcsEntity, trigger: ResolvedId) {
        let mut queue: VecDeque<ResolvedId> = {
            let core = &mut *ptr.borrow_mut();
            let Some(rules) = core.with_rules.get(&trigger) else {
                return;
            };
            if rules.is_empty() || !core.active_with.insert((entity, trigger)) {
                return;
            }
            rules.iter().copied().collect()
        };
        let mut active = ScopeGuard::new(vec![(entity, trigger)], |keys| {
            if let Ok(mut core) = ptr.try_borrow_mut() {
                for key in keys {
                    core.active_with.remove(&key);
                }
            }
        });
        let mut added_for_observers: Vec<(ResolvedId, Option<EcsEntity>)> = Vec::new();
        while let Some(raw_req) = queue.pop_front() {
            active.reserve(1);
            let req = {
                let mut core = ptr.borrow_mut();
                let normalized = core.normalize_id(raw_req);
                if normalized == ResolvedId::Null || !core.active_with.insert((entity, normalized)) {
                    continue;
                }
                normalized
            };
            active.push((entity, req));
            let Some((resolved, pair_target)) = Self::add_id_only(ptr, entity, req) else {
                continue;
            };
            added_for_observers.push((resolved, pair_target));
            let core = ptr.borrow();
            if let Some(next_rules) = core.with_rules.get(&resolved) {
                queue.extend(next_rules.iter().copied());
            }
        }
        for (resolved, pair_target) in added_for_observers.into_iter().rev() {
            Self::fire_observers(ptr, entity, Event::OnAdd, resolved, pair_target);
        }
    }

    /// Instantiate a prefab's `OnInstantiate::Copy` components, pairs, and named child hierarchy onto `dst`.
    pub(crate) fn instantiate_from_prefab(ptr: &RefCell<WorldCore>, dst: EcsEntity, prefab: EcsEntity) {
        Self::instantiate_from_prefab_depth(ptr, dst, prefab, 0);
    }

    fn instantiate_from_prefab_depth(
        ptr: &RefCell<WorldCore>,
        dst: EcsEntity,
        prefab: EcsEntity,
        depth: usize,
    ) {
        if depth >= MAX_ISA_DEPTH || dst == prefab {
            return;
        }
        // Collect prefab inheritance chain (BFS: nearest ancestor first).
        let chain: Vec<EcsEntity> = {
            let core = ptr.borrow();
            let is_a = core.ecs().is_a();
            let mut q = Vec::new();
            let mut seen = HashSet::new();
            q.push(prefab);
            seen.insert(prefab);
            let mut head = 0;
            while head < q.len() && head < MAX_ISA_DEPTH {
                let Some(&cur) = q.get(head) else { break };
                head += 1;
                for base in core.targets_of(cur, is_a) {
                    if seen.insert(base) {
                        q.push(base);
                    }
                }
            }
            q
        };

        // 1. Copy components, tags, and pairs from each prefab in the chain (nearest wins; skip already owned on dst).
        for &src in &chain {
            let (comp_indices, tags_to_add, pairs_to_add, data_pairs_to_copy) = {
                let core = ptr.borrow();
                if !core.is_alive(src) || !core.is_alive(dst) {
                    return;
                }
                let b = core.ecs().builtins();
                let mut comps = Vec::new();
                let mut tags = Vec::new();
                let mut pairs = Vec::new();
                if let Ok(arch) = core.ecs().entity_archetype(src) {
                    for &id in arch {
                        match id {
                            EcsId::Component(cid) => {
                                if let Some(&idx) = core.comps_by_cid.get(&cid) {
                                    let Some(entry) = core.comps.get(idx) else { return };
                                    if entry.on_instantiate == OnInstantiate::Copy
                                        && !(entry.has_comp)(core.ecs(), dst)
                                    {
                                        comps.push(idx);
                                    }
                                }
                            }
                            EcsId::Tag(t) => {
                                if t != b.prefab && t != b.ordered_children && t != core.module_tag {
                                    if !core.ecs().has_tag(dst, t).unwrap_or(false) {
                                        tags.push(t);
                                    }
                                }
                            }
                            EcsId::Pair(r, t) => {
                                if r != b.child_of && r != b.is_a && r != b.slot_of {
                                    if !core.ecs().has_pair(dst, r, t).unwrap_or(false) {
                                        pairs.push((r, t));
                                    }
                                }
                            }
                        }
                    }
                }
                let dp = core.data_pairs.get(&src).cloned().unwrap_or_default();
                (comps, tags, pairs, dp)
            };

            for idx in comp_indices {
                let (cid, comp_entity, copied) = {
                    let core_mut = &mut *ptr.borrow_mut();
                    if !core_mut.can_borrow(idx, false) {
                        record_error(-1, "cannot copy a mutably borrowed prefab component");
                        return;
                    }
                    let Some(entry) = core_mut.comps.get(idx) else { return };
                    let clone_to = entry.clone_to;
                    let cid = entry.cid;
                    let comp_entity = entry.entity;
                    let alloc = core_mut.alloc;
                    let copied = clone_to(core_mut.ecs_mut(), src, dst, alloc);
                    (cid, comp_entity, copied)
                };
                if copied {
                    let rid = ResolvedId::Component { cid, entity: comp_entity };
                    Self::fire_observers(ptr, dst, Event::OnAdd, rid, None);
                    Self::fire_observers(ptr, dst, Event::OnSet, rid, None);
                }
            }

            for tag in tags_to_add {
                Self::add_id(ptr, dst, ResolvedId::Entity(tag));
            }
            for (r, t) in pairs_to_add {
                Self::add_id(ptr, dst, ResolvedId::Pair(r, t));
            }
            for (idx, target) in data_pairs_to_copy {
                let core_mut = &mut *ptr.borrow_mut();
                let already = core_mut
                    .data_pairs
                    .get(&dst)
                    .is_some_and(|list| list.contains(&(idx, target)));
                if already {
                    continue;
                }
                let Some(entry) = core_mut.comps.get(idx) else { return };
                let rel_entity = entry.entity;
                let clone_pair = entry.clone_pair_to;
                let alloc = core_mut.alloc;
                if clone_pair(core_mut.ecs_mut(), src, dst, target, alloc)
                    && !core_mut.attach_data_pair(dst, idx, rel_entity, target)
                {
                    return;
                }
            }
        }

        // 2. Instantiate prefab children (from base-most to nearest, preserving child declaration order).
        let dst_is_prefab = {
            let core = ptr.borrow();
            core.ecs().has_tag(dst, core.ecs().prefab()).unwrap_or(false)
        };
        let mut child_sources: Vec<(String, EcsEntity)> = Vec::new();
        for &src in chain.iter().rev() {
            let core = ptr.borrow();
            for ch in core.children_of(src) {
                let name = core.entity_name(ch);
                child_sources.push((name, ch));
            }
        }
        for (name, pf_child) in child_sources {
            if pf_child == dst {
                continue;
            }
            let child_dst = {
                let core_mut = &mut *ptr.borrow_mut();
                let existing = if name.is_empty() { None } else { core_mut.lookup_child(dst, &name) };
                if let Some(existing) = existing {
                    existing
                } else {
                    let e = core_mut.spawn_entity();
                    if e.is_null() {
                        return;
                    }
                    let alloc = core_mut.alloc;
                    let ordered = core_mut.ecs().ordered_children();
                    let prefab_tag = core_mut.ecs().prefab();
                    let setup = (|| -> Result<(), EcsError> {
                        core_mut.reparent(e, dst)?;
                        with alloc = alloc {
                            core_mut.ecs_mut().add_tag(e, ordered)?;
                            if dst_is_prefab {
                                core_mut.ecs_mut().add_tag(e, prefab_tag)?;
                            }
                        }
                        Ok(())
                    })();
                    if let Err(error) = setup {
                        match with alloc = alloc { core_mut.ecs_mut().despawn(e) } {
                            Ok(()) => record_error(-1, &format!("instantiate child {name}: {error}")),
                            Err(cleanup) => record_error(-1, &format!("instantiate child {name}: {error}, cleanup: {cleanup}")),
                        }
                        return;
                    }
                    if !name.is_empty() {
                        core_mut.set_entity_name(e, &name);
                    }
                    e
                }
            };
            Self::instantiate_from_prefab_depth(ptr, child_dst, pf_child, depth + 1);
        }
    }

    pub(crate) fn remove_id(ptr: &RefCell<WorldCore>, entity: EcsEntity, id: ResolvedId) {
        match id {
            ResolvedId::Null => {}
            ResolvedId::Component { cid, entity: comp_entity } => {
                let had = {
                    let core = ptr.borrow();
                    core.is_alive(entity)
                        && core
                            .comps_by_cid
                            .get(&cid)
                            .and_then(|&idx| core.comps.get(idx))
                            .is_some_and(|entry| (entry.has_comp)(core.ecs(), entity))
                };
                if had {
                    Self::fire_observers(
                        ptr,
                        entity,
                        Event::OnRemove,
                        ResolvedId::Component { cid, entity: comp_entity },
                        None,
                    );
                    let core_mut = &mut *ptr.borrow_mut();
                    let alloc = core_mut.alloc;
                    with alloc = alloc {
                        if let Err(error) = core_mut.ecs_mut().remove_by_id(entity, cid) {
                            record_error(-1, &format!("remove_by_id: {error}"));
                        }
                    }
                }
            }
            ResolvedId::Entity(tag) => {
                let as_comp = {
                    let core = ptr.borrow();
                    core.comps_by_entity.get(&tag).and_then(|&idx| core.comps.get(idx)).map(|entry| ResolvedId::Component {
                        cid: entry.cid,
                        entity: tag,
                    })
                };
                if let Some(comp_id) = as_comp {
                    Self::remove_id(ptr, entity, comp_id);
                    return;
                }
                let had = {
                    let core = ptr.borrow();
                    core.is_alive(entity) && core.ecs().has_tag(entity, tag).unwrap_or(false)
                };
                if had {
                    Self::fire_observers(ptr, entity, Event::OnRemove, ResolvedId::Entity(tag), None);
                    let core_mut = &mut *ptr.borrow_mut();
                    let alloc = core_mut.alloc;
                    with alloc = alloc {
                        if let Err(error) = core_mut.ecs_mut().remove_tag(entity, tag) {
                            record_error(-1, &format!("remove_tag: {error}"));
                        }
                    }
                }
            }
            ResolvedId::Pair(rel, target) => {
                let targets_to_remove: Vec<EcsEntity> = {
                    let core = ptr.borrow();
                    if !core.is_alive(entity) {
                        return;
                    }
                    let wc = core.ecs().wildcard();
                    let mut targets = if target == wc {
                        core.targets_of(entity, rel)
                    } else if core.ecs().has_pair(entity, rel, target).unwrap_or(false) {
                        vec![target]
                    } else {
                        Vec::new()
                    };
                    // A refused attachment can leave typed data without the
                    // harness relation. Both exact and wildcard removals must
                    // still retire those values.
                    if let (Some(&idx), Some(pairs)) = (core.comps_by_entity.get(&rel), core.data_pairs.get(&entity)) {
                        if target == wc {
                            let attached: HashSet<_> = targets.iter().copied().collect();
                            for &(component, t) in pairs {
                                if component == idx && !attached.contains(&t) {
                                    targets.push(t);
                                }
                            }
                        } else if targets.is_empty() && pairs.contains(&(idx, target)) {
                            targets.push(target);
                        }
                    }
                    targets
                };
                for t in targets_to_remove {
                    Self::fire_observers(ptr, entity, Event::OnRemove, ResolvedId::Pair(rel, t), Some(t));
                    let core_mut = &mut *ptr.borrow_mut();
                    let alloc = core_mut.alloc;
                    with alloc = alloc {
                        if let Err(error) = core_mut.ecs_mut().remove_pair(entity, rel, t) {
                            record_error(-1, &format!("remove pair: {error}"));
                            return;
                        }
                    }
                    let child_of = core_mut.ecs().child_of();
                    if rel == child_of {
                        if let Some(name) = core_mut.names.get(&entity).cloned() {
                            if core_mut.children_by_name.get(&(t, name.clone())).copied() == Some(entity) {
                                core_mut.children_by_name.remove(&(t, name.clone()));
                                core_mut.children_by_name.insert((EcsEntity::NULL, name), entity);
                            }
                        }
                    }
                    if let Some(&idx) = core_mut.comps_by_entity.get(&rel) {
                        // Unlike remove_pair, remove_pair_data bypasses ECS deferral.
                        let Some(entry) = core_mut.comps.get(idx) else { return };
                        let remove_dp = entry.remove_pair_data;
                        if !core_mut.ecs().is_deferred() && core_mut.can_borrow(idx, true) {
                            remove_dp(core_mut.ecs_mut(), entity, t, alloc);
                        } else {
                            core_mut.pending_pair_removals.push((idx, remove_dp, entity, t));
                        }
                        if let Some(list) = core_mut.data_pairs.get_mut(&entity) {
                            list.retain(|&(ci, ct)| !(ci == idx && ct == t));
                        }
                    }
                }
            }
        }
    }

    pub(crate) fn owns_id(&self, entity: EcsEntity, id: ResolvedId) -> bool {
        if !self.is_alive(entity) {
            return false;
        }
        match id {
            ResolvedId::Null => false,
            ResolvedId::Component { cid, .. } => self
                .comps_by_cid
                .get(&cid)
                .and_then(|&idx| self.comps.get(idx))
                .is_some_and(|entry| (entry.has_comp)(self.ecs(), entity)),
            ResolvedId::Entity(e) => {
                if let Some(&idx) = self.comps_by_entity.get(&e) {
                    self.comps.get(idx).is_some_and(|entry| (entry.has_comp)(self.ecs(), entity))
                } else {
                    self.ecs().has_tag(entity, e).unwrap_or(false)
                }
            }
            ResolvedId::Pair(rel, target) => {
                let wc = self.ecs().wildcard();
                if rel == wc || target == wc {
                    let pat = EcsId::Pair(rel, target);
                    if let Ok(arch) = self.ecs().entity_archetype(entity) {
                        if arch.iter().any(|&a| a.matches_pattern(pat, wc)) {
                            return true;
                        }
                    }
                    if rel != wc {
                        return !self.targets_of(entity, rel).is_empty();
                    }
                    // Wildcard rel `(*, target)`: scan all relations in sparse/archetype.
                    if let Ok(arch) = self.ecs().entity_archetype(entity) {
                        if arch.iter().any(|&a| matches!(a, EcsId::Pair(_, t) if t == target)) {
                            return true;
                        }
                    }
                    return false;
                }
                self.ecs().has_pair(entity, rel, target).unwrap_or(false)
            }
        }
    }

    pub(crate) fn has_id(&self, entity: EcsEntity, id: ResolvedId) -> bool {
        if self.owns_id(entity, id) {
            return true;
        }
        if !self.is_alive(entity) {
            return false;
        }
        // Check IsA inheritance chain (except for Prefab / ChildOf / OrderedChildren / Module).
        let b = self.ecs().builtins();
        match id {
            ResolvedId::Entity(t) if t == b.prefab || t == b.ordered_children || t == self.module_tag => {
                return false;
            }
            ResolvedId::Pair(r, _) if r == b.child_of => return false,
            ResolvedId::Component { cid, .. } => {
                if let Some(&idx) = self.comps_by_cid.get(&cid) {
                    let Some(entry) = self.comps.get(idx) else { return false };
                    if entry.on_instantiate == OnInstantiate::DontInherit {
                        return false;
                    }
                }
            }
            ResolvedId::Null | ResolvedId::Entity(_) | ResolvedId::Pair(_, _) => {}
        }
        let mut queue = Vec::new();
        let mut visited = HashSet::new();
        queue.push(entity);
        visited.insert(entity);
        let mut head = 0;
        while head < queue.len() && head < MAX_ISA_DEPTH {
            let Some(&cur) = queue.get(head) else { break };
            head += 1;
            if cur != entity && self.owns_id(cur, id) {
                return true;
            }
            for base in self.targets_of(cur, b.is_a) {
                if visited.insert(base) {
                    queue.push(base);
                }
            }
        }
        false
    }

    pub(crate) fn targets_of(&self, entity: EcsEntity, rel: EcsEntity) -> Vec<EcsEntity> {
        if !self.is_alive(entity) || rel.is_null() {
            return Vec::new();
        }
        let alloc = self.alloc;
        with alloc = alloc {
            match self.ecs().targets_of(entity, rel) {
                Ok(cap) => {
                    let out: Vec<EcsEntity> = cap.as_slice().iter().copied().filter(|&t| self.is_alive(t)).collect();
                    cap.free();
                    out
                }
                Err(_) => Vec::new(),
            }
        }
    }

    pub(crate) fn set_child_order(&mut self, parent: EcsEntity, order: &[u64]) -> bool {
        if !self.is_alive(parent) || !self.ecs().has_tag(parent, self.ecs().ordered_children()).unwrap_or(false) {
            return false;
        }
        let mut now: Vec<u64> = self.children_of(parent).into_iter().map(EcsEntity::raw).collect();
        let mut want = order.to_vec();
        now.sort_unstable();
        want.sort_unstable();
        if now != want {
            return false;
        }
        let ordered: Vec<EcsEntity> = order.iter().copied().map(EcsEntity::from_raw).collect();
        let alloc = self.alloc;
        with alloc = alloc {
            self.ecs_mut().set_child_order(parent, &ordered).is_ok()
        }
    }

    pub(crate) fn despawn(ptr: &RefCell<WorldCore>, entity: EcsEntity) {
        let mut core_mut = ptr.borrow_mut();
        if !core_mut.is_alive(entity) {
            return;
        }
        let live = core_mut.ecs().live_count();
        let parent = core_mut.parent_of(entity).unwrap_or(EcsEntity::NULL);
        let alloc = core_mut.alloc;
        with alloc = alloc {
            if let Err(error) = core_mut.ecs_mut().despawn(entity) {
                record_error(-1, &format!("despawn failed: {error}"));
            }
        }
        core_mut.pending_despawns.insert(entity, parent);
        let retired = core_mut.reap_despawned(Some(live));
        drop(core_mut);
        drop(retired);
    }

    // Only the ECS knows the committed cascade, including non-ChildOf relations
    // such as RibbonFrom. A deferred delete can still be refused at flush.
    pub(crate) fn reap_despawned(
        &mut self, live_before_single_delete: Option<usize>,
    ) -> (Vec<SystemEntry>, Vec<ObserverEntry>) {
        if self.pending_despawns.is_empty() || self.ecs().is_deferred() {
            return (Vec::new(), Vec::new());
        }
        let ecs = &self.ecs.0;
        // A single immediate delete can only reduce the live count. During a
        // deferred flush, other operations can mask the size of a cascade.
        let mut removed = 0;
        let mut removed_template = false;
        let mut changed_scope = false;
        for (entity, parent) in self.pending_despawns.drain() {
            if !ecs.is_alive(entity) {
                removed += 1;
                if let Some(name) = self.names.remove(&entity) {
                    let key = (parent, name);
                    if self.children_by_name.get(&key) == Some(&entity) {
                        self.children_by_name.remove(&key);
                    } else {
                        changed_scope = true;
                    }
                }
                removed_template |= self.templates.remove(&entity).is_some();
                for &template in self.templates.keys() {
                    self.template_instances.remove(&(entity, template));
                }
            }
        }
        let cascade = ecs.live_count().checked_add(removed) != live_before_single_delete;
        if cascade {
            self.names.retain(|&entity, _| ecs.is_alive(entity));
            self.templates.retain(|&entity, _| ecs.is_alive(entity));
        }
        if cascade || changed_scope {
            self.children_by_name.retain(|_, entity| ecs.is_alive(*entity));
        }
        if cascade || removed_template {
            self.template_instances.retain(|&(ent, tmpl), _| ecs.is_alive(ent) && ecs.is_alive(tmpl));
        }
        self.aliases.retain(|_, entity| ecs.is_alive(*entity));
        self.data_pairs.retain(|&entity, pairs| {
            pairs.retain(|&(_, target)| ecs.is_alive(target));
            ecs.is_alive(entity) && !pairs.is_empty()
        });
        Self::retire_dead_runners(ecs, &mut self.systems, &mut self.observers)
    }

    /// Prune all harness shadow tables after an external direct `blaze-ecs` mutation (e.g. Explorer DELETE).
    pub(crate) fn reap_dead_metadata(&mut self) -> (Vec<SystemEntry>, Vec<ObserverEntry>) {
        if self.ecs().is_deferred() {
            return (Vec::new(), Vec::new());
        }
        let ecs = &self.ecs.0;
        self.names.retain(|&entity, _| ecs.is_alive(entity));
        self.templates.retain(|&entity, _| ecs.is_alive(entity));
        self.children_by_name.retain(|_, entity| ecs.is_alive(*entity));
        self.template_instances.retain(|&(ent, tmpl), _| ecs.is_alive(ent) && ecs.is_alive(tmpl));
        self.aliases.retain(|_, entity| ecs.is_alive(*entity));
        self.data_pairs.retain(|&entity, pairs| {
            pairs.retain(|&(_, target)| ecs.is_alive(target));
            ecs.is_alive(entity) && !pairs.is_empty()
        });
        Self::retire_dead_runners(ecs, &mut self.systems, &mut self.observers)
    }

    // Keep registration order in both lists. The caller drops retired captures
    // after releasing the world borrow. Allocate only when removing entries.
    fn retire_dead_runners(
        ecs: &blaze_ecs::World<'static>,
        systems: &mut Vec<SystemEntry>,
        observers: &mut Vec<ObserverEntry>,
    ) -> (Vec<SystemEntry>, Vec<ObserverEntry>) {
        fn retire<T>(entries: &mut Vec<T>, dead: impl Fn(&T) -> bool) -> Vec<T> {
            let Some(first) = entries.iter().position(&dead) else { return Vec::new() };
            let mut retired = Vec::new();
            for entry in entries.split_off(first) {
                if dead(&entry) {
                    retired.push(entry);
                } else {
                    entries.push(entry);
                }
            }
            retired
        }
        (
            retire(systems, |s| !ecs.is_alive(s.entity)),
            retire(observers, |o| !ecs.is_alive(o.entity)),
        )
    }

    pub(crate) fn matches_filter(&self, entity: EcsEntity, term: FilterTerm) -> bool {
        match term {
            FilterTerm::With(id) | FilterTerm::Filter(id) => self.has_id(entity, id),
            FilterTerm::Without(id) => !self.has_id(entity, id),
            FilterTerm::WithUp { id, rel } => self.has_up(entity, id, rel),
            FilterTerm::WithoutUp { id, rel } => !self.has_up(entity, id, rel),
        }
    }

    fn has_up(&self, entity: EcsEntity, id: ResolvedId, rel: ResolvedId) -> bool {
        let Some(rel_ent) = rel.as_entity() else {
            return false;
        };
        let mut queue = Vec::new();
        let mut visited = HashSet::new();
        for t in self.targets_of(entity, rel_ent) {
            if visited.insert(t) {
                queue.push(t);
            }
        }
        let mut head = 0;
        while head < queue.len() && head < MAX_ISA_DEPTH {
            let Some(&cur) = queue.get(head) else { break };
            head += 1;
            if self.has_id(cur, id) {
                return true;
            }
            for next in self.targets_of(cur, rel_ent) {
                if visited.insert(next) {
                    queue.push(next);
                }
            }
        }
        false
    }

    pub(crate) fn query_entities(&self, fetched: &[ResolvedId], filters: &[FilterTerm]) -> Vec<EcsEntity> {
        let prefab_tag = self.ecs().prefab();
        let include_prefabs = filters.iter().any(|f| {
            matches!(
                f,
                FilterTerm::With(ResolvedId::Entity(t)) | FilterTerm::Filter(ResolvedId::Entity(t)) if *t == prefab_tag
            )
        });
        let mut out = Vec::new();
        for table in self.ecs().tables() {
            if table.is_empty() {
                continue;
            }
            if !include_prefabs && table.has_id(EcsId::Tag(prefab_tag)) {
                continue;
            }
            for &e in table.entities() {
                if !self.is_alive(e) {
                    continue;
                }
                if !fetched.iter().all(|&id| self.has_id(e, id)) {
                    continue;
                }
                if !filters.iter().all(|&f| self.matches_filter(e, f)) {
                    continue;
                }
                out.push(e);
            }
        }
        out
    }

    pub(crate) fn progress_time(ptr: &RefCell<WorldCore>, dt: f32) -> bool {
        let phases = [Phase::Update, Phase::Layout, Phase::AfterLayout, Phase::Resolve, Phase::Draw];
        for phase in phases {
            let sys_entities: Vec<EcsEntity> = {
                let core = ptr.borrow();
                core.systems
                    .iter()
                    .filter(|s| !s.manual && s.phase == phase)
                    .map(|s| s.entity)
                    .collect()
            };
            for sys_ent in sys_entities {
                Self::run_system(ptr, sys_ent, dt);
            }
        }
        ptr.borrow_mut().ecs_mut().advance_tick();
        true
    }

    pub(crate) fn run_system(ptr: &RefCell<WorldCore>, sys_ent: EcsEntity, dt: f32) {
        let runner = ptr.borrow().systems.iter()
            .find(|s| s.entity == sys_ent).map(|s| Rc::clone(&s.runner));
        if let Some(handle) = runner {
            // A recursive invocation of the running system is a no-op.
            if let Ok(mut run) = handle.try_borrow_mut() {
                run(ptr, dt);
            }
        }
    }

    pub(crate) fn fire_observers(
        ptr: &RefCell<WorldCore>,
        entity: EcsEntity,
        event: Event,
        changed_id: ResolvedId,
        pair_target: Option<EcsEntity>,
    ) {
        let matching_obs: Vec<_> = {
            let core = ptr.borrow();
            let wc = core.ecs().wildcard();
            core.observers.iter()
                .filter(|o| {
                    o.events.contains(&event)
                        && o.trigger_ids.iter().any(|&tid| Self::trigger_matches(tid, changed_id, wc))
                })
                .map(|o| Rc::downgrade(&o.runner))
                .collect()
        };
        for runner in matching_obs {
            PendingObserver::deliver(ptr, runner, entity, event, pair_target);
        }
    }

    fn trigger_matches(pattern: ResolvedId, changed: ResolvedId, wc: EcsEntity) -> bool {
        match (pattern, changed) {
            (ResolvedId::Component { cid: a, .. }, ResolvedId::Component { cid: b, .. }) => a == b,
            (ResolvedId::Entity(a), ResolvedId::Entity(b)) => a == b,
            (ResolvedId::Entity(a), ResolvedId::Component { entity: b, .. })
            | (ResolvedId::Component { entity: a, .. }, ResolvedId::Entity(b)) => a == b,
            (ResolvedId::Pair(pr, pt), ResolvedId::Pair(cr, ct)) => {
                (pr == wc || pr == cr) && (pt == wc || pt == ct)
            }
            (ResolvedId::Null, _) | (_, ResolvedId::Null)
            | (ResolvedId::Pair(_, _), ResolvedId::Entity(_) | ResolvedId::Component { .. })
            | (ResolvedId::Entity(_) | ResolvedId::Component { .. }, ResolvedId::Pair(_, _)) => false,
        }
    }

    pub(crate) fn define_var<T: Layout + Clone + 'static>(
        &mut self, name: &str, value: T, mutable: bool,
    ) -> Option<VarEntry> {
        self.vars.insert(
            name.to_owned(),
            VarEntry {
                type_id: TypeId::of::<T>(),
                mutable,
                recipe: T::RECIPE,
                layout_proven: crate::__private::layout_proof::<T>().is_some(),
                value: Rc::new(value),
                ptr_fn: var_ptr::<T>,
                ptr_mut_fn: var_ptr_mut::<T>,
            },
        )
    }

    pub(crate) fn notify_var_changed(ptr: &RefCell<WorldCore>, name: &str) {
        let callbacks = {
            let core_mut = &mut *ptr.borrow_mut();
            core_mut.var_listeners.remove(name).unwrap_or_default()
        };
        let mut listeners = ScopeGuard::new(callbacks, |mut saved| {
            ptr.borrow_mut().var_listeners.entry(name.to_owned()).or_default().append(&mut saved);
        });
        let w = WorldRef::from_cell(ptr);
        for cb in listeners.iter_mut() {
            cb(w);
        }
    }

    pub(crate) fn define_template(
        &mut self,
        path: &str,
        props: &'static [PropDef],
        apply: TemplateApplyFn,
    ) -> EcsEntity {
        let entity = self.ensure_named_path(path);
        if entity.is_null() {
            return entity;
        }
        if let Some(old) = self.templates.insert(entity, TemplateEntry { props, apply }) {
            // Instance slots are indexed by declaration order.
            if old.props != props {
                self.template_instances.retain(|&(_, template), _| template != entity);
            }
        }
        entity
    }

    pub(crate) fn is_template(&self, entity: EcsEntity) -> bool {
        self.templates.contains_key(&entity)
    }

    pub(crate) fn set_props<'p>(
        ptr: &RefCell<WorldCore>,
        entity: EcsEntity,
        template: EcsEntity,
        props: &'p [(&'p str, Prop<'p>)],
    ) -> Result<(), SetPropsError<'p>> {
        let (apply, merged, refused, more) = {
            let core_mut = &mut *ptr.borrow_mut();
            let Some(tmpl) = core_mut.templates.get(&template) else {
                return Err(SetPropsError::NotTemplate);
            };
            let defs = tmpl.props;
            let apply = tmpl.apply;
            let bag = core_mut
                .template_instances
                .entry((entity, template))
                .or_insert_with(|| PropValues::from_defaults(defs));
            let (mut refused, mut more) = (0u64, false);
            for (i, &(name, val)) in props.iter().enumerate() {
                if !bag.set_value(defs, name, val) {
                    if i < 64 {
                        refused |= 1u64 << i;
                    } else {
                        more = true;
                    }
                }
            }
            let merged = bag.clone();
            (apply, merged, refused, more)
        };
        // Mark the instance with the template tag so `e.has(template.id())` is true (used by `view::made_from`).
        Self::add_id(ptr, entity, ResolvedId::Entity(template));
        let view = EntityView::new(ptr, entity);
        apply(view, &merged);
        if refused == 0 && !more {
            Ok(())
        } else {
            Err(SetPropsError::Refused { props, refused, more })
        }
    }

    pub(crate) fn apply_cleanup(policy: Cleanup) -> OnDeletePolicy {
        match policy {
            Cleanup::Remove => OnDeletePolicy::Remove,
            Cleanup::Delete => OnDeletePolicy::Delete,
            Cleanup::Panic => OnDeletePolicy::Panic,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::query::DeferScope;

    #[test]
    fn apply_with_rules_handles_deep_chains_and_cycles() -> Result<(), crate::FlecsError> {
        let core = WorldCore::try_new(blaze_own::testing::heap().alloc())?;

        // Deep acyclic chain (> 32 steps) applies completely without stack overflow or error.
        let mut chain = Vec::new();
        {
            let mut w = core.borrow_mut();
            for _ in 0..48 {
                chain.push(w.spawn_entity());
            }
            for pair in chain.windows(2) {
                if let [from, to] = *pair {
                    w.with_rules.entry(ResolvedId::Entity(from)).or_default().push(ResolvedId::Entity(to));
                }
            }
        }
        let target = core.borrow_mut().spawn_entity();
        crate::checked::clear_error();
        if let Some(&first) = chain.first() {
            WorldCore::add_id(&core, target, ResolvedId::Entity(first));
        }
        assert!(crate::checked::take_error().is_none());
        {
            let w = core.borrow();
            assert!(w.active_with.is_empty());
            for &tag in &chain {
                assert!(w.owns_id(target, ResolvedId::Entity(tag)));
            }
        }

        // Cyclic With rules terminate cleanly both outside and inside DeferScope.
        let (a, b, immediate, deferred) = {
            let mut w = core.borrow_mut();
            let a = w.spawn_entity();
            let b = w.spawn_entity();
            w.with_rules.entry(ResolvedId::Entity(a)).or_default().push(ResolvedId::Entity(b));
            w.with_rules.entry(ResolvedId::Entity(b)).or_default().push(ResolvedId::Entity(a));
            let immediate = w.spawn_entity();
            let deferred = w.spawn_entity();
            (a, b, immediate, deferred)
        };

        crate::checked::clear_error();
        WorldCore::add_id(&core, immediate, ResolvedId::Entity(a));
        assert!(crate::checked::take_error().is_none());
        {
            let w = core.borrow();
            assert!(w.active_with.is_empty());
            assert!(w.owns_id(immediate, ResolvedId::Entity(a)));
            assert!(w.owns_id(immediate, ResolvedId::Entity(b)));
        }

        crate::checked::clear_error();
        let scope = DeferScope::enter(&core);
        assert!(scope.is_some());
        if let Some(scope) = scope {
            WorldCore::add_id(&core, deferred, ResolvedId::Entity(a));
            scope.finish();
        }
        assert!(crate::checked::take_error().is_none());
        {
            let w = core.borrow();
            assert!(w.active_with.is_empty());
            assert!(w.owns_id(deferred, ResolvedId::Entity(a)));
            assert!(w.owns_id(deferred, ResolvedId::Entity(b)));
        }

        Ok(())
    }
}
