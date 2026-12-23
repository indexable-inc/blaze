use core::cell::Cell;

use blaze_own::cap::{self, FlatMap as CapFlatMap};
use blaze_own::{Alloc, testing::heap};
use blaze_sim::{Broke, Config};

use super::guarded::guard_in;
use super::{
    CachedQuery, EcsError, EcsQueryError, Entity, Event, EventKind, Id, OnDeletePolicy, OnInstantiate, Parent,
    Phase, Pipeline, QuerySpec, SceneBuilder, SnapshotCodec, SystemDesc, World,
};

enum TestErr {
    Ecs(EcsError),
    Query(EcsQueryError),
    Index(core::num::TryFromIntError),
    Missing(&'static str),
}

impl core::fmt::Debug for TestErr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Ecs(err) => err.fmt(f),
            Self::Query(err) => err.fmt(f),
            Self::Index(err) => err.fmt(f),
            Self::Missing(what) => write!(f, "missing {what}"),
        }
    }
}

impl From<EcsError> for TestErr {
    fn from(err: EcsError) -> Self {
        Self::Ecs(err)
    }
}

impl From<EcsQueryError> for TestErr {
    fn from(err: EcsQueryError) -> Self {
        Self::Query(err)
    }
}

impl From<core::num::TryFromIntError> for TestErr {
    fn from(err: core::num::TryFromIntError) -> Self {
        Self::Index(err)
    }
}

fn alloc() -> Alloc<'static> {
    heap().alloc()
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Pos {
    x: i32,
    y: i32,
}

impl Pos {
    fn integrate(&mut self, v: &Vel) {
        self.x = self.x.strict_add(v.dx);
        self.y = self.y.strict_add(v.dy);
    }
}

impl SnapshotCodec for Pos {
    fn encode_snapshot(&self, out: &mut cap::Vec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
        out.try_extend_from_slice(&self.x.to_le_bytes())?;
        out.try_extend_from_slice(&self.y.to_le_bytes())?;
        Ok(())
    }

    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
        let bx: [u8; 4] = bytes
            .get(0..4)
            .and_then(|s| s.try_into().ok())
            .ok_or(EcsError::InvalidSnapshot { reason: "truncated Pos.x" })?;
        let by: [u8; 4] = bytes
            .get(4..8)
            .and_then(|s| s.try_into().ok())
            .ok_or(EcsError::InvalidSnapshot { reason: "truncated Pos.y" })?;
        Ok(Self { x: i32::from_le_bytes(bx), y: i32::from_le_bytes(by) })
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Vel {
    dx: i32,
    dy: i32,
}

impl SnapshotCodec for Vel {
    fn encode_snapshot(&self, out: &mut cap::Vec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
        out.try_extend_from_slice(&self.dx.to_le_bytes())?;
        out.try_extend_from_slice(&self.dy.to_le_bytes())?;
        Ok(())
    }

    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
        let bx: [u8; 4] = bytes
            .get(0..4)
            .and_then(|s| s.try_into().ok())
            .ok_or(EcsError::InvalidSnapshot { reason: "truncated Vel.dx" })?;
        let by: [u8; 4] = bytes
            .get(4..8)
            .and_then(|s| s.try_into().ok())
            .ok_or(EcsError::InvalidSnapshot { reason: "truncated Vel.dy" })?;
        Ok(Self { dx: i32::from_le_bytes(bx), dy: i32::from_le_bytes(by) })
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Health(i32);

impl SnapshotCodec for Health {
    fn encode_snapshot(&self, out: &mut cap::Vec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
        out.try_extend_from_slice(&self.0.to_le_bytes())?;
        Ok(())
    }

    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
        let b: [u8; 4] = bytes
            .get(0..4)
            .and_then(|s| s.try_into().ok())
            .ok_or(EcsError::InvalidSnapshot { reason: "truncated Health" })?;
        Ok(Self(i32::from_le_bytes(b)))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Damage(i32);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Armor(i32);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct LocalPos {
    x: i32,
    y: i32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct WorldPos {
    x: i32,
    y: i32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct StepLog {
    order: [u8; 8],
    len: usize,
}

impl StepLog {
    fn push(&mut self, tag: u8) {
        if let Some(slot) = self.order.get_mut(self.len) {
            *slot = tag;
            self.len = self.len.strict_add(1);
        }
    }
}

#[test]
fn archetype_transitions_edges_swap_remove_and_stale_entities() -> Result<(), EcsError> {
    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;
        let pos_id = w.register_copy_component::<Pos>("Pos")?;
        let vel_id = w.register_copy_component::<Vel>("Vel")?;

        assert_eq!(
            w.register_copy_component::<Pos>("Pos2"),
            Err(EcsError::ComponentAlreadyRegistered(pos_id))
        );

        let e1 = w.spawn()?;
        let e2 = w.spawn()?;
        let e3 = w.spawn()?;

        w.set(e1, Pos { x: 1, y: 2 })?;
        w.set(e1, Vel { dx: 10, dy: 20 })?;

        let tables_after_e1 = w.table_count();

        w.set(e2, Pos { x: 3, y: 4 })?;
        w.set(e2, Vel { dx: 30, dy: 40 })?;
        w.set(e3, Pos { x: 5, y: 6 })?;
        w.set(e3, Vel { dx: 50, dy: 60 })?;

        assert_eq!(w.table_count(), tables_after_e1);
        let (t1, _) = w.entity_table(e1)?;
        let (t2, _) = w.entity_table(e2)?;
        let (t3, _) = w.entity_table(e3)?;
        assert_eq!(t1, t2);
        assert_eq!(t2, t3);

        let empty_tbl = w.table(super::TableId(0))?;
        assert!(empty_tbl.add_edge_count() >= 1);

        {
            let tbl = w.table_mut(t1)?;
            assert_eq!(
                tbl.columns_2_mut::<Pos, Pos>(pos_id, pos_id),
                Err(EcsError::AliasedComponentAccess(pos_id))
            );
            let (positions, velocities) =
                tbl.columns_1_mut_1_ref::<Pos, Vel>(pos_id, vel_id)?;
            for (p, v) in positions.iter_mut().zip(velocities.iter()) {
                p.integrate(v);
            }
        }
        assert_eq!(w.get::<Pos>(e1)?, Some(&Pos { x: 11, y: 22 }));
        assert_eq!(w.get::<Pos>(e2)?, Some(&Pos { x: 33, y: 44 }));
        assert_eq!(w.get::<Pos>(e3)?, Some(&Pos { x: 55, y: 66 }));

        assert!(w.remove::<Vel>(e2)?);
        assert!(!w.has::<Vel>(e2)?);
        assert_eq!(w.get::<Pos>(e2)?, Some(&Pos { x: 33, y: 44 }));
        assert_eq!(w.get::<Pos>(e3)?, Some(&Pos { x: 55, y: 66 }));
        assert_eq!(w.get::<Vel>(e3)?, Some(&Vel { dx: 50, dy: 60 }));
        w.verify_invariants()?;

        let old_e1_slot = e1.slot();
        let old_e1_gen = e1.generation();
        w.despawn(e1)?;
        assert!(!w.is_alive(e1));
        assert_eq!(w.get::<Pos>(e1), Err(EcsError::DeadEntity(e1)));
        assert_eq!(w.set(e1, Pos { x: 0, y: 0 }), Err(EcsError::DeadEntity(e1)));
        assert_eq!(w.despawn(e1), Err(EcsError::DeadEntity(e1)));

        let e4 = w.spawn()?;
        assert_eq!(e4.slot(), old_e1_slot);
        assert_eq!(e4.generation(), old_e1_gen.strict_add(1));
        assert!(w.is_alive(e4));
        assert!(!w.is_alive(e1));
        w.verify_invariants()?;
    }
    Ok(())
}

#[test]
fn prefab_inheritance_chain_override_instantiate_and_query_exclusion() -> Result<(), EcsError> {
    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;
        let hp_id = w.register_copy_component::<Health>("Health")?;
        let _dmg_id = w.register_copy_component::<Damage>("Damage")?;
        let _arm_id = w.register_copy_component::<Armor>("Armor")?;

        let is_a = w.is_a();

        let base = w.spawn_prefab("Base")?;
        w.set(base, Health(100))?;
        w.set(base, Armor(5))?;

        let actor = w.spawn_prefab("Actor")?;
        w.add_pair(actor, is_a, base)?;
        w.set(actor, Damage(15))?;
        w.set(actor, Armor(10))?;

        let boss = w.spawn_prefab("Boss")?;
        w.add_pair(boss, is_a, actor)?;
        w.set(boss, Health(500))?;

        assert_eq!(w.get_inherited::<Health>(boss)?, Some(&Health(500)));
        assert_eq!(w.get_inherited::<Damage>(boss)?, Some(&Damage(15)));
        assert_eq!(w.get_inherited::<Armor>(boss)?, Some(&Armor(10)));
        assert_eq!(w.get_inherited::<Health>(actor)?, Some(&Health(100)));
        assert_eq!(w.get_inherited::<Armor>(base)?, Some(&Armor(5)));

        assert_eq!(
            w.add_pair(base, is_a, boss),
            Err(EcsError::HierarchyCycle { entity: base, relation: is_a, target: boss })
        );

        let spec_default_guard = guard_in(QuerySpec::new().with_component(hp_id)?, a);
        let spec_default = &spec_default_guard.0;
        let q0_guard = guard_in(w.query_entities(spec_default)?, a);
        let q0 = &q0_guard.0;
        assert_eq!(q0.len(), 0);

        let spec_with_prefabs_guard = guard_in(QuerySpec::new().with_component(hp_id)?.include_prefabs(true), a);
        let spec_with_prefabs = &spec_with_prefabs_guard.0;
        let q_pf_guard = guard_in(w.query_entities(spec_with_prefabs)?, a);
        let q_pf = &q_pf_guard.0;
        assert_eq!(q_pf.len(), 2);

        let raid_boss = w.instantiate(boss)?;
        assert!(w.has_pair(raid_boss, is_a, boss)?);
        assert!(!w.has_tag(raid_boss, w.prefab())?);
        assert_eq!(w.get::<Health>(raid_boss)?, Some(&Health(500)));
        assert_eq!(w.get::<Damage>(raid_boss)?, Some(&Damage(15)));
        assert_eq!(w.get::<Armor>(raid_boss)?, Some(&Armor(10)));

        w.set(raid_boss, Health(420))?;
        assert_eq!(w.get::<Health>(raid_boss)?, Some(&Health(420)));
        assert_eq!(w.get::<Health>(boss)?, Some(&Health(500)));

        let matched_guard = guard_in(w.query_entities(spec_default)?, a);
        let matched = &matched_guard.0;
        assert_eq!(matched.as_slice(), &[raid_boss]);
        w.verify_invariants()?;
    }
    Ok(())
}

#[test]
fn hierarchy_exclusive_reparent_cycle_cascade_transforms_and_delete_cascade() -> Result<(), TestErr> {
    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;
        let local_id = w.register_copy_component::<LocalPos>("LocalPos")?;
        let _world_id = w.register_copy_component::<WorldPos>("WorldPos")?;
        let child_of = w.child_of();

        let galaxy = w.spawn_named("Galaxy")?;
        let sun = w.spawn_named("SolarSystem")?;
        let planet = w.spawn_named("Planet")?;
        let moon = w.spawn_named("Moon")?;

        w.set(galaxy, LocalPos { x: 1000, y: 0 })?;
        w.set(sun, LocalPos { x: 100, y: 10 })?;
        w.set(planet, LocalPos { x: 20, y: 5 })?;
        w.set(moon, LocalPos { x: 3, y: 1 })?;

        w.add_pair(planet, child_of, sun)?;
        w.add_pair(moon, child_of, planet)?;

        assert_eq!(
            w.add_pair(sun, child_of, moon),
            Err(EcsError::HierarchyCycle { entity: sun, relation: child_of, target: moon })
        );
        assert_eq!(
            w.add_pair(sun, child_of, sun),
            Err(EcsError::HierarchyCycle { entity: sun, relation: child_of, target: sun })
        );

        w.add_pair(sun, child_of, galaxy)?;
        assert_eq!(w.parent_of(sun)?, Some(galaxy));
        let other_root = w.spawn_named("OtherRoot")?;
        w.add_pair(sun, child_of, other_root)?;
        assert_eq!(w.parent_of(sun)?, Some(other_root));
        assert!(!w.has_pair(sun, child_of, galaxy)?);
        w.add_pair(sun, child_of, galaxy)?;

        let cascade_spec_guard = guard_in(QuerySpec::new().with_component(local_id)?.cascade(child_of), a);
        let cascade_spec = &cascade_spec_guard.0;
        let ordered_guard = guard_in(w.query_cascade(cascade_spec)?, a);
        let ordered = &ordered_guard.0;
        assert_eq!(ordered.as_slice(), &[galaxy, sun, planet, moon]);

        for &e in ordered.as_slice() {
            let local = *w.get::<LocalPos>(e)?.ok_or(TestErr::Missing("local position"))?;
            let parent_world = match w.parent_of(e)? {
                Some(p) => {
                    w.get::<WorldPos>(p)?.copied().unwrap_or(WorldPos { x: 0, y: 0 })
                }
                None => WorldPos { x: 0, y: 0 },
            };
            w.set(e, WorldPos {
                x: parent_world.x.strict_add(local.x),
                y: parent_world.y.strict_add(local.y),
            })?;
        }

        assert_eq!(w.get::<WorldPos>(galaxy)?, Some(&WorldPos { x: 1000, y: 0 }));
        assert_eq!(w.get::<WorldPos>(sun)?, Some(&WorldPos { x: 1100, y: 10 }));
        assert_eq!(w.get::<WorldPos>(planet)?, Some(&WorldPos { x: 1120, y: 15 }));
        assert_eq!(w.get::<WorldPos>(moon)?, Some(&WorldPos { x: 1123, y: 16 }));

        w.despawn(sun)?;
        assert!(w.is_alive(galaxy));
        assert!(!w.is_alive(sun));
        assert!(!w.is_alive(planet));
        assert!(!w.is_alive(moon));
        let kids_guard = guard_in(w.children_of(galaxy)?, a);
        let kids = &kids_guard.0;
        assert_eq!(kids.len(), 0);
        w.verify_invariants()?;
    }
    Ok(())
}

#[test]
fn symmetric_transitive_relations_and_wildcard_queries() -> Result<(), EcsError> {
    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;

        let ally = w.spawn_named("Ally")?;
        w.add_tag(ally, w.symmetric())?;

        let located_in = w.spawn_named("LocatedIn")?;
        w.add_tag(located_in, w.transitive())?;

        let alice = w.spawn_named("Alice")?;
        let bob = w.spawn_named("Bob")?;
        let carol = w.spawn_named("Carol")?;

        w.add_pair(alice, ally, bob)?;
        assert!(w.has_pair(alice, ally, bob)?);
        assert!(w.has_pair(bob, ally, alice)?);

        w.add_pair(alice, ally, carol)?;
        assert!(w.has_pair(carol, ally, alice)?);

        let wc = w.wildcard();
        let q_any_ally_guard = guard_in(QuerySpec::new().with_pair(ally, wc)?, a);
        let q_any_ally = &q_any_ally_guard.0;
        let ally_entities_guard = guard_in(w.query_entities(q_any_ally)?, a);
        let ally_entities = &ally_entities_guard.0;
        assert_eq!(ally_entities.len(), 3);

        let q_to_alice_guard = guard_in(QuerySpec::new().with_pair(wc, alice)?, a);
        let q_to_alice = &q_to_alice_guard.0;
        let to_alice_guard = guard_in(w.query_entities(q_to_alice)?, a);
        let to_alice = &to_alice_guard.0;
        assert_eq!(to_alice.len(), 2);
        assert!(to_alice.as_slice().contains(&bob));
        assert!(to_alice.as_slice().contains(&carol));

        assert!(w.remove_pair(alice, ally, bob)?);
        assert!(!w.has_pair(alice, ally, bob)?);
        assert!(!w.has_pair(bob, ally, alice)?);

        w.despawn(carol)?;
        assert!(!w.has_pair(alice, ally, carol)?);

        let room = w.spawn_named("Room")?;
        let tower = w.spawn_named("Tower")?;
        let city = w.spawn_named("City")?;
        let kingdom = w.spawn_named("Kingdom")?;

        w.add_pair(room, located_in, tower)?;
        w.add_pair(tower, located_in, city)?;
        w.add_pair(city, located_in, kingdom)?;

        assert!(w.has_transitive(room, located_in, tower)?);
        assert!(w.has_transitive(room, located_in, city)?);
        assert!(w.has_transitive(room, located_in, kingdom)?);
        assert!(!w.has_transitive(kingdom, located_in, room)?);
        w.verify_invariants()?;
    }
    Ok(())
}

#[test]
fn cached_queries_incremental_sync_and_reactive_observers() -> Result<(), TestErr> {
    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;
        let pos_id = w.register_copy_component::<Pos>("Pos")?;
        let vel_id = w.register_copy_component::<Vel>("Vel")?;
        let tag_a = w.spawn_named("TagA")?;
        let child_of = w.child_of();
        let wc = w.wildcard();

        let obs_add_pos = w.observe(EventKind::OnAdd, Id::Component(pos_id))?;
        let obs_set_pos = w.observe(EventKind::OnSet, Id::Component(pos_id))?;
        let obs_rem_pos = w.observe(EventKind::OnRemove, Id::Component(pos_id))?;
        let obs_child_wild =
            w.observe(EventKind::OnAdd, Id::Pair(child_of, wc))?;
        let obs_capped = w.observe_with_cap(EventKind::OnSet, Id::Component(pos_id), 2)?;

        let spec = QuerySpec::new()
            .with_component(pos_id)?
            .with_component(vel_id)?;
        let mut cached_guard = guard_in(CachedQuery::new(spec), a);
        let cached = &mut cached_guard.0;

        let scanned_initial = w.sync_query(cached)?;
        assert!(scanned_initial > 0);
        assert_eq!(w.query_tables(cached)?.len(), 0);
        assert_eq!(w.sync_query(cached)?, 0);

        let p = w.spawn()?;
        let e1 = w.spawn()?;
        w.set(e1, Pos { x: 1, y: 1 })?;
        w.set(e1, Pos { x: 2, y: 2 })?;
        w.set(e1, Pos { x: 3, y: 3 })?;
        w.set(e1, Vel { dx: 1, dy: 0 })?;
        w.add_pair(e1, child_of, p)?;

        let scanned_after_e1 = w.sync_query(cached)?;
        assert!(scanned_after_e1 > 0);
        let tids1 = w.query_tables(cached)?;
        assert_eq!(tids1.len(), 2);
        let mut non_empty_1 = 0usize;
        for &tid in tids1 {
            if !w.table(tid)?.is_empty() {
                non_empty_1 = non_empty_1.strict_add(1);
            }
        }
        assert_eq!(non_empty_1, 1);
        assert_eq!(w.sync_query(cached)?, 0);

        let e2 = w.spawn()?;
        w.set(e2, Pos { x: 10, y: 20 })?;
        w.set(e2, Vel { dx: -1, dy: 1 })?;
        w.add_tag(e2, tag_a)?;
        let tids2 = w.query_tables(cached)?;
        assert_eq!(tids2.len(), 3);
        let mut non_empty_2 = 0usize;
        for &tid in tids2 {
            if !w.table(tid)?.is_empty() {
                non_empty_2 = non_empty_2.strict_add(1);
            }
        }
        assert_eq!(non_empty_2, 2);

        assert_eq!(w.observer_events(obs_add_pos).ok_or(TestErr::Missing("add"))?.len(), 2);
        assert_eq!(w.observer_events(obs_set_pos).ok_or(TestErr::Missing("set"))?.len(), 4);
        assert_eq!(w.observer_events(obs_capped).ok_or(TestErr::Missing("cap"))?.len(), 2);
        assert_eq!(w.observer_dropped_count(obs_capped), Some(2));
        assert_eq!(
            w.observer_events(obs_child_wild).ok_or(TestErr::Missing("wc"))?,
            &[Event { kind: EventKind::OnAdd, entity: e1, id: Id::Pair(child_of, p) }]
        );

        assert!(w.remove::<Pos>(e1)?);
        assert_eq!(
            w.observer_events(obs_rem_pos).ok_or(TestErr::Missing("rem"))?,
            &[Event { kind: EventKind::OnRemove, entity: e1, id: Id::Component(pos_id) }]
        );
    }
    Ok(())
}

#[test]
fn observer_callback_invoked_synchronously() -> Result<(), TestErr> {
    use blaze_own::{Rc as OwnRc, Share as _};

    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;
        let pos_id = w.register_copy_component::<Pos>("Pos")?;

        let hit = OwnRc::new_in(Cell::new(0u32), a);
        let hit_cb = hit.share();
        let cb = move |_ev: Event| {
            hit_cb.set(hit_cb.get().saturating_add(1));
        };
        let obs_id = w
            .observe_with_callback(EventKind::OnAdd, Id::Component(pos_id), cb)?;
        let e = w.spawn()?;
        w.set(e, Pos { x: 7, y: 8 })?;
        w.set(e, Pos { x: 9, y: 10 })?;
        assert_eq!(hit.get(), 1);
        assert_eq!(w.observer_events(obs_id).ok_or(TestErr::Missing("events"))?.len(), 1);
    }
    Ok(())
}

fn sys_load<'w>(world: &mut World<'w>, _alloc: Alloc<'w>) -> Result<(), EcsError> {
    if let Some(log_ent) = world.entity_by_name("Log") {
        if let Some(log) = world.get_mut::<StepLog>(log_ent)? {
            log.push(1);
        }
    }
    Ok(())
}

fn sys_integrate_pos<'w>(world: &mut World<'w>, alloc: Alloc<'w>) -> Result<(), EcsError> {
    with alloc = alloc {
        let pos_id =
            world.component_id::<Pos>().ok_or(EcsError::UnknownComponent(super::ComponentId(0)))?;
        let vel_id =
            world.component_id::<Vel>().ok_or(EcsError::UnknownComponent(super::ComponentId(1)))?;
        let spec = QuerySpec::new().with_component(pos_id)?.with_component(vel_id)?;
        {
            let mut cached = guard_in(CachedQuery::new(spec), alloc);
            let tids = world.query_tables(&mut cached.0)?;
            for &tid in tids {
                let tbl = world.table_mut(tid)?;
                let (positions, velocities) = tbl.columns_1_mut_1_ref::<Pos, Vel>(pos_id, vel_id)?;
                for (p, v) in positions.iter_mut().zip(velocities.iter()) {
                    p.integrate(v);
                }
            }
        }
        if let Some(log_ent) = world.entity_by_name("Log") {
            if let Some(log) = world.get_mut::<StepLog>(log_ent)? {
                log.push(2);
            }
        }
        Ok(())
    }
}

fn sys_regen_health<'w>(world: &mut World<'w>, alloc: Alloc<'w>) -> Result<(), EcsError> {
    with alloc = alloc {
        let hp_id = world
            .component_id::<Health>()
            .ok_or(EcsError::UnknownComponent(super::ComponentId(2)))?;
        let spec = QuerySpec::new().with_component(hp_id)?;
        {
            let mut cached = guard_in(CachedQuery::new(spec), alloc);
            let tids = world.query_tables(&mut cached.0)?;
            for &tid in tids {
                let tbl = world.table_mut(tid)?;
                let hps = tbl.column_mut::<Health>(hp_id)?;
                for h in hps.iter_mut() {
                    h.0 = h.0.strict_add(1);
                }
            }
        }
        if let Some(log_ent) = world.entity_by_name("Log") {
            if let Some(log) = world.get_mut::<StepLog>(log_ent)? {
                log.push(3);
            }
        }
        Ok(())
    }
}

fn sys_store<'w>(world: &mut World<'w>, _alloc: Alloc<'w>) -> Result<(), EcsError> {
    if let Some(log_ent) = world.entity_by_name("Log") {
        if let Some(log) = world.get_mut::<StepLog>(log_ent)? {
            log.push(4);
        }
    }
    Ok(())
}

#[test]
fn phased_pipeline_scheduling_batches_and_conflict_detection() -> Result<(), TestErr> {
    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;
        let pos_id = w.register_copy_component::<Pos>("Pos")?;
        let vel_id = w.register_copy_component::<Vel>("Vel")?;
        let hp_id = w.register_copy_component::<Health>("Health")?;
        let _log_id = w.register_copy_component::<StepLog>("StepLog")?;

        let log_ent = w.spawn_named("Log")?;
        w.set(log_ent, StepLog { order: [0; 8], len: 0 })?;

        let e = w.spawn()?;
        w.set(e, Pos { x: 10, y: 20 })?;
        w.set(e, Vel { dx: 3, dy: -2 })?;
        w.set(e, Health(50))?;

        let mut pipe_guard = guard_in(Pipeline::new(), a);
        let pipe = &mut pipe_guard.0;

        let bad = SystemDesc::new("bad", Phase::OnUpdate, sys_load)
            .read(Id::Component(pos_id))?
            .write(Id::Component(pos_id))?;
        assert_eq!(
            pipe.add_system(bad),
            Err(EcsError::SystemAccessConflict { system: "bad", id: Id::Component(pos_id) })
        );

        let _ = pipe.add_system(
            SystemDesc::new("store", Phase::OnStore, sys_store)
                .read(Id::Component(pos_id))?,
        )?;

        let _ = pipe.add_system(
            SystemDesc::new("integrate", Phase::OnUpdate, sys_integrate_pos)
                .write(Id::Component(pos_id))?
                .read(Id::Component(vel_id))?,
        )?;

        let _ = pipe.add_system(
            SystemDesc::new("regen", Phase::OnUpdate, sys_regen_health)
                .write(Id::Component(hp_id))?,
        )?;

        let _ = pipe.add_system(
            SystemDesc::new("post_pos_reader", Phase::OnUpdate, sys_load)
                .read(Id::Component(pos_id))?,
        )?;

        let _ = pipe.add_system(SystemDesc::new("load", Phase::OnLoad, sys_load))?;

        let schedule_guard = guard_in(pipe.batches()?, a);
        let schedule = &schedule_guard.0;
        assert_eq!(schedule.phases.len(), 3);
        assert_eq!(schedule.phases.as_slice().get(0).ok_or(TestErr::Missing("p0"))?.phase, Phase::OnLoad);
        let update_sched = schedule.phases.as_slice().get(1).ok_or(TestErr::Missing("p1"))?;
        assert_eq!(update_sched.phase, Phase::OnUpdate);
        let update_batches = schedule.phase_batches(update_sched);
        assert_eq!(update_batches.len(), 2);
        assert_eq!(schedule.batch_systems(&update_batches[0]).len(), 2);
        assert_eq!(schedule.batch_systems(&update_batches[1]).len(), 1);
        assert_eq!(schedule.phases.as_slice().get(2).ok_or(TestErr::Missing("p2"))?.phase, Phase::OnStore);

        pipe.run_tick(w)?;
        assert_eq!(w.get::<Pos>(e)?, Some(&Pos { x: 13, y: 18 }));
        assert_eq!(w.get::<Health>(e)?, Some(&Health(51)));
        let log = *w.get::<StepLog>(log_ent)?.ok_or(TestErr::Missing("step log"))?;
        assert_eq!(log.order.get(..log.len), Some(&[1u8, 2, 3, 1, 4][..]));
    }
    Ok(())
}

#[test]
fn snapshot_tab_is_deterministic_and_complete() -> Result<(), EcsError> {
    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;
        let _pos =
            w.register_copy_component_with_schema::<Pos>("Pos", 0xCAFE_BABE_0000_0001)?;
        let _vel = w.register_copy_component::<Vel>("Vel")?;

        let ship = w.spawn_prefab("Ship")?;
        w.set(ship, Pos { x: 0, y: 0 })?;
        let s1 = w.instantiate(ship)?;
        w.set(s1, Vel { dx: 5, dy: 0 })?;

        let snap1_guard = guard_in(w.snapshot_tab()?, a);
        let snap1 = &snap1_guard.0;
        let snap2_guard = guard_in(w.snapshot_tab()?, a);
        let snap2 = &snap2_guard.0;
        assert_eq!(snap1.as_str(), snap2.as_str());
        assert!(snap1.as_str().starts_with("# blaze-ecs snapshot\n"));
        assert!(snap1.as_str().contains("0\tPos\t0xcafebabe00000001\ttrue\n"));
        assert!(snap1.as_str().contains("1\tVel\t-\ttrue\n"));
        assert!(snap1.as_str().contains("[Pos, #Prefab]\n"));
        assert!(snap1.as_str().contains("[Pos, Vel, (IsA, Ship)]\n"));
    }
    Ok(())
}

// -----------------------------------------------------------------------------
// Reference Oracle + `blaze_sim` Property Test & Planted-Bug Control
// -----------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct RefEntity {
    alive: bool,
    pos: Option<Pos>,
    hp: Option<Health>,
    parent: Option<Entity>,
    isa: Option<Entity>,
}

struct RefWorld {
    entities: CapFlatMap<Entity, RefEntity>,
}

impl<'a> blaze_own::DropWith<Alloc<'a>> for RefWorld {
    fn drop_with(self, alloc: Alloc<'a>) {
        blaze_own::DropWith::drop_with(self.entities, alloc);
    }
}

impl RefWorld {
    fn new() -> Self {
        Self { entities: CapFlatMap::new() }
    }

    fn get_inherited_hp(&self, start: Entity) -> Option<Health> {
        let mut cur = start;
        for _ in 0..64 {
            let rec = self.entities.get(&cur)?;
            if !rec.alive {
                return None;
            }
            if let Some(hp) = rec.hp {
                return Some(hp);
            }
            cur = rec.isa?;
        }
        None
    }

    fn child_of_creates_cycle(&self, child: Entity, parent: Entity) -> bool {
        if child == parent {
            return true;
        }
        let mut cur = parent;
        for _ in 0..64 {
            let Some(rec) = self.entities.get(&cur) else {
                return false;
            };
            if !rec.alive {
                return false;
            }
            let Some(next) = rec.parent else {
                return false;
            };
            if next == child {
                return true;
            }
            cur = next;
        }
        false
    }

    fn isa_creates_cycle(&self, child: Entity, target: Entity) -> bool {
        if child == target {
            return true;
        }
        let mut cur = target;
        for _ in 0..64 {
            let Some(rec) = self.entities.get(&cur) else {
                return false;
            };
            if !rec.alive {
                return false;
            }
            let Some(next) = rec.isa else {
                return false;
            };
            if next == child {
                return true;
            }
            cur = next;
        }
        false
    }

    fn despawn_cascade(&mut self, root: Entity) using alloc: Alloc<'_> {
        let mut queue = cap::Vec::<Entity>::new();
        queue.push(root);
        let mut head = 0usize;
        while let Some(&cur) = queue.as_slice().get(head) {
            head = head.strict_add(1);
            if let Some(rec) = self.entities.get_mut(&cur) {
                if !rec.alive {
                    continue;
                }
                rec.alive = false;
                rec.pos = None;
                rec.hp = None;
                rec.parent = None;
                rec.isa = None;
            }
            let mut kids = cap::Vec::<Entity>::new();
            for (&e, rec) in self.entities.iter() {
                if rec.alive && rec.parent == Some(cur) {
                    kids.push(e);
                }
            }
            for &k in kids.as_slice() {
                queue.push(k);
            }
            kids.free();
        }
        queue.free();

        let mut dead_isa_holders = cap::Vec::<Entity>::new();
        for (&e, rec) in self.entities.iter() {
            if rec.alive {
                if let Some(target) = rec.isa {
                    if !self.entities.get(&target).is_some_and(|t| t.alive) {
                        dead_isa_holders.push(e);
                    }
                }
            }
        }
        for &e in dead_isa_holders.as_slice() {
            if let Some(rec) = self.entities.get_mut(&e) {
                rec.isa = None;
            }
        }
        dead_isa_holders.free();
    }
}

fn run_ecs_model_case(tape: &blaze_sim::Tape, plant_skip_swap_row: bool) -> Result<(), Broke> {
    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()
            .map_err(|e| Broke::Oracle(
                blaze_own::text::format(a, format_args!("world init failed: {e}"))
                    .as_str()
                    .into(),
            ))?, a);
        run_ecs_model_body(tape, plant_skip_swap_row, &mut world.0, a)
    }
}

fn run_ecs_model_body(
    tape: &blaze_sim::Tape,
    plant_skip_swap_row: bool,
    world: &mut World<'static>,
    a: Alloc<'static>,
) -> Result<(), Broke>
using alloc: Alloc<'static> {
    world.set_plant_skip_swap_row_update(plant_skip_swap_row);
    let _pos_id = world
        .register_copy_component::<Pos>("Pos")
        .map_err(|e| Broke::Oracle(
            blaze_own::text::format(a, format_args!("reg Pos: {e}"))
                .as_str()
                .into(),
        ))?;
    let _hp_id = world
        .register_copy_component::<Health>("Health")
        .map_err(|e| Broke::Oracle(
            blaze_own::text::format(a, format_args!("reg Health: {e}"))
                .as_str()
                .into(),
        ))?;

    let child_of = world.child_of();
    let is_a = world.is_a();

    let mut model = guard_in(RefWorld::new(), a);
    let ref_world = &mut model.0;
    let mut seen = guard_in(cap::Vec::<Entity>::new(), a);
    let history = &mut seen.0;

    let steps = usize::try_from(tape.int_in(4..=48, "steps")).unwrap_or(8);
    let mut outcome: Result<(), Broke> = Ok(());

    'outer: for _ in 0..steps {
        let op = tape.below(8, "op");
        match op {
            0 => {
                let e = match world.spawn() {
                    Ok(e) => e,
                    Err(er) => {
                        outcome = Err(Broke::Oracle(
                            blaze_own::text::format(a, format_args!("spawn: {er}"))
                                .as_str()
                                .into(),
                        ));
                        break 'outer;
                    }
                };
                history.push(e);
                assert!(matches!(ref_world.entities.try_insert(
                    e,
                    RefEntity { alive: true, pos: None, hp: None, parent: None, isa: None },
                ), Ok(None)));
            }
            1 => {
                if history.is_empty() {
                    continue;
                }
                let idx = usize::try_from(tape.below(u64::try_from(history.len()).unwrap_or(1), "e"))
                    .unwrap_or(0);
                let e = *history.get(idx).unwrap_or(&Entity::NULL);
                let x = i32::try_from(tape.int_in(-50..=50, "x")).unwrap_or(0);
                let y = i32::try_from(tape.int_in(-50..=50, "y")).unwrap_or(0);
                let res = world.set(e, Pos { x, y });
                let alive = ref_world.entities.get(&e).is_some_and(|r| r.alive);
                if alive {
                    if let Err(er) = res {
                        outcome = Err(Broke::Oracle(
                            blaze_own::text::format(a, format_args!("set Pos: {er}"))
                                .as_str()
                                .into(),
                        ));
                        break 'outer;
                    }
                    if let Some(r) = ref_world.entities.get_mut(&e) {
                        r.pos = Some(Pos { x, y });
                    }
                } else if res != Err(EcsError::DeadEntity(e)) {
                    outcome =
                        Err(Broke::Oracle("dead entity set Pos did not return DeadEntity".into()));
                    break 'outer;
                }
            }
            2 => {
                if history.is_empty() {
                    continue;
                }
                let idx = usize::try_from(tape.below(u64::try_from(history.len()).unwrap_or(1), "e"))
                    .unwrap_or(0);
                let e = *history.get(idx).unwrap_or(&Entity::NULL);
                let hp = i32::try_from(tape.int_in(1..=200, "hp")).unwrap_or(1);
                let res = world.set(e, Health(hp));
                let alive = ref_world.entities.get(&e).is_some_and(|r| r.alive);
                if alive {
                    if let Err(er) = res {
                        outcome =
                            Err(Broke::Oracle(
                                blaze_own::text::format(a, format_args!("set Health: {er}"))
                                    .as_str()
                                    .into(),
                            ));
                        break 'outer;
                    }
                    if let Some(r) = ref_world.entities.get_mut(&e) {
                        r.hp = Some(Health(hp));
                    }
                } else if res != Err(EcsError::DeadEntity(e)) {
                    outcome = Err(Broke::Oracle(
                        "dead entity set Health did not return DeadEntity".into(),
                    ));
                    break 'outer;
                }
            }
            3 => {
                if history.is_empty() {
                    continue;
                }
                let idx = usize::try_from(tape.below(u64::try_from(history.len()).unwrap_or(1), "e"))
                    .unwrap_or(0);
                let e = *history.get(idx).unwrap_or(&Entity::NULL);
                let res = world.remove::<Pos>(e);
                let alive = ref_world.entities.get(&e).is_some_and(|r| r.alive);
                if alive {
                    let removed = match res {
                        Ok(r) => r,
                        Err(er) => {
                            outcome =
                                Err(Broke::Oracle(
                                    blaze_own::text::format(a, format_args!("remove Pos: {er}"))
                                        .as_str()
                                        .into(),
                                ));
                            break 'outer;
                        }
                    };
                    let expected = ref_world.entities.get(&e).is_some_and(|r| r.pos.is_some());
                    if removed != expected {
                        outcome = Err(Broke::Oracle("remove Pos bool mismatch".into()));
                        break 'outer;
                    }
                    if let Some(r) = ref_world.entities.get_mut(&e) {
                        r.pos = None;
                    }
                } else if res != Err(EcsError::DeadEntity(e)) {
                    outcome = Err(Broke::Oracle(
                        "dead entity remove Pos did not return DeadEntity".into(),
                    ));
                    break 'outer;
                }
            }
            4 => {
                if history.is_empty() {
                    continue;
                }
                let idx = usize::try_from(tape.below(u64::try_from(history.len()).unwrap_or(1), "e"))
                    .unwrap_or(0);
                let e = *history.get(idx).unwrap_or(&Entity::NULL);
                let res = world.remove::<Health>(e);
                let alive = ref_world.entities.get(&e).is_some_and(|r| r.alive);
                if alive {
                    let removed = match res {
                        Ok(r) => r,
                        Err(er) => {
                            outcome = Err(Broke::Oracle(
                                blaze_own::text::format(a, format_args!("remove Health: {er}"))
                                    .as_str()
                                    .into(),
                            ));
                            break 'outer;
                        }
                    };
                    let expected = ref_world.entities.get(&e).is_some_and(|r| r.hp.is_some());
                    if removed != expected {
                        outcome = Err(Broke::Oracle("remove Health bool mismatch".into()));
                        break 'outer;
                    }
                    if let Some(r) = ref_world.entities.get_mut(&e) {
                        r.hp = None;
                    }
                } else if res != Err(EcsError::DeadEntity(e)) {
                    outcome = Err(Broke::Oracle(
                        "dead entity remove Health did not return DeadEntity".into(),
                    ));
                    break 'outer;
                }
            }
            5 => {
                if history.len() < 2 {
                    continue;
                }
                let n = u64::try_from(history.len()).unwrap_or(1);
                let ci = usize::try_from(tape.below(n, "c")).unwrap_or(0);
                let pi = usize::try_from(tape.below(n, "p")).unwrap_or(0);
                let c = *history.get(ci).unwrap_or(&Entity::NULL);
                let p = *history.get(pi).unwrap_or(&Entity::NULL);
                let c_alive = ref_world.entities.get(&c).is_some_and(|r| r.alive);
                let p_alive = ref_world.entities.get(&p).is_some_and(|r| r.alive);
                if !c_alive || !p_alive {
                    continue;
                }
                let would_cycle = ref_world.child_of_creates_cycle(c, p);
                let res = world.add_pair(c, child_of, p);
                if would_cycle {
                    if !matches!(res, Err(EcsError::HierarchyCycle { .. })) {
                        outcome = Err(Broke::Oracle("ChildOf cycle not rejected".into()));
                        break 'outer;
                    }
                } else {
                    if let Err(er) = res {
                        outcome =
                            Err(Broke::Oracle(
                                blaze_own::text::format(a, format_args!("add ChildOf: {er}"))
                                    .as_str()
                                    .into(),
                            ));
                        break 'outer;
                    }
                    if let Some(r) = ref_world.entities.get_mut(&c) {
                        r.parent = Some(p);
                    }
                }
            }
            6 => {
                if history.len() < 2 {
                    continue;
                }
                let n = u64::try_from(history.len()).unwrap_or(1);
                let ci = usize::try_from(tape.below(n, "c")).unwrap_or(0);
                let ti = usize::try_from(tape.below(n, "t")).unwrap_or(0);
                let c = *history.get(ci).unwrap_or(&Entity::NULL);
                let t = *history.get(ti).unwrap_or(&Entity::NULL);
                let c_alive = ref_world.entities.get(&c).is_some_and(|r| r.alive);
                let t_alive = ref_world.entities.get(&t).is_some_and(|r| r.alive);
                if !c_alive || !t_alive {
                    continue;
                }
                let old_isa = ref_world.entities.get(&c).and_then(|r| r.isa);
                if let Some(old_t) = old_isa {
                    if let Err(er) = world.remove_pair(c, is_a, old_t) {
                        outcome = Err(Broke::Oracle(
                            blaze_own::text::format(a, format_args!("rm IsA: {er}"))
                                .as_str()
                                .into(),
                        ));
                        break 'outer;
                    }
                    if let Some(r) = ref_world.entities.get_mut(&c) {
                        r.isa = None;
                    }
                }
                let would_cycle = ref_world.isa_creates_cycle(c, t);
                let res = world.add_pair(c, is_a, t);
                if would_cycle {
                    if !matches!(res, Err(EcsError::HierarchyCycle { .. })) {
                        outcome = Err(Broke::Oracle("IsA cycle not rejected".into()));
                        break 'outer;
                    }
                } else {
                    if let Err(er) = res {
                        outcome =
                            Err(Broke::Oracle(
                                blaze_own::text::format(a, format_args!("add IsA: {er}"))
                                    .as_str()
                                    .into(),
                            ));
                        break 'outer;
                    }
                    if let Some(r) = ref_world.entities.get_mut(&c) {
                        r.isa = Some(t);
                    }
                }
            }
            _ => {
                if history.is_empty() {
                    continue;
                }
                let idx = usize::try_from(tape.below(u64::try_from(history.len()).unwrap_or(1), "e"))
                    .unwrap_or(0);
                let e = *history.get(idx).unwrap_or(&Entity::NULL);
                let alive = ref_world.entities.get(&e).is_some_and(|r| r.alive);
                let res = world.despawn(e);
                if alive {
                    if let Err(er) = res {
                        outcome =
                            Err(Broke::Oracle(
                                blaze_own::text::format(a, format_args!("despawn: {er}"))
                                    .as_str()
                                    .into(),
                            ));
                        break 'outer;
                    }
                    ref_world.despawn_cascade(e);
                } else if res != Err(EcsError::DeadEntity(e)) {
                    outcome = Err(Broke::Oracle(
                        "dead entity despawn did not return DeadEntity".into(),
                    ));
                    break 'outer;
                }
            }
        }

        if let Err(er) = world.verify_invariants() {
            outcome =
                Err(Broke::Oracle(
                    blaze_own::text::format(a, format_args!("bijection invariant failed: {er}"))
                        .as_str()
                        .into(),
                ));
            break 'outer;
        }

        for &e in history.as_slice() {
            let Some(rec) = ref_world.entities.get(&e) else { continue };
            if world.is_alive(e) != rec.alive {
                outcome =
                    Err(Broke::Oracle(
                        blaze_own::text::format(a, format_args!("liveness mismatch for {e}"))
                            .as_str()
                            .into(),
                    ));
                break 'outer;
            }
            if !rec.alive {
                continue;
            }
            let got_pos = match world.get::<Pos>(e) {
                Ok(p) => p.copied(),
                Err(er) => {
                    outcome = Err(Broke::Oracle(
                        blaze_own::text::format(a, format_args!("get Pos: {er}"))
                            .as_str()
                            .into(),
                    ));
                    break 'outer;
                }
            };
            if got_pos != rec.pos {
                outcome = Err(Broke::Oracle(
                    blaze_own::text::format(a, format_args!("Pos mismatch for {e}: got {got_pos:?} vs {:?}", rec.pos))
                        .as_str()
                        .into(),
                ));
                break 'outer;
            }
            let got_hp = match world.get::<Health>(e) {
                Ok(h) => h.copied(),
                Err(er) => {
                    outcome = Err(Broke::Oracle(
                        blaze_own::text::format(a, format_args!("get Health: {er}"))
                            .as_str()
                            .into(),
                    ));
                    break 'outer;
                }
            };
            if got_hp != rec.hp {
                outcome = Err(Broke::Oracle(
                    blaze_own::text::format(a, format_args!("Health mismatch for {e}: got {got_hp:?} vs {:?}", rec.hp))
                        .as_str()
                        .into(),
                ));
                break 'outer;
            }
            let got_inherited_hp = match world.get_inherited::<Health>(e) {
                Ok(h) => h.copied(),
                Err(er) => {
                    outcome = Err(Broke::Oracle(
                        blaze_own::text::format(a, format_args!("get_inherited Health: {er}"))
                            .as_str()
                            .into(),
                    ));
                    break 'outer;
                }
            };
            let exp_inherited_hp = ref_world.get_inherited_hp(e);
            if got_inherited_hp != exp_inherited_hp {
                outcome = Err(Broke::Oracle(
                    blaze_own::text::format(a, format_args!(
                        "inherited Health mismatch for {e}: got {got_inherited_hp:?} vs {exp_inherited_hp:?}"
                    ))
                        .as_str()
                        .into(),
                ));
                break 'outer;
            }
            let got_parent = match world.parent_of(e) {
                Ok(p) => p,
                Err(er) => {
                    outcome = Err(Broke::Oracle(
                        blaze_own::text::format(a, format_args!("parent_of: {er}"))
                            .as_str()
                            .into(),
                    ));
                    break 'outer;
                }
            };
            if got_parent != rec.parent {
                outcome = Err(Broke::Oracle(
                    blaze_own::text::format(a, format_args!(
                        "ChildOf parent mismatch for {e}: got {got_parent:?} vs {:?}", rec.parent
                    ))
                        .as_str()
                        .into(),
                ));
                break 'outer;
            }
            let parents = match world.targets_of(e, child_of) {
                Ok(ps) => guard_in(ps, a),
                Err(er) => {
                    outcome = Err(Broke::Oracle(
                        blaze_own::text::format(a, format_args!("targets_of: {er}"))
                            .as_str()
                            .into(),
                    ));
                    break 'outer;
                }
            };
            if parents.0.len() > 1 {
                outcome = Err(Broke::Oracle("ChildOf exclusivity violated".into()));
                break 'outer;
            }
        }
    }

    outcome
}

#[test]
fn property_world_matches_reference_model_and_bijection() {
    let config = Config { first: 2026_1123, ..Config::cases(128) };
    blaze_sim::check(config, |tape| run_ecs_model_case(tape, false));
}

#[test]
fn the_oracle_catches_stale_entity_row_update() {
    let config = Config { first: 2026_1123, ..Config::cases(128) };
    blaze_sim::control(config, false, true, "", |tape, plant| {
        run_ecs_model_case(tape, plant)
    });
}

// -----------------------------------------------------------------------------
// Zero-String Typed Flecs 4.2 Ergonomic API Tests
// -----------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Shield(i32);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Wrapper<T>(T);

struct Alive;
struct Stunned;

struct AllyRel;
impl super::Relation for AllyRel {
    const SYMMETRIC: bool = true;
}

struct LocatedInRel;
impl super::Relation for LocatedInRel {
    const TRANSITIVE: bool = true;
}

struct BaseUnit;
impl super::Prefab for BaseUnit {
    type Parent = super::NoParent;
    type Components = (Health, Armor);

    fn components() -> Self::Components {
        (Health(100), Armor(5))
    }
}

struct DragonBoss;
impl super::Prefab for DragonBoss {
    type Parent = BaseUnit;
    type Components = (Health, Shield);

    fn components() -> Self::Components {
        (Health(500), Shield(80))
    }
}

#[test]
fn short_type_name_and_lazy_auto_registration() -> Result<(), TestErr> {
    use super::typed::short_type_name_str;

    assert_eq!(short_type_name_str("my_game::Pos"), "Pos");
    assert_eq!(short_type_name_str("bstd::ecs::tests::Health"), "Health");
    assert_eq!(short_type_name_str("foo::Bar<baz::Qux>"), "Bar<baz::Qux>");
    assert_eq!(short_type_name_str("Pos"), "Pos");
    assert_eq!(super::short_type_name::<Pos>(), "Pos");
    assert_eq!(super::short_type_name::<Health>(), "Health");
    let wrapped = super::short_type_name::<Wrapper<Pos>>();
    assert!(wrapped.starts_with("Wrapper<"));
    assert!(wrapped.ends_with('>'));

    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;

        let e = w.spawn()?;
        w.set(e, Pos { x: 4, y: 9 })?;
        let pos_id = w.component_id::<Pos>().ok_or(TestErr::Missing("Pos registered"))?;
        assert_eq!(w.component_meta(pos_id).ok_or(TestErr::Missing("meta"))?.name(), "Pos");
        assert_eq!(w.component::<Pos>()?, pos_id);

        let dead = w.spawn()?;
        w.despawn(dead)?;
        assert_eq!(w.set(dead, Damage(7)), Err(EcsError::DeadEntity(dead)));
        assert_eq!(w.component_id::<Damage>(), None);

        let dmg_id = w.register::<Damage>()?;
        assert_eq!(w.component_meta(dmg_id).ok_or(TestErr::Missing("meta"))?.name(), "Damage");
        assert_eq!(w.register::<Damage>(), Err(EcsError::ComponentAlreadyRegistered(dmg_id)));

        let arm_id = w.register_copy::<Armor>()?;
        assert!(w.component_meta(arm_id).ok_or(TestErr::Missing("meta"))?.can_copy);

        let prefab = w.spawn_prefab("Unit")?;
        w.set_copy(prefab, Pos { x: 11, y: 22 })?;
        w.set_copy(prefab, Vel { dx: 1, dy: -1 })?;
        let inst = w.instantiate(prefab)?;
        assert_eq!(w.get::<Pos>(inst)?, Some(&Pos { x: 11, y: 22 }));
        assert_eq!(w.get::<Vel>(inst)?, Some(&Vel { dx: 1, dy: -1 }));
        w.verify_invariants()?;
    }
    Ok(())
}

#[test]
fn typed_prefab_hierarchy_fluent_entity_tags_and_relations() -> Result<(), EcsError> {
    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;

        let root = w.spawn_ent()?.named("Root")?.id();
        let other = w.spawn_ent()?.named("Companion")?.id();

        let dragon = w
            .spawn_of::<DragonBoss>()?
            .with(Pos { x: 10, y: 0 })?
            .child_of(root)?
            .tag::<Alive>()?
            .relate::<AllyRel>(other)?
            .named("Smaug")?
            .id();

        assert_eq!(w.get::<Health>(dragon)?, Some(&Health(500)));
        assert_eq!(w.get::<Shield>(dragon)?, Some(&Shield(80)));
        assert_eq!(w.get::<Armor>(dragon)?, Some(&Armor(5)));
        assert_eq!(w.get::<Pos>(dragon)?, Some(&Pos { x: 10, y: 0 }));
        assert_eq!(w.entity_by_name("Smaug"), Some(dragon));

        assert_eq!(w.relation_entity::<super::ChildOf>()?, w.child_of());
        assert_eq!(w.relation_entity::<super::IsA>()?, w.is_a());
        assert_eq!(w.parent_of(dragon)?, Some(root));
        assert!(w.has_relation::<super::ChildOf>(dragon, root)?);

        assert!(w.has_tag_typed::<Alive>(dragon)?);
        assert!(!w.has_tag_typed::<Stunned>(dragon)?);
        assert!(w.remove_tag_typed::<Alive>(dragon)?);
        assert!(!w.has_tag_typed::<Alive>(dragon)?);
        let _ = w.entity_mut(dragon)?.tag::<Alive>()?;
        assert!(w.has_tag_typed::<Alive>(dragon)?);

        assert!(w.has_relation::<AllyRel>(dragon, other)?);
        assert!(w.has_relation::<AllyRel>(other, dragon)?);
        assert!(w.unrelate::<AllyRel>(dragon, other)?);
        assert!(!w.has_relation::<AllyRel>(other, dragon)?);

        let room = w.spawn()?;
        let tower = w.spawn()?;
        let city = w.spawn()?;
        w.relate::<LocatedInRel>(room, tower)?;
        w.relate::<LocatedInRel>(tower, city)?;
        assert!(w.has_transitive_relation::<LocatedInRel>(room, city)?);
        assert!(!w.has_transitive_relation::<LocatedInRel>(city, room)?);

        let mut health_count = 0usize;
        w.each::<&Health>(|_| {
            health_count = health_count.strict_add(1);
        })?;
        assert_eq!(health_count, 1);

        let bundled = w.spawn_bundle((Pos { x: 1, y: 2 }, Vel { dx: 3, dy: 4 }))?;
        assert_eq!(w.get::<Pos>(bundled)?, Some(&Pos { x: 1, y: 2 }));
        assert_eq!(w.get::<Vel>(bundled)?, Some(&Vel { dx: 3, dy: 4 }));
        w.verify_invariants()?;
    }
    Ok(())
}

#[test]
fn typed_queries_chunks_3_and_4_components_filters_and_aliasing_rejection() -> Result<(), TestErr> {
    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;

        let ally_target = w.spawn()?;

        let ship_prefab = w.spawn_prefab("ShipPrefab")?;
        w.set_copy(ship_prefab, Pos { x: 999, y: 999 })?;
        w.set_copy(ship_prefab, Vel { dx: 100, dy: 100 })?;

        let e1 = w
            .spawn_with((Pos { x: 1, y: 2 }, Vel { dx: 10, dy: 20 }))?
            .tag::<Alive>()?
            .relate::<AllyRel>(ally_target)?
            .id();

        let e2 = w
            .spawn_with((Pos { x: 5, y: 6 }, Vel { dx: 2, dy: 3 }, Health(40), Armor(7)))?
            .tag::<Alive>()?
            .id();

        let e3 = w
            .spawn_with((Pos { x: 10, y: 10 }, Vel { dx: -1, dy: -2 }, Health(80), Armor(12)))?
            .tag::<Alive>()?
            .tag::<Stunned>()?
            .id();

        w.each::<(&mut Pos, &Vel)>(|(p, v)| {
            p.integrate(v);
        })?;
        assert_eq!(w.get::<Pos>(e1)?, Some(&Pos { x: 11, y: 22 }));
        assert_eq!(w.get::<Pos>(e2)?, Some(&Pos { x: 7, y: 9 }));
        assert_eq!(w.get::<Pos>(e3)?, Some(&Pos { x: 9, y: 8 }));
        assert_eq!(w.get::<Pos>(ship_prefab)?, Some(&Pos { x: 999, y: 999 }));

        let mut chunk_tables = 0usize;
        w.each_chunk::<(&mut Pos, &Vel)>(|(ps, vs)| {
            chunk_tables = chunk_tables.strict_add(1);
            for (p, v) in ps.iter_mut().zip(vs.iter()) {
                p.integrate(v);
            }
        })?;
        assert_eq!(chunk_tables, 3);
        assert_eq!(w.get::<Pos>(e1)?, Some(&Pos { x: 21, y: 42 }));

        let mut visited_guard = guard_in(cap::Vec::new(), a);
        let visited = &mut visited_guard.0;
        w.each_with_entity::<(&Pos, &Vel)>(|ent, _| {
            visited.push(ent);
        })?;
        assert_eq!(visited.len(), 3);
        assert!(visited.as_slice().contains(&e1));
        assert!(visited.as_slice().contains(&e2));
        assert!(visited.as_slice().contains(&e3));

        w.each::<(&mut Health, &Pos, &Armor)>(|(hp, pos, arm)| {
            hp.0 = hp.0.strict_add(pos.x.strict_add(arm.0));
        })?;
        assert_eq!(w.get::<Health>(e2)?, Some(&Health(40 + 9 + 7)));
        assert_eq!(w.get::<Health>(e3)?, Some(&Health(80 + 8 + 12)));

        w.each::<(&mut Pos, &Vel, &Health, &Armor)>(|(p, v, hp, arm)| {
            p.x = p.x.strict_add(v.dx.strict_add(hp.0).strict_sub(arm.0));
        })?;
        let mut sum_x = 0i32;
        w.each::<(&Pos, &Vel, &Health, &Armor)>(|(p, _, _, _)| {
            sum_x = sum_x.strict_add(p.x);
        })?;
        assert_eq!(
            sum_x,
            w.get::<Pos>(e2)?.ok_or(TestErr::Missing("e2 position"))?.x
                .strict_add(w.get::<Pos>(e3)?.ok_or(TestErr::Missing("e3 position"))?.x)
        );

        let non_stunned_alive = w
            .query::<(&Pos, &Vel)>()
            .with_tag::<Alive>()?
            .without::<Stunned>()?
            .count()?;
        assert_eq!(non_stunned_alive, 2);

        let allied_count = w
            .query::<(&Pos, &Vel)>()
            .with_relation::<AllyRel>(ally_target)?
            .count()?;
        assert_eq!(allied_count, 1);

        let with_prefabs = w.query::<(&Pos, &Vel)>().include_prefabs().count()?;
        assert_eq!(with_prefabs, 4);

        let pos_id = w.component_id::<Pos>().ok_or(TestErr::Missing("Pos id"))?;
        assert_eq!(
            w.each::<(&mut Pos, &Pos)>(|_| {}),
            Err(EcsError::ConflictingAccess { id: Id::Component(pos_id) })
        );
        assert_eq!(
            w.each::<(&Pos, &mut Pos)>(|_| {}),
            Err(EcsError::ConflictingAccess { id: Id::Component(pos_id) })
        );
        assert_eq!(
            w.each::<(&mut Pos, &mut Pos)>(|_| {}),
            Err(EcsError::ConflictingAccess { id: Id::Component(pos_id) })
        );
        assert_eq!(
            w.each::<(&mut Pos, &Vel, &Pos)>(|_| {}),
            Err(EcsError::ConflictingAccess { id: Id::Component(pos_id) })
        );
        assert_eq!(
            w.each::<(&mut Pos, &Vel, &Health, &Pos)>(|_| {}),
            Err(EcsError::ConflictingAccess { id: Id::Component(pos_id) })
        );

        let mut dup_read_hits = 0usize;
        w.each::<(&Pos, &Pos)>(|(x, y)| {
            assert_eq!(x, y);
            dup_read_hits = dup_read_hits.strict_add(1);
        })?;
        assert_eq!(dup_read_hits, 3);
        w.verify_invariants()?;
    }
    Ok(())
}

fn sys_typed_move<'w>(world: &mut World<'w>, alloc: Alloc<'w>) -> Result<(), EcsError> {
    with alloc = alloc {
        world.each::<(&mut Pos, &Vel)>(|(p, v)| {
            p.integrate(v);
        })
    }
}

fn sys_typed_heal<'w>(world: &mut World<'w>, alloc: Alloc<'w>) -> Result<(), EcsError> {
    with alloc = alloc {
        world.each::<&mut Health>(|hp| {
            hp.0 = hp.0.strict_add(5);
        })
    }
}

fn sys_typed_audit<'w>(world: &mut World<'w>, alloc: Alloc<'w>) -> Result<(), EcsError> {
    with alloc = alloc {
        let mut checksum = 0i32;
        world.each::<(&Pos, &Health)>(|(p, hp)| {
            checksum = checksum.strict_add(p.x.strict_add(p.y).strict_add(hp.0));
        })?;
        if let Some(sink) = world.entity_by_name("AuditSink") {
            world.set(sink, Damage(checksum))?;
        }
        Ok(())
    }
}

#[test]
fn typed_pipeline_add_query_automatic_disjoint_batching() -> Result<(), TestErr> {
    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;

        let e = w
            .spawn_with((Pos { x: 1, y: 2 }, Vel { dx: 4, dy: 6 }, Health(20)))?
            .id();
        let sink = w.spawn_named("AuditSink")?;

        let mut pipe_guard = guard_in(Pipeline::new(), a);
        let pipe = &mut pipe_guard.0;

        let pos_id = w.component_id::<Pos>().ok_or(TestErr::Missing("Pos id"))?;
        assert_eq!(
            pipe.add_query::<(&mut Pos, &Pos)>(w, Phase::OnUpdate, "bad", sys_typed_move),
            Err(EcsError::ConflictingAccess { id: Id::Component(pos_id) })
        );

        let _ = pipe.add_query::<(&mut Pos, &Vel)>(w, Phase::OnUpdate, "move", sys_typed_move)?;
        let _ = pipe.add_query::<&mut Health>(w, Phase::OnUpdate, "heal", sys_typed_heal)?;
        let _ = pipe.add_query::<(&Pos, &Health)>(w, Phase::OnUpdate, "audit", sys_typed_audit)?;

        let schedule_guard = guard_in(pipe.batches()?, a);
        let schedule = &schedule_guard.0;
        assert_eq!(schedule.phases.len(), 1);
        let update = schedule.phases.as_slice().get(0).ok_or(TestErr::Missing("OnUpdate"))?;
        let update_batches = schedule.phase_batches(update);
        assert_eq!(update_batches.len(), 2);
        assert_eq!(schedule.batch_systems(&update_batches[0]).len(), 2);
        assert_eq!(schedule.batch_systems(&update_batches[1]).len(), 1);

        pipe.run_tick(w)?;
        assert_eq!(w.get::<Pos>(e)?, Some(&Pos { x: 5, y: 8 }));
        assert_eq!(w.get::<Health>(e)?, Some(&Health(25)));
        assert_eq!(w.get::<Damage>(sink)?, Some(&Damage(5 + 8 + 25)));
    }
    Ok(())
}

#[test]
fn change_ticks_set_if_changed_and_reverse_relation_indices() -> Result<(), EcsError> {
    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;
        let e1 = w.spawn_named("e1")?;
        let e2 = w.spawn_named("e2")?;
        let parent = w.spawn_named("parent")?;
        let prefab = w.spawn_prefab("BtnStyle")?;

        w.set_copy(prefab, Health(100))?;
        w.add_pair(e1, w.child_of(), parent)?;
        w.add_pair(e2, w.child_of(), parent)?;
        w.add_pair(e1, w.is_a(), prefab)?;
        let e3 = w.instantiate(prefab)?;

        assert_eq!(w.children_slice(parent), &[e1, e2]);
        assert_eq!(w.isa_dependents_slice(prefab), &[e1, e3]);

        let t0 = w.tick();
        assert!(w.set_copy_if_changed(e1, Pos { x: 1, y: 2 })?);
        assert!(w.set_copy_if_changed(e2, Pos { x: 3, y: 4 })?);
        assert!(w.changed_since::<Pos>(e1, 0)?);

        let t1 = w.advance_tick();
        assert!(!w.set_copy_if_changed(e1, Pos { x: 1, y: 2 })?);
        assert!(w.set_copy_if_changed(e2, Pos { x: 9, y: 4 })?);

        let mut changed_guard = guard_in(cap::Vec::new(), a);
        let changed = &mut changed_guard.0;
        w.each_changed::<Pos>(t0, |e, _| {
            changed.push(e);
        })?;
        assert_eq!(changed.as_slice(), &[e2], "only e2 changed after t0 (t1={t1})");

        w.despawn(e1)?;
        assert_eq!(w.children_slice(parent), &[e2]);
        assert_eq!(w.isa_dependents_slice(prefab), &[e3]);
    }
    Ok(())
}

#[test]
fn glitch_free_push_pull_signals_memos_diamonds_and_incremental_aggregates() -> Result<(), EcsError> {
    use crate::reactive::{IncrementalCount, IncrementalFilter, ReactiveGraph};

    let a = alloc();
    with alloc = a {
        let mut g_guard = guard_in(ReactiveGraph::new(), a);
        let g = &mut g_guard.0;
        let sig_a = g.signal(2i32)?;
        let flag = g.signal(true)?;
        let other = g.signal(100i32)?;

        let b = g.memo(move |cx| cx.val(sig_a) % 2)?;
        let c = g.memo(move |cx| cx.val(sig_a).strict_mul(2))?;
        let d = g
            .memo(move |cx| {
                if cx.val(flag) {
                    cx.memo_val(b).strict_add(cx.memo_val(c))
                } else {
                    cx.val(other)
                }
            })?;

        let parity_memo = g.memo(move |cx| cx.memo_val(b) == 0)?;

        assert_eq!(g.get_memo(d)?.copied(), Some(4));
        assert_eq!(g.get_memo(parity_memo)?.copied(), Some(true));

        let evals_before = g.memo_evals;
        assert!(!g.set(sig_a, 2)?);
        assert_eq!(g.memo_evals, evals_before);

        let evals_before_even = g.memo_evals;
        assert!(g.set(sig_a, 4)?);
        assert_eq!(g.get_memo(parity_memo)?.copied(), Some(true));
        assert_eq!(g.memo_evals.strict_sub(evals_before_even), 1);

        assert_eq!(g.get_memo(d)?.copied(), Some(8));

        assert!(g.set(flag, false)?);
        assert_eq!(g.get_memo(d)?.copied(), Some(100));
        let evals_before_a = g.memo_evals;
        assert!(g.set(sig_a, 99)?);
        assert_eq!(g.get_memo(d)?.copied(), Some(100));
        assert_eq!(g.memo_evals, evals_before_a, "unsubscribed branch must not recompute d");

        let mut unread_guard = guard_in(IncrementalCount::<u32>::new(g)?, a);
        let unread = &mut unread_guard.0;
        let mut filt_guard = guard_in(IncrementalFilter::<u32>::new(g)?, a);
        let filt = &mut filt_guard.0;
        let unread_sig = unread.signal();
        let double_unread = g.memo(move |cx| cx.val(unread_sig).strict_mul(2))?;

        assert!(unread.upsert(g, 1, true)?);
        assert!(unread.upsert(g, 2, true)?);
        assert!(!unread.upsert(g, 2, true)?);
        assert_eq!(g.get_memo(double_unread)?.copied(), Some(4));
        assert!(unread.upsert(g, 1, false)?);
        assert_eq!(unread.count(), 1);
        assert_eq!(g.get_memo(double_unread)?.copied(), Some(2));

        assert!(filt.set_match(g, 10, true)?);
        assert!(filt.set_match(g, 20, true)?);
        assert_eq!(filt.len(), 2);
        assert!(filt.set_match(g, 10, false)?);
        assert_eq!(filt.matched(), &[20]);
    }
    Ok(())
}

#[test]
fn flecs_4_2_dont_fragment_ordered_children_and_traversable_traits() -> Result<(), EcsError> {
    struct HoverTag;
    struct InspectsRel;
    impl crate::Relation for InspectsRel {
        const EXCLUSIVE: bool = true;
        const DONT_FRAGMENT: bool = true;
    }
    struct DependsRel;
    impl crate::Relation for DependsRel {
        const TRAVERSABLE: bool = true;
        const DONT_FRAGMENT: bool = true;
    }

    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;
        let _ = w.mark_tag_dont_fragment::<HoverTag>()?;

        let e1 = w.spawn_named("row1")?;
        let e2 = w.spawn_named("row2")?;
        let e3 = w.spawn_named("row3")?;
        let parent = w.spawn_named("list")?;
        w.set_copy(e1, Pos { x: 1, y: 1 })?;
        w.set_copy(e2, Pos { x: 2, y: 2 })?;

        let (t_before, row_before) = w.entity_table(e1)?;
        let tables_before = w.table_count();

        w.add_tag_typed::<HoverTag>(e1)?;
        assert!(w.has_tag_typed::<HoverTag>(e1)?);
        assert_eq!(w.entity_table(e1)?, (t_before, row_before));
        assert_eq!(w.table_count(), tables_before, "DontFragment tag creates 0 new tables");

        w.relate::<InspectsRel>(e1, e2)?;
        assert!(w.has_relation::<InspectsRel>(e1, e2)?);
        w.relate::<InspectsRel>(e1, e3)?;
        assert!(!w.has_relation::<InspectsRel>(e1, e2)?);
        assert!(w.has_relation::<InspectsRel>(e1, e3)?);
        assert_eq!(w.entity_table(e1)?, (t_before, row_before));

        w.relate::<DependsRel>(e1, e2)?;
        w.relate::<DependsRel>(e2, e3)?;
        assert!(w.relate::<DependsRel>(e3, e1).is_err(), "Traversable/Acyclic rejects cycle");
        let chain_guard = guard_in(w.traverse_up::<DependsRel>(e1)?, a);
        let chain = &chain_guard.0;
        assert_eq!(chain.as_slice(), &[e2, e3]);

        w.relate::<crate::ChildOf>(e1, parent)?;
        w.relate::<crate::ChildOf>(e2, parent)?;
        w.relate::<crate::ChildOf>(e3, parent)?;
        assert_eq!(w.children_slice(parent), &[e1, e2, e3]);
        w.set_child_order(parent, &[e3, e1, e2])?;
        assert_eq!(w.children_slice(parent), &[e3, e1, e2]);
    }
    Ok(())
}

// -----------------------------------------------------------------------------
// Flecs 4.2 Complete Primitive Parity Causal Tests (Rule 23 + `blaze-sim` DST)
// -----------------------------------------------------------------------------

#[test]
fn flecs_4_2_parent_component_storage_1000_nodes_zero_fragmentation() -> Result<(), TestErr> {
    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;
        let pos_cid = w.register_copy::<Pos>()?;

        // Pre-warm the single `[Pos, Parent, ParentDepth]` archetype on the first node so we can
        // prove that nesting 999 more distinct parents creates ZERO additional archetype tables!
        let root = w.spawn()?;
        w.set_copy(root, Pos { x: 0, y: 0 })?;

        let first_child = w.spawn()?;
        w.set_copy(first_child, Pos { x: 1, y: 0 })?;
        w.set_parent(first_child, root)?;

        let tables_after_first = w.table_count();
        let (shared_tid, _) = w.entity_table(first_child)?;

        // Build 998 more nested nodes (1,000 total entities across deep chains + wide branches).
        let mut nodes_guard = guard_in(cap::Vec::<Entity>::new(), a);
        let nodes = &mut nodes_guard.0;
        nodes.try_push(root).map_err(|r| EcsError::Alloc(r.why))?;
        nodes.try_push(first_child).map_err(|r| EcsError::Alloc(r.why))?;
        for i in 2usize..1000 {
            let e = w.spawn()?;
            let x = i32::try_from(i)?;
            w.set_copy(e, Pos { x, y: 0 })?;
            let parent = nodes.as_slice()[i / 2];
            w.set_parent(e, parent)?;
            nodes.try_push(e).map_err(|r| EcsError::Alloc(r.why))?;
        }

        // Rule-23 causal assertion: ALL 999 parented entities share ONE archetype table!
        assert_eq!(
            w.table_count(),
            tables_after_first,
            "1,000 nested Parent entities must create 0 extra archetype tables"
        );
        for &child in &nodes.as_slice()[1..] {
            let (tid, _) = w.entity_table(child)?;
            assert_eq!(tid, shared_tid);
        }

        // Verify exact ParentDepth and topological parent-before-child `query_parent_cascade`.
        let leaf = nodes.as_slice()[999];
        assert!(w.parent_depth_of(leaf)? >= 8);
        assert_eq!(w.parent_children_slice(root).len(), 2);

        // Cycle rejection on `set_parent`.
        assert!(matches!(
            w.set_parent(root, leaf),
            Err(EcsError::HierarchyCycle { .. })
        ));

        let spec_guard = guard_in(QuerySpec::new().with_component(pos_cid)?.cascade_parent(), a);
        let spec = &spec_guard.0;
        let ordered_guard = guard_in(w.query_parent_cascade(spec)?, a);
        let ordered = &ordered_guard.0;
        assert_eq!(ordered.len(), 1000);
        assert_eq!(ordered.as_slice()[0], root);

        // Verify topological invariant: every node appears strictly AFTER its Parent!
        let mut pos_in_order_guard = guard_in(CapFlatMap::<Entity, usize>::new(), a);
        let pos_in_order = &mut pos_in_order_guard.0;
        for (idx, &e) in ordered.as_slice().iter().enumerate() {
            assert!(matches!(pos_in_order.try_insert(e, idx), Ok(None)));
        }
        for &e in &nodes.as_slice()[1..] {
            let p = w.get::<Parent>(e)?.ok_or(TestErr::Missing("parent"))?.0;
            assert!(
                pos_in_order.get(&p).ok_or(TestErr::Missing("parent index"))?
                    < pos_in_order.get(&e).ok_or(TestErr::Missing("child index"))?,
                "parent must precede child in cascade_parent order"
            );
        }

        // Reparenting subtree updates descendant depths cleanly.
        let branch = nodes.as_slice()[2];
        let old_depth = w.parent_depth_of(branch)?;
        w.set_parent(branch, first_child)?;
        assert_eq!(w.parent_depth_of(branch)?, old_depth.strict_add(1));

        // Despawning root cascades through `Parent` children index to despawn all 1,000 nodes.
        w.despawn(root)?;
        assert!(!w.is_alive(leaf));
        assert!(!w.is_alive(first_child));
        w.verify_invariants()?;
    }
    Ok(())
}

#[test]
fn resolved_slot_iteration_borrows_names_and_preserves_generations() -> Result<(), EcsError> {
    let a = alloc();
    with alloc = a {
        let root = Entity::from_parts(1, 1);
        let body = Entity::from_parts(2, 8);
        let title = Entity::from_parts(3, 17);
        const fn empty_tree(root: Entity) -> super::TreeInstance {
            super::TreeInstance { root, entities: cap::Vec::new(), slots: CapFlatMap::new() }
        }
        let mut inst_guard = guard_in(empty_tree(root), a);
        let inst = &mut inst_guard.0;
        assert_eq!(inst.slots().len(), 0);
        inst.entities.push(root);
        for (key, child) in [("title", title), ("body", body)] {
            inst.entities.push(child);
            let name = blaze_own::cap::String::try_from_str(key)?;
            assert_eq!(super::guarded::insert_linear_key(&mut inst.slots, name, child)?, None);
        }
        assert_eq!(inst.slots().len(), 2);
        assert!(inst.slots().eq([("body", body), ("title", title)]));
    }
    Ok(())
}

#[test]
fn flecs_4_2_prefab_slots_tree_spawner_on_instantiate_and_reactive_templates() -> Result<(), TestErr> {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct ThemeProp {
        accent: u32,
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct Tint(u32);

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct SharedStyle(u32);

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct PrefabEditorNote(u32);

    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;
        let _ = w.register_copy::<ThemeProp>()?;
        let _ = w.register_copy::<Tint>()?;
        let _ = w.register_copy::<SharedStyle>()?;
        let _ = w.register_copy::<PrefabEditorNote>()?;

        // Configure Flecs 4.2 `OnInstantiate::{Copy, Inherit, DontInherit}` policies!
        w.set_on_instantiate::<ThemeProp>(OnInstantiate::Copy)?;
        w.set_on_instantiate::<SharedStyle>(OnInstantiate::Inherit)?;
        w.set_on_instantiate::<PrefabEditorNote>(OnInstantiate::DontInherit)?;

        // Base multi-level prefab tree: `PanelPrefab` -> slot("header"), slot("body") -> slot("title")
        let panel = w.spawn_prefab("PanelPrefab")?;
        w.set_copy(panel, ThemeProp { accent: 0xAA_00_FF })?;
        w.set_copy(panel, SharedStyle(77))?;
        w.set_copy(panel, PrefabEditorNote(999))?;

        let header = w.spawn_prefab("PanelHeader")?;
        w.set_parent(header, panel)?;
        w.add_slot(header, panel, "header")?;

        let body = w.spawn_prefab("PanelBody")?;
        w.set_parent(body, panel)?;
        w.add_slot(body, panel, "body")?;
        w.set_copy(body, Tint(0))?;

        let title = w.spawn_prefab("HeaderTitle")?;
        w.set_parent(title, header)?;
        w.add_slot(title, panel, "title")?;

        // Reactive Template rule: whenever `ThemeProp` changes on a `PanelPrefab` instance,
        // automatically compute and push `Tint(prop.accent)` onto its `"body"` slot!
        w.bind_template::<ThemeProp, Tint, _>(panel, "body", |p| Tint(p.accent))?;

        // Prefab Variant inheriting from `PanelPrefab` with overridden default `ThemeProp`.
        let dark_panel = w.spawn_prefab("DarkPanelPrefab")?;
        w.add_pair(dark_panel, w.is_a(), panel)?;
        w.set_copy(dark_panel, ThemeProp { accent: 0x11_22_33 })?;

        // Compile & instantiate recursive prefab tree in one fast pass!
        let spawner_nodes = w.compile_tree_spawner(panel)?.node_count();
        assert_eq!(spawner_nodes, 4);

        let inst_guard = guard_in(w.instantiate_tree(panel)?, a);
        let inst = &inst_guard.0;
        assert_eq!(inst.len(), 4);
        let body_inst = inst.slot("body").ok_or(TestErr::Missing("body slot"))?;
        let header_inst = inst.slot("header").ok_or(TestErr::Missing("header slot"))?;
        let title_inst = inst.slot("title").ok_or(TestErr::Missing("title slot"))?;
        assert_eq!(inst.slots().len(), 3);
        assert!(inst.slots().eq([("body", body_inst), ("header", header_inst), ("title", title_inst)]));
        assert_eq!(w.slot(inst.root, "body"), Some(body_inst));
        assert_eq!(w.get::<Parent>(title_inst)?, Some(&Parent(header_inst)));

        // Verify `OnInstantiate` policies:
        // - Copy: ThemeProp copied directly onto `inst.root`
        assert_eq!(w.get::<ThemeProp>(inst.root)?, Some(&ThemeProp { accent: 0xAA_00_FF }));
        // - Inherit: SharedStyle NOT copied onto `inst.root`, read via `get_inherited`!
        assert_eq!(w.get::<SharedStyle>(inst.root)?, None);
        assert_eq!(w.get_inherited::<SharedStyle>(inst.root)?, Some(&SharedStyle(77)));
        // - DontInherit: PrefabEditorNote neither copied nor inherited!
        assert_eq!(w.get::<PrefabEditorNote>(inst.root)?, None);
        assert_eq!(w.get_inherited::<PrefabEditorNote>(inst.root)?, None);

        // Reactive template evaluated on instantiation!
        assert_eq!(w.get::<Tint>(body_inst)?, Some(&Tint(0xAA_00_FF)));

        // Mutating `ThemeProp` on `inst.root` reactively propagates updated `Tint` to `body_inst`!
        w.set_copy(inst.root, ThemeProp { accent: 0xFF_66_00 })?;
        assert_eq!(w.get::<Tint>(body_inst)?, Some(&Tint(0xFF_66_00)));

        // Prefab Variant inherits the tree structure + reactive template rule with its own default!
        let dark_inst_guard = guard_in(w.instantiate_tree(dark_panel)?, a);
        let dark_inst = &dark_inst_guard.0;
        let dark_body = dark_inst.slot("body").ok_or(TestErr::Missing("dark body slot"))?;
        assert_eq!(dark_inst.slots().len(), 3);
        for (name, child) in dark_inst.slots() {
            assert_eq!(dark_inst.slot(name), Some(child));
            assert_ne!(inst.slot(name), Some(child));
        }
        assert_eq!(w.get::<Tint>(dark_body)?, Some(&Tint(0x11_22_33)));

        w.verify_invariants()?;
    }
    Ok(())
}

#[test]
fn flecs_4_2_explicit_deferral_nested_and_mid_query_mutation() -> Result<(), EcsError> {
    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;
        let dead_tag = w.spawn_named("MarkedDead")?;

        let e1 = w.spawn_with((Pos { x: 1, y: 0 }, Health(10)))?.id();
        let e2 = w.spawn_with((Pos { x: 2, y: 0 }, Health(0)))?.id();
        let e3 = w.spawn_with((Pos { x: 3, y: 0 }, Health(25)))?.id();

        // Underflow protection when defer depth is 0.
        assert_eq!(w.defer_end(), Err(EcsError::DeferDepthUnderflow));

        // Nested explicit deferral (`defer_begin` + linear `DeferGuard`).
        w.defer_begin();
        assert_eq!(w.defer_depth(), 1);
        let guard = w.defer_guard();
        assert_eq!(w.defer_depth(), 2);

        let queued = (|| -> Result<(), EcsError> {
            // Queue structural mutations (set, tag, despawn) mid-iteration without invalidating tables!
            let mut visited = 0usize;
            let mut to_kill = Entity::NULL;
            w.each_with_entity::<(&Pos, &Health)>(|ent, (_pos, hp)| {
                visited = visited.strict_add(1);
                if hp.0 <= 0 {
                    to_kill = ent;
                }
            })?;
            assert_eq!(visited, 3);
            assert_eq!(to_kill, e2);

            w.set_copy(e1, Vel { dx: 9, dy: 9 })?;
            w.add_tag(e3, dead_tag)?;
            w.despawn(e2)?;

            // While depth > 0, none of the queued structural changes have been applied yet!
            assert_eq!(w.get::<Vel>(e1)?, None);
            assert!(!w.has_tag(e3, dead_tag)?);
            assert!(w.is_alive(e2));
            Ok(())
        })();

        // Ending inner guard decrements depth 2 -> 1 (still deferred!).
        guard.end(w)?;
        queued?;
        assert_eq!(w.defer_depth(), 1);
        assert!(w.is_alive(e2));

        // Ending outer defer flushes the command queue deterministically!
        w.defer_end()?;
        assert_eq!(w.defer_depth(), 0);
        assert_eq!(w.get::<Vel>(e1)?, Some(&Vel { dx: 9, dy: 9 }));
        assert!(w.has_tag(e3, dead_tag)?);
        assert!(!w.is_alive(e2));

        w.verify_invariants()?;
    }
    Ok(())
}

#[test]
fn flecs_4_2_sparse_components_and_can_toggle_zero_archetype_moves() -> Result<(), TestErr> {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct TempBuff(i32);

    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;
        let _ = w.register_copy::<Pos>()?;
        let _ = w.register_toggleable::<Vel>()?;
        let _ = w.register_sparse::<TempBuff>()?;

        let e1 = w.spawn_with((Pos { x: 1, y: 0 }, Vel { dx: 10, dy: 0 }))?.id();
        let e2 = w.spawn_with((Pos { x: 2, y: 0 }, Vel { dx: 20, dy: 0 }))?.id();
        let e3 = w.spawn_with((Pos { x: 3, y: 0 }, Vel { dx: 30, dy: 0 }))?.id();

        let moves_before = w.archetype_moves();
        let tables_before = w.table_count();

        // 1. Sparse component attach / update / remove -> ZERO archetype moves & ZERO new tables!
        w.set(e1, TempBuff(5))?;
        w.set(e2, TempBuff(15))?;
        assert_eq!(w.get::<TempBuff>(e1)?, Some(&TempBuff(5)));
        w.set(e1, TempBuff(9))?;
        assert_eq!(w.get::<TempBuff>(e1)?, Some(&TempBuff(9)));
        assert!(w.remove::<TempBuff>(e2)?);
        assert_eq!(w.get::<TempBuff>(e2)?, None);
        assert_eq!(w.archetype_moves(), moves_before, "Sparse component must perform 0 archetype moves");
        assert_eq!(w.table_count(), tables_before, "Sparse component must create 0 new tables");

        // 2. CanToggle disable / enable -> ZERO archetype moves, data preserved, queries skip row!
        w.disable::<Vel>(e2)?;
        assert!(!w.is_enabled::<Vel>(e2)?);
        assert!(w.is_enabled::<Vel>(e1)?);
        assert_eq!(w.archetype_moves(), moves_before, "CanToggle disable must perform 0 moves");
        assert_eq!(w.get::<Vel>(e2)?, Some(&Vel { dx: 20, dy: 0 }));

        // Typed query `each` skips disabled `e2`!
        let mut sum_dx = 0i32;
        w.each::<(&Pos, &Vel)>(|(_p, v)| {
            sum_dx = sum_dx.strict_add(v.dx);
        })?;
        assert_eq!(sum_dx, 40, "e1(10) + e3(30); disabled e2(20) skipped");

        // DSL query ALSO skips disabled `e2`!
        let mut dsl_sum = 0i32;
        let dsl_n = w
            .exec_dsl_query("[in] Pos, [in] Vel", |row| {
                dsl_sum = dsl_sum.strict_add(row.get::<Vel>()?.dx);
                Ok(())
            })?;
        assert_eq!(dsl_n, 2);
        assert_eq!(dsl_sum, 40);

        // Re-enable `e2`: still 0 moves, now visited again!
        w.enable::<Vel>(e2)?;
        assert!(w.is_enabled::<Vel>(e2)?);
        assert_eq!(w.archetype_moves(), moves_before, "CanToggle enable must perform 0 moves");
        let mut sum_after = 0i32;
        w.each::<(&Pos, &Vel)>(|(_p, v)| {
            sum_after = sum_after.strict_add(v.dx);
        })?;
        assert_eq!(sum_after, 60);

        // Disabling a non-toggleable component (`Pos`) is cleanly refused!
        let pos_cid = w.component_id::<Pos>().ok_or(TestErr::Missing("Pos cid"))?;
        assert_eq!(w.disable::<Pos>(e1), Err(EcsError::ComponentNotToggleable(pos_cid)));

        w.verify_invariants()?;
    }
    Ok(())
}

#[test]
fn with_rules_do_not_expand_through_despawned_pair_targets() -> Result<(), EcsError> {
    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;
        let trigger = w.spawn()?;
        let rel = w.spawn()?;
        let target = w.spawn()?;
        let implied = w.spawn()?;
        let sibling = w.spawn()?;
        let pair = Id::Pair(rel, target);
        w.add_with_trait(Id::Tag(trigger), pair)?;
        w.add_with_trait(pair, Id::Tag(implied))?;
        w.add_with_trait(Id::Tag(trigger), Id::Tag(sibling))?;
        w.despawn(target)?;
        let holder = w.spawn()?;
        assert!(matches!(
            w.add_with_trait(Id::Tag(trigger), pair),
            Err(EcsError::DeadEntity(dead)) if dead == target
        ));
        w.add_tag(holder, trigger)?;
        assert!(!w.has_tag(holder, implied)?);
        assert!(w.has_tag(holder, sibling)?);
        w.verify_invariants()?;
    }
    Ok(())
}

#[test]
fn flecs_4_2_monitor_data_bearing_pairs_and_relationship_traits() -> Result<(), TestErr> {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct Amount(u32);

    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;
        let pos_cid = w.register_copy::<Pos>()?;
        let vel_cid = w.register_copy::<Vel>()?;

        // 1. Multi-term `Monitor` observer: fires ONCE on Enter and ONCE on Leave!
        let mon_spec = QuerySpec::new()
            .with_component(pos_cid)?
            .with_component(vel_cid)?;
        let mon = w.monitor(mon_spec)?;

        let e = w.spawn()?;
        w.set_copy(e, Pos { x: 1, y: 1 })?;
        assert_eq!(w.monitor_events(mon).ok_or(TestErr::Missing("monitor events"))?.len(), 0);
        w.set_copy(e, Vel { dx: 2, dy: 2 })?;
        let events = w.monitor_events(mon).ok_or(TestErr::Missing("monitor events"))?;
        assert_eq!(events.len(), 1);
        assert_eq!(events.last().map(|event| event.kind), Some(EventKind::OnEnter));
        // Updating component or adding Health must NOT re-fire OnEnter!
        w.set_copy(e, Pos { x: 5, y: 5 })?;
        w.set_copy(e, Health(100))?;
        assert_eq!(w.monitor_events(mon).ok_or(TestErr::Missing("monitor events"))?.len(), 1);
        // Removing Vel transitions out -> OnLeave!
        assert!(w.remove::<Vel>(e)?);
        let events = w.monitor_events(mon).ok_or(TestErr::Missing("monitor events"))?;
        assert_eq!(events.len(), 2);
        assert_eq!(events.last().map(|event| event.kind), Some(EventKind::OnLeave));

        // 2. Data-bearing pairs: `(Amount, Gold)` and `(Amount, Wood)`!
        let gold = w.spawn_named("Gold")?;
        let wood = w.spawn_named("Wood")?;
        w.set_pair::<Amount>(e, gold, Amount(100))?;
        w.set_pair::<Amount>(e, wood, Amount(25))?;
        assert_eq!(w.get_pair::<Amount>(e, gold)?, Some(&Amount(100)));
        assert_eq!(w.get_pair::<Amount>(e, wood)?, Some(&Amount(25)));
        if let Some(amt) = w.get_pair_mut::<Amount>(e, gold)? {
            amt.0 = amt.0.strict_add(50);
        }
        assert_eq!(w.get_pair::<Amount>(e, gold)?, Some(&Amount(150)));
        assert!(w.remove_pair_data::<Amount>(e, wood)?);
        assert_eq!(w.get_pair::<Amount>(e, wood)?, None);

        // 3. `OneOf`: target MUST be a child of the configured scope!
        let food_scope = w.spawn_named("Food")?;
        let apple = w.spawn_named("Apple")?;
        w.add_pair(apple, w.child_of(), food_scope)?;
        let rock = w.spawn_named("Rock")?;
        let eats = w.spawn_named("Eats")?;
        w.set_one_of(eats, food_scope)?;
        w.add_pair(e, eats, apple)?;
        assert!(matches!(
            w.add_pair(e, eats, rock),
            Err(EcsError::OneOfViolation { .. })
        ));

        // 4. `Union`: exclusive + non-fragmenting (0 archetype moves)!
        let state_rel = w.spawn_named("MoveState")?;
        w.mark_union(state_rel)?;
        let idle = w.spawn_named("Idle")?;
        let running = w.spawn_named("Running")?;
        let moves_before = w.archetype_moves();
        w.add_pair(e, state_rel, idle)?;
        assert!(w.has_pair(e, state_rel, idle)?);
        w.add_pair(e, state_rel, running)?;
        assert!(!w.has_pair(e, state_rel, idle)?);
        assert!(w.has_pair(e, state_rel, running)?);
        assert_eq!(w.archetype_moves(), moves_before, "Union must perform 0 archetype moves");

        // 5. `With` trait: adding trigger auto-attaches required tag/pair!
        let flying = w.spawn_named("Flying")?;
        let airborne = w.spawn_named("Airborne")?;
        w.add_with_trait(Id::Tag(flying), Id::Tag(airborne))?;
        w.add_tag(e, flying)?;
        assert!(w.has_tag(e, airborne)?);

        // 6. `OnDeleteTarget::{Remove, Delete, Panic}`!
        let owns_rem = w.spawn_named("LikesRem")?;
        w.set_on_delete_target(owns_rem, OnDeletePolicy::Remove)?;
        let t_rem = w.spawn()?;
        w.add_pair(e, owns_rem, t_rem)?;
        w.despawn(t_rem)?;
        assert!(w.is_alive(e));
        assert!(!w.has_pair(e, owns_rem, t_rem)?);

        let owns_del = w.spawn_named("BoundDel")?;
        w.set_on_delete_target(owns_del, OnDeletePolicy::Delete)?;
        let victim = w.spawn()?;
        let t_del = w.spawn()?;
        w.add_pair(victim, owns_del, t_del)?;
        w.despawn(t_del)?;
        assert!(!w.is_alive(victim));

        let owns_panic = w.spawn_named("Protected")?;
        w.set_on_delete_target(owns_panic, OnDeletePolicy::Panic)?;
        let t_panic = w.spawn()?;
        w.add_pair(e, owns_panic, t_panic)?;
        assert!(matches!(
            w.despawn(t_panic),
            Err(EcsError::OnDeleteTargetPanic { .. })
        ));
        assert!(w.is_alive(t_panic), "Panic policy must refuse without deleting target");
        assert!(w.is_alive(e), "Panic policy must leave holder alive");

        // 7. `Any` (`_`) builtin matches any target in a query!
        let any = w.any();
        let any_spec_guard = guard_in(QuerySpec::new().with_pair(eats, any)?, a);
        let any_spec = &any_spec_guard.0;
        let any_hits_guard = guard_in(w.query_entities(any_spec)?, a);
        let any_hits = &any_hits_guard.0;
        assert_eq!(any_hits.as_slice(), &[e]);

        w.verify_invariants()?;
    }
    Ok(())
}

#[test]
fn flecs_4_2_group_by_order_by_scene_builder_and_binary_snapshot_roundtrip() -> Result<(), TestErr> {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct GameConfig {
        gravity: i32,
    }

    impl SnapshotCodec for GameConfig {
        fn encode_snapshot(&self, out: &mut cap::Vec<u8>) -> Result<(), EcsError>
        using alloc: Alloc<'_> {
            out.try_extend_from_slice(&self.gravity.to_le_bytes())?;
            Ok(())
        }
        fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
            let b: [u8; 4] = bytes
                .get(0..4)
                .and_then(|s| s.try_into().ok())
                .ok_or(EcsError::InvalidSnapshot { reason: "truncated GameConfig" })?;
            Ok(Self { gravity: i32::from_le_bytes(b) })
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct SparseMana(u32);

    impl SnapshotCodec for SparseMana {
        fn encode_snapshot(&self, out: &mut cap::Vec<u8>) -> Result<(), EcsError>
        using alloc: Alloc<'_> {
            out.try_extend_from_slice(&self.0.to_le_bytes())?;
            Ok(())
        }
        fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
            let b: [u8; 4] = bytes
                .get(0..4)
                .and_then(|s| s.try_into().ok())
                .ok_or(EcsError::InvalidSnapshot { reason: "truncated SparseMana" })?;
            Ok(Self(u32::from_le_bytes(b)))
        }
    }

    let a = alloc();
    with alloc = a {
        let mut world = guard_in(World::new()?, a);
        let w = &mut world.0;
        let pos_cid = w.register_copy_codec::<Pos>()?;
        let _ = w.register_copy_codec::<Vel>()?;
        let _ = w.register_toggleable::<Vel>()?;
        let _ = w.register_copy_codec::<Health>()?;
        let _ = w.register_copy_codec::<GameConfig>()?;
        let _ = w.register_sparse::<SparseMana>()?;
        let _ = w.register_codec::<SparseMana>()?;

        // Zero-macro typed `SceneBuilder`!
        let faction = w.spawn_named("Faction")?;
        let red = w.spawn_named("Red")?;
        let blue = w.spawn_named("Blue")?;

        let (e1, e2, e3) = {
            let mut sb = SceneBuilder::with_parent_storage(w);
            let _ = sb.singleton(GameConfig { gravity: -981 })?;
            let root = sb
                .entity("Hero", |scene: &mut SceneBuilder<'_, '_>, e: Entity| {
                    let world = scene.world_mut();
                    world.set_copy(e, Pos { x: 30, y: 1 })?;
                    world.set_copy(e, Vel { dx: 1, dy: 0 })?;
                    world.set_copy(e, Health(100))
                })?;
            let c1 = sb
                .entity("Wingman1", |scene: &mut SceneBuilder<'_, '_>, e: Entity| {
                    let world = scene.world_mut();
                    world.set_parent(e, root)?;
                    world.set_copy(e, Pos { x: 10, y: 2 })?;
                    world.set_copy(e, Vel { dx: 2, dy: 0 })
                })?;
            let c2 = sb
                .entity("Wingman2", |scene: &mut SceneBuilder<'_, '_>, e: Entity| {
                    let world = scene.world_mut();
                    world.set_parent(e, root)?;
                    world.set_copy(e, Pos { x: 20, y: 3 })?;
                    world.set_copy(e, Vel { dx: 3, dy: 0 })
                })?;
            (root, c1, c2)
        };

        w.add_pair(e1, faction, blue)?;
        w.add_pair(e2, faction, red)?;
        w.add_pair(e3, faction, blue)?;
        w.set(e2, SparseMana(77))?;
        w.disable::<Vel>(e3)?;
        w.set_pair::<Health>(e1, red, Health(555))?;

        // `group_by` partitions matching entities into contiguous group slices!
        let g_spec_guard = guard_in(QuerySpec::new().with_component(pos_cid)?.group_by(faction), a);
        let g_spec = &g_spec_guard.0;
        let grouped_guard = guard_in(w.query_grouped(g_spec)?, a);
        let grouped = &grouped_guard.0;
        assert_eq!(grouped.groups.len(), 2);
        let total_grouped: usize =
            grouped.groups.as_slice().iter().map(|g| grouped.group_entities(g).len()).sum();
        assert_eq!(total_grouped, 3);
        for group in grouped.groups.as_slice() {
            if group.group_key == red {
                assert_eq!(grouped.group_entities(group), &[e2]);
            } else {
                assert_eq!(group.group_key, blue);
                assert_eq!(grouped.group_entities(group), &[e1, e3]);
            }
        }

        // `order_by` sorts deterministically by Pos.x ascending: e2(10), e3(20), e1(30)!
        let o_spec_guard = guard_in(QuerySpec::new().with_component(pos_cid)?, a);
        let o_spec = &o_spec_guard.0;
        let ordered_guard = guard_in(w
            .query_ordered_by(o_spec, |world, ent| {
                world.get::<Pos>(ent).ok().flatten().map_or(i32::MAX, |p| p.x)
            })?, a);
        let ordered = &ordered_guard.0;
        assert_eq!(ordered.as_slice(), &[e2, e3, e1]);

        // Full deterministic binary snapshot SAVE -> RESTORE into a brand-new World!
        let bytes1_guard = guard_in(w.save_snapshot()?, a);
        let bytes1 = &bytes1_guard.0;
        let bytes2_guard = guard_in(w.save_snapshot()?, a);
        let bytes2 = &bytes2_guard.0;
        assert_eq!(bytes1.as_slice(), bytes2.as_slice(), "binary snapshot must be deterministic");

        let mut restored_world = guard_in(World::new()?, a);
        let w2 = &mut restored_world.0;
        let restored_pos = w2.register_copy_codec::<Pos>()?;
        let _ = w2.register_copy_codec::<Vel>()?;
        let _ = w2.register_toggleable::<Vel>()?;
        let _ = w2.register_copy_codec::<Health>()?;
        let _ = w2.register_copy_codec::<GameConfig>()?;
        let _ = w2.register_sparse::<SparseMana>()?;
        // The missing sparse codec fails after the dense rows have replayed.
        let original = w2.spawn_named("Original")?;
        w2.set(original, Pos { x: 7, y: 9 })?;
        let spec = QuerySpec::new().with_component(restored_pos)?;
        let mut cached_guard = guard_in(CachedQuery::new(spec), a);
        let cached = &mut cached_guard.0;
        let prefix = w2.table_count();
        assert_eq!(w2.sync_query(cached)?, prefix);
        let mut dsl_guard = guard_in(w2.compile_cached_dsl_query("changed(Pos)")?, a);
        let dsl = &mut dsl_guard.0;
        let mut explicit_guard = guard_in(w2.compile_cached_dsl_query("changed(Pos)")?, a);
        let explicit = &mut explicit_guard.0;
        assert_eq!(w2.exec_cached_dsl_query(dsl, |_| Ok(()))?, 1);
        let prior_tick = w2.tick();
        assert!(w2.restore_snapshot(bytes1.as_slice()).is_err());
        assert_eq!(w2.sync_query(cached)?, 0);
        dsl.sync(w2)?;
        assert_eq!(dsl.last_exec_tick(), prior_tick);
        assert_eq!(w2.entity_by_name("Original"), Some(original));
        assert_eq!(w2.get::<Pos>(original)?, Some(&Pos { x: 7, y: 9 }));
        assert_eq!(w2.entity_by_name("Hero"), None);
        w2.verify_invariants()?;
        let _ = w2.register_codec::<SparseMana>()?;

        // Corrupted snapshot refused cleanly.
        assert!(matches!(
            w2.restore_snapshot(b"BAD!"),
            Err(EcsError::InvalidSnapshot { .. })
        ));

        w2.restore_snapshot(bytes1.as_slice())?;
        assert_eq!(w2.sync_query(cached)?, w2.table_count().strict_sub(prefix));
        assert_eq!(w2.sync_query(cached)?, 0);
        dsl.sync(w2)?;
        assert_eq!(dsl.last_exec_tick(), 0);
        assert!(w2.exec_cached_dsl_query(dsl, |_| Ok(()))? > 0);
        explicit.set_changed_since(w2.tick());
        assert_eq!(w2.exec_cached_dsl_query(explicit, |_| Ok(()))?, 0);
        assert!(!w2.is_alive(original));
        w2.verify_invariants()?;

        let r_hero = w2.entity_by_name("Hero").ok_or(TestErr::Missing("restored Hero"))?;
        let r_w1 = w2.entity_by_name("Wingman1").ok_or(TestErr::Missing("restored Wingman1"))?;
        let r_w2 = w2.entity_by_name("Wingman2").ok_or(TestErr::Missing("restored Wingman2"))?;
        let r_red = w2.entity_by_name("Red").ok_or(TestErr::Missing("restored Red"))?;
        let r_faction = w2.entity_by_name("Faction").ok_or(TestErr::Missing("restored Faction"))?;

        assert_eq!(w2.singleton::<GameConfig>()?, Some(&GameConfig { gravity: -981 }));
        assert_eq!(w2.get::<Pos>(r_hero)?, Some(&Pos { x: 30, y: 1 }));
        assert_eq!(w2.get::<Parent>(r_w1)?, Some(&Parent(r_hero)));
        assert_eq!(w2.get::<SparseMana>(r_w1)?, Some(&SparseMana(77)));
        assert!(!w2.is_enabled::<Vel>(r_w2)?);
        assert!(w2.has_pair(r_w1, r_faction, r_red)?);
        assert_eq!(w2.get_pair::<Health>(r_hero, r_red)?, Some(&Health(555)));
    }
    Ok(())
}

#[test]
fn blaze_sim_flecs_4_2_sparse_toggle_parent_defer_dst() {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct SimSparse(i32);

    let config = Config { first: 2026_4200, ..Config::cases(64) };
    blaze_sim::check(config, |tape| {
        let a = alloc();
        with alloc = a {
            let mut world = guard_in(World::new()
                .map_err(|e| Broke::Oracle(
                    blaze_own::text::format(a, format_args!("init: {e}"))
                        .as_str()
                        .into(),
                ))?, a);
            let w = &mut world.0;
            {
                w.register_copy::<Pos>()
                    .map_err(|e| Broke::Oracle(
                        blaze_own::text::format(a, format_args!("Pos: {e}"))
                            .as_str()
                            .into(),
                    ))?;
                w.register_toggleable::<Vel>()
                    .map_err(|e| Broke::Oracle(
                        blaze_own::text::format(a, format_args!("Vel: {e}"))
                            .as_str()
                            .into(),
                    ))?;
                w.register_sparse::<SimSparse>()
                    .map_err(|e| Broke::Oracle(
                        blaze_own::text::format(a, format_args!("Sparse: {e}"))
                            .as_str()
                            .into(),
                    ))?;
            }

            let mut entities = guard_in(cap::Vec::<Entity>::new(), a);
            let ents = &mut entities.0;
            let steps = usize::try_from(tape.int_in(8..=40, "steps")).unwrap_or(16);
            let mut res: Result<(), Broke> = Ok(());

            for _ in 0..steps {
                let op = tape.below(7, "op");
                match op {
                    0 => {
                        let spawned = w.spawn().and_then(|e| {
                            w.set_copy(e, Pos { x: 1, y: 2 })?;
                            w.set_copy(e, Vel { dx: 3, dy: 4 })?;
                            Ok(e)
                        });
                        match spawned {
                            Ok(e) => ents.push(e),
                            Err(err) => {
                                res = Err(Broke::Oracle(
                                    blaze_own::text::format(a, format_args!("spawn with Pos and Vel: {err}"))
                                        .as_str()
                                        .into(),
                                ));
                                break;
                            }
                        }
                    }
                    1 if !ents.is_empty() => {
                        let idx = usize::try_from(tape.below(u64::try_from(ents.len()).unwrap_or(1), "i")).unwrap_or(0);
                        let e = ents.as_slice()[idx];
                        if w.is_alive(e) {
                            let moves_before = w.archetype_moves();
                            if let Err(err) = w.set(e, SimSparse(42)) {
                                res = Err(Broke::Oracle(
                                    blaze_own::text::format(a, format_args!("set sparse: {err}"))
                                        .as_str()
                                        .into(),
                                ));
                                break;
                            }
                            if w.defer_depth() == 0 && w.archetype_moves() != moves_before {
                                res = Err(Broke::Oracle("Sparse set moved archetype".into()));
                                break;
                            }
                        }
                    }
                    2 if !ents.is_empty() => {
                        let idx = usize::try_from(tape.below(u64::try_from(ents.len()).unwrap_or(1), "i")).unwrap_or(0);
                        let e = ents.as_slice()[idx];
                        if w.is_alive(e) && w.defer_depth() == 0 {
                            let moves_before = w.archetype_moves();
                            if let Err(err) = w.disable::<Vel>(e).and_then(|()| w.enable::<Vel>(e)) {
                                res = Err(Broke::Oracle(
                                    blaze_own::text::format(a, format_args!("toggle Vel: {err}"))
                                        .as_str()
                                        .into(),
                                ));
                                break;
                            }
                            if w.archetype_moves() != moves_before {
                                res = Err(Broke::Oracle("CanToggle moved archetype".into()));
                                break;
                            }
                        }
                    }
                    3 if ents.len() >= 2 => {
                        let n = u64::try_from(ents.len()).unwrap_or(1);
                        let ci = usize::try_from(tape.below(n, "c")).unwrap_or(0);
                        let pi = usize::try_from(tape.below(n, "p")).unwrap_or(0);
                        let c = ents.as_slice()[ci];
                        let p = ents.as_slice()[pi];
                        if w.is_alive(c) && w.is_alive(p) {
                            // Random endpoints may form a cycle, including a self-edge.
                            match w.set_parent(c, p) {
                                Ok(()) | Err(EcsError::HierarchyCycle { .. }) => {}
                                Err(err) => {
                                    res = Err(Broke::Oracle(
                                        blaze_own::text::format(a, format_args!("set parent: {err}"))
                                            .as_str()
                                            .into(),
                                    ));
                                    break;
                                }
                            }
                        }
                    }
                    4 => {
                        w.defer_begin();
                    }
                    5 => {
                        if w.defer_depth() > 0 {
                            // Deferred parent cycles surface at flush. The remaining
                            // batch is discarded, so verify this prefix and stop.
                            match w.defer_end() {
                                Ok(()) => {}
                                Err(EcsError::HierarchyCycle { relation, .. }) if relation == w.child_of() => break,
                                Err(e) => {
                                    res = Err(Broke::Oracle(
                                        blaze_own::text::format(a, format_args!("defer_end: {e}"))
                                            .as_str()
                                            .into(),
                                    ));
                                    break;
                                }
                            }
                        }
                    }
                    _ if !ents.is_empty() => {
                        let idx = usize::try_from(tape.below(u64::try_from(ents.len()).unwrap_or(1), "i")).unwrap_or(0);
                        let e = ents.as_slice()[idx];
                        if w.is_alive(e) {
                            if let Err(err) = w.despawn(e) {
                                res = Err(Broke::Oracle(
                                    blaze_own::text::format(a, format_args!("despawn: {err}"))
                                        .as_str()
                                        .into(),
                                ));
                                break;
                            }
                        }
                    }
                    _ => {}
                }
                if w.defer_depth() == 0 {
                    if let Err(e) = w.verify_invariants() {
                        res = Err(Broke::Oracle(
                            blaze_own::text::format(a, format_args!("inv: {e}"))
                                .as_str()
                                .into(),
                        ));
                        break;
                    }
                }
            }

            while w.defer_depth() > 0 {
                match w.defer_end() {
                    Ok(()) => {}
                    Err(EcsError::HierarchyCycle { relation, .. }) if relation == w.child_of() => break,
                    Err(e) => {
                        res = Err(Broke::Oracle(
                            blaze_own::text::format(a, format_args!("final defer_end: {e}"))
                                .as_str()
                                .into(),
                        ));
                        break;
                    }
                }
            }
            if res.is_ok() {
                if let Err(e) = w.verify_invariants() {
                    res = Err(Broke::Oracle(
                        blaze_own::text::format(a, format_args!("final inv: {e}"))
                            .as_str()
                            .into(),
                    ));
                }
            }
            res
        }
    });
}
