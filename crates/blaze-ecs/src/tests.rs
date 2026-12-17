use core::cell::Cell;

use blaze_own::cap::{FlatMap as CapFlatMap, Vec as CapVec};
use blaze_own::{ABox, Alloc, format_in, testing::heap};
use blaze_sim::{Broke, Config};

use super::{
    CachedQuery, EcsError, Entity, Event, EventKind, Id, OnDeletePolicy, OnInstantiate, Parent,
    Phase, Pipeline, QuerySpec, SceneBuilder, SnapshotCodec, SystemDesc, World,
};

fn alloc() -> Alloc<'static> {
    heap().alloc()
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Pos {
    x: i32,
    y: i32,
}

impl SnapshotCodec for Pos {
    fn encode_snapshot(&self, out: &mut CapVec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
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
    fn encode_snapshot(&self, out: &mut CapVec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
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
    fn encode_snapshot(&self, out: &mut CapVec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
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
            self.len += 1;
        }
    }
}

#[test]
fn archetype_transitions_edges_swap_remove_and_stale_entities() {
    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");
        let pos_id = w.register_copy_component::<Pos>("Pos").expect("reg Pos");
        let vel_id = w.register_copy_component::<Vel>("Vel").expect("reg Vel");

        assert_eq!(
            w.register_copy_component::<Pos>("Pos2"),
            Err(EcsError::ComponentAlreadyRegistered(pos_id))
        );

        let e1 = w.spawn().expect("e1");
        let e2 = w.spawn().expect("e2");
        let e3 = w.spawn().expect("e3");

        w.set(e1, Pos { x: 1, y: 2 }).expect("set e1 pos");
        w.set(e1, Vel { dx: 10, dy: 20 }).expect("set e1 vel");

        let tables_after_e1 = w.table_count();

        w.set(e2, Pos { x: 3, y: 4 }).expect("set e2 pos");
        w.set(e2, Vel { dx: 30, dy: 40 }).expect("set e2 vel");
        w.set(e3, Pos { x: 5, y: 6 }).expect("set e3 pos");
        w.set(e3, Vel { dx: 50, dy: 60 }).expect("set e3 vel");

        assert_eq!(w.table_count(), tables_after_e1);
        let (t1, _) = w.entity_table(e1).expect("t1");
        let (t2, _) = w.entity_table(e2).expect("t2");
        let (t3, _) = w.entity_table(e3).expect("t3");
        assert_eq!(t1, t2);
        assert_eq!(t2, t3);

        let empty_tbl = w.table(super::TableId(0)).expect("empty");
        assert!(empty_tbl.add_edge_count() >= 1);

        {
            let tbl = w.table_mut(t1).expect("tbl");
            assert_eq!(
                tbl.columns_2_mut::<Pos, Pos>(pos_id, pos_id),
                Err(EcsError::AliasedComponentAccess(pos_id))
            );
            let (positions, velocities) =
                tbl.columns_1_mut_1_ref::<Pos, Vel>(pos_id, vel_id).expect("disjoint borrow");
            for (p, v) in positions.iter_mut().zip(velocities.iter()) {
                p.x += v.dx;
                p.y += v.dy;
            }
        }
        assert_eq!(w.get::<Pos>(e1).expect("get"), Some(&Pos { x: 11, y: 22 }));
        assert_eq!(w.get::<Pos>(e2).expect("get"), Some(&Pos { x: 33, y: 44 }));
        assert_eq!(w.get::<Pos>(e3).expect("get"), Some(&Pos { x: 55, y: 66 }));

        assert!(w.remove::<Vel>(e2).expect("remove vel"));
        assert!(!w.has::<Vel>(e2).expect("has vel"));
        assert_eq!(w.get::<Pos>(e2).expect("e2 pos preserved"), Some(&Pos { x: 33, y: 44 }));
        assert_eq!(w.get::<Pos>(e3).expect("e3 pos intact"), Some(&Pos { x: 55, y: 66 }));
        assert_eq!(w.get::<Vel>(e3).expect("e3 vel intact"), Some(&Vel { dx: 50, dy: 60 }));
        w.verify_invariants().expect("invariants after remove");

        let old_e1_slot = e1.slot();
        let old_e1_gen = e1.generation();
        w.despawn(e1).expect("despawn e1");
        assert!(!w.is_alive(e1));
        assert_eq!(w.get::<Pos>(e1), Err(EcsError::DeadEntity(e1)));
        assert_eq!(w.set(e1, Pos { x: 0, y: 0 }), Err(EcsError::DeadEntity(e1)));
        assert_eq!(w.despawn(e1), Err(EcsError::DeadEntity(e1)));

        let e4 = w.spawn().expect("e4");
        assert_eq!(e4.slot(), old_e1_slot);
        assert_eq!(e4.generation(), old_e1_gen + 1);
        assert!(w.is_alive(e4));
        assert!(!w.is_alive(e1));
        w.verify_invariants().expect("invariants at end");
        w.free();
    }
}

#[test]
fn prefab_inheritance_chain_override_instantiate_and_query_exclusion() {
    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");
        let hp_id = w.register_copy_component::<Health>("Health").expect("reg Health");
        let _dmg_id = w.register_copy_component::<Damage>("Damage").expect("reg Damage");
        let _arm_id = w.register_copy_component::<Armor>("Armor").expect("reg Armor");

        let is_a = w.is_a();

        let base = w.spawn_prefab("Base").expect("base");
        w.set(base, Health(100)).expect("base hp");
        w.set(base, Armor(5)).expect("base armor");

        let actor = w.spawn_prefab("Actor").expect("actor");
        w.add_pair(actor, is_a, base).expect("actor IsA base");
        w.set(actor, Damage(15)).expect("actor dmg");
        w.set(actor, Armor(10)).expect("actor overrides armor");

        let boss = w.spawn_prefab("Boss").expect("boss");
        w.add_pair(boss, is_a, actor).expect("boss IsA actor");
        w.set(boss, Health(500)).expect("boss overrides hp");

        assert_eq!(w.get_inherited::<Health>(boss).expect("boss hp"), Some(&Health(500)));
        assert_eq!(w.get_inherited::<Damage>(boss).expect("boss dmg"), Some(&Damage(15)));
        assert_eq!(w.get_inherited::<Armor>(boss).expect("boss armor"), Some(&Armor(10)));
        assert_eq!(w.get_inherited::<Health>(actor).expect("actor hp"), Some(&Health(100)));
        assert_eq!(w.get_inherited::<Armor>(base).expect("base armor"), Some(&Armor(5)));

        assert_eq!(
            w.add_pair(base, is_a, boss),
            Err(EcsError::HierarchyCycle { entity: base, relation: is_a, target: boss })
        );

        let spec_default = QuerySpec::new().with_component(hp_id).expect("spec");
        let q0 = w.query_entities(&spec_default).expect("q");
        assert_eq!(q0.len(), 0);
        q0.free();

        let spec_with_prefabs =
            QuerySpec::new().with_component(hp_id).expect("spec").include_prefabs(true);
        let q_pf = w.query_entities(&spec_with_prefabs).expect("q");
        assert_eq!(q_pf.len(), 2);
        q_pf.free();
        spec_with_prefabs.free();

        let raid_boss = w.instantiate(boss).expect("instantiate boss");
        assert!(w.has_pair(raid_boss, is_a, boss).expect("has IsA"));
        assert!(!w.has_tag(raid_boss, w.prefab()).expect("not prefab"));
        assert_eq!(w.get::<Health>(raid_boss).expect("hp"), Some(&Health(500)));
        assert_eq!(w.get::<Damage>(raid_boss).expect("dmg"), Some(&Damage(15)));
        assert_eq!(w.get::<Armor>(raid_boss).expect("armor"), Some(&Armor(10)));

        w.set(raid_boss, Health(420)).expect("override hp");
        assert_eq!(w.get::<Health>(raid_boss).expect("hp"), Some(&Health(420)));
        assert_eq!(w.get::<Health>(boss).expect("boss unchanged"), Some(&Health(500)));

        let matched = w.query_entities(&spec_default).expect("q");
        assert_eq!(matched.as_slice(), &[raid_boss]);
        matched.free();
        spec_default.free();
        w.verify_invariants().expect("invariants");
        w.free();
    }
}

#[test]
fn hierarchy_exclusive_reparent_cycle_cascade_transforms_and_delete_cascade() {
    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");
        let local_id = w.register_copy_component::<LocalPos>("LocalPos").expect("LocalPos");
        let _world_id = w.register_copy_component::<WorldPos>("WorldPos").expect("WorldPos");
        let child_of = w.child_of();

        let galaxy = w.spawn_named("Galaxy").expect("galaxy");
        let sun = w.spawn_named("SolarSystem").expect("sun");
        let planet = w.spawn_named("Planet").expect("planet");
        let moon = w.spawn_named("Moon").expect("moon");

        w.set(galaxy, LocalPos { x: 1000, y: 0 }).expect("galaxy pos");
        w.set(sun, LocalPos { x: 100, y: 10 }).expect("sun pos");
        w.set(planet, LocalPos { x: 20, y: 5 }).expect("planet pos");
        w.set(moon, LocalPos { x: 3, y: 1 }).expect("moon pos");

        w.add_pair(planet, child_of, sun).expect("planet -> sun");
        w.add_pair(moon, child_of, planet).expect("moon -> planet");

        assert_eq!(
            w.add_pair(sun, child_of, moon),
            Err(EcsError::HierarchyCycle { entity: sun, relation: child_of, target: moon })
        );
        assert_eq!(
            w.add_pair(sun, child_of, sun),
            Err(EcsError::HierarchyCycle { entity: sun, relation: child_of, target: sun })
        );

        w.add_pair(sun, child_of, galaxy).expect("sun -> galaxy");
        assert_eq!(w.parent_of(sun).expect("parent"), Some(galaxy));
        let other_root = w.spawn_named("OtherRoot").expect("other");
        w.add_pair(sun, child_of, other_root).expect("reparent sun");
        assert_eq!(w.parent_of(sun).expect("new parent"), Some(other_root));
        assert!(!w.has_pair(sun, child_of, galaxy).expect("old parent removed"));
        w.add_pair(sun, child_of, galaxy).expect("back to galaxy");

        let cascade_spec =
            QuerySpec::new().with_component(local_id).expect("spec").cascade(child_of);
        let ordered = w.query_cascade(&cascade_spec).expect("cascade");
        assert_eq!(ordered.as_slice(), &[galaxy, sun, planet, moon]);

        for &e in ordered.as_slice() {
            let local = *w.get::<LocalPos>(e).expect("local").expect("present");
            let parent_world = match w.parent_of(e).expect("parent") {
                Some(p) => {
                    w.get::<WorldPos>(p).expect("p world").copied().unwrap_or(WorldPos { x: 0, y: 0 })
                }
                None => WorldPos { x: 0, y: 0 },
            };
            w.set(e, WorldPos { x: parent_world.x + local.x, y: parent_world.y + local.y })
                .expect("set world pos");
        }
        ordered.free();
        cascade_spec.free();

        assert_eq!(w.get::<WorldPos>(galaxy).expect("g"), Some(&WorldPos { x: 1000, y: 0 }));
        assert_eq!(w.get::<WorldPos>(sun).expect("s"), Some(&WorldPos { x: 1100, y: 10 }));
        assert_eq!(w.get::<WorldPos>(planet).expect("p"), Some(&WorldPos { x: 1120, y: 15 }));
        assert_eq!(w.get::<WorldPos>(moon).expect("m"), Some(&WorldPos { x: 1123, y: 16 }));

        w.despawn(sun).expect("despawn sun");
        assert!(w.is_alive(galaxy));
        assert!(!w.is_alive(sun));
        assert!(!w.is_alive(planet));
        assert!(!w.is_alive(moon));
        let kids = w.children_of(galaxy).expect("children");
        assert_eq!(kids.len(), 0);
        kids.free();
        w.verify_invariants().expect("invariants");
        w.free();
    }
}

#[test]
fn symmetric_transitive_relations_and_wildcard_queries() {
    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");

        let ally = w.spawn_named("Ally").expect("Ally");
        w.add_tag(ally, w.symmetric()).expect("Ally symmetric");

        let located_in = w.spawn_named("LocatedIn").expect("LocatedIn");
        w.add_tag(located_in, w.transitive()).expect("LocatedIn transitive");

        let alice = w.spawn_named("Alice").expect("Alice");
        let bob = w.spawn_named("Bob").expect("Bob");
        let carol = w.spawn_named("Carol").expect("Carol");

        w.add_pair(alice, ally, bob).expect("alice ally bob");
        assert!(w.has_pair(alice, ally, bob).expect("a->b"));
        assert!(w.has_pair(bob, ally, alice).expect("b->a"));

        w.add_pair(alice, ally, carol).expect("alice ally carol");
        assert!(w.has_pair(carol, ally, alice).expect("c->a"));

        let wc = w.wildcard();
        let q_any_ally = QuerySpec::new().with_pair(ally, wc).expect("q");
        let ally_entities = w.query_entities(&q_any_ally).expect("run");
        assert_eq!(ally_entities.len(), 3);
        ally_entities.free();
        q_any_ally.free();

        let q_to_alice = QuerySpec::new().with_pair(wc, alice).expect("q");
        let to_alice = w.query_entities(&q_to_alice).expect("run");
        assert_eq!(to_alice.len(), 2);
        assert!(to_alice.as_slice().contains(&bob));
        assert!(to_alice.as_slice().contains(&carol));
        to_alice.free();
        q_to_alice.free();

        assert!(w.remove_pair(alice, ally, bob).expect("rm"));
        assert!(!w.has_pair(alice, ally, bob).expect("a->b gone"));
        assert!(!w.has_pair(bob, ally, alice).expect("b->a gone"));

        w.despawn(carol).expect("despawn carol");
        assert!(!w.has_pair(alice, ally, carol).expect("cleaned up"));

        let room = w.spawn_named("Room").expect("Room");
        let tower = w.spawn_named("Tower").expect("Tower");
        let city = w.spawn_named("City").expect("City");
        let kingdom = w.spawn_named("Kingdom").expect("Kingdom");

        w.add_pair(room, located_in, tower).expect("r->t");
        w.add_pair(tower, located_in, city).expect("t->c");
        w.add_pair(city, located_in, kingdom).expect("c->k");

        assert!(w.has_transitive(room, located_in, tower).expect("1 hop"));
        assert!(w.has_transitive(room, located_in, city).expect("2 hops"));
        assert!(w.has_transitive(room, located_in, kingdom).expect("3 hops"));
        assert!(!w.has_transitive(kingdom, located_in, room).expect("reverse false"));
        w.verify_invariants().expect("invariants");
        w.free();
    }
}

#[test]
fn cached_queries_incremental_sync_and_reactive_observers() {
    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");
        let pos_id = w.register_copy_component::<Pos>("Pos").expect("Pos");
        let vel_id = w.register_copy_component::<Vel>("Vel").expect("Vel");
        let tag_a = w.spawn_named("TagA").expect("TagA");
        let child_of = w.child_of();
        let wc = w.wildcard();

        let obs_add_pos = w.observe(EventKind::OnAdd, Id::Component(pos_id)).expect("obs add");
        let obs_set_pos = w.observe(EventKind::OnSet, Id::Component(pos_id)).expect("obs set");
        let obs_rem_pos = w.observe(EventKind::OnRemove, Id::Component(pos_id)).expect("obs rem");
        let obs_child_wild =
            w.observe(EventKind::OnAdd, Id::Pair(child_of, wc)).expect("obs child wildcard");
        let obs_capped = w.observe_with_cap(EventKind::OnSet, Id::Component(pos_id), 2).expect("cap");

        let spec = QuerySpec::new()
            .with_component(pos_id)
            .expect("w pos")
            .with_component(vel_id)
            .expect("w vel");
        let mut cached = CachedQuery::new(spec);

        let scanned_initial = w.sync_query(&mut cached).expect("sync 0");
        assert!(scanned_initial > 0);
        assert_eq!(w.query_tables(&mut cached).expect("qt").len(), 0);
        assert_eq!(w.sync_query(&mut cached).expect("sync steady"), 0);

        let p = w.spawn().expect("p");
        let e1 = w.spawn().expect("e1");
        w.set(e1, Pos { x: 1, y: 1 }).expect("set pos 1");
        w.set(e1, Pos { x: 2, y: 2 }).expect("set pos 2");
        w.set(e1, Pos { x: 3, y: 3 }).expect("set pos 3");
        w.set(e1, Vel { dx: 1, dy: 0 }).expect("set vel");
        w.add_pair(e1, child_of, p).expect("e1 child of p");

        let scanned_after_e1 = w.sync_query(&mut cached).expect("sync 1");
        assert!(scanned_after_e1 > 0);
        let tids1 = w.query_tables(&mut cached).expect("qt");
        assert_eq!(tids1.len(), 2);
        let non_empty_1 = tids1.iter().filter(|&&tid| !w.table(tid).expect("t").is_empty()).count();
        assert_eq!(non_empty_1, 1);
        assert_eq!(w.sync_query(&mut cached).expect("sync steady 2"), 0);

        let e2 = w.spawn().expect("e2");
        w.set(e2, Pos { x: 10, y: 20 }).expect("e2 pos");
        w.set(e2, Vel { dx: -1, dy: 1 }).expect("e2 vel");
        w.add_tag(e2, tag_a).expect("e2 tag_a");
        let tids2 = w.query_tables(&mut cached).expect("qt 2");
        assert_eq!(tids2.len(), 3);
        let non_empty_2 = tids2.iter().filter(|&&tid| !w.table(tid).expect("t").is_empty()).count();
        assert_eq!(non_empty_2, 2);

        assert_eq!(w.observer_events(obs_add_pos).expect("add").len(), 2);
        assert_eq!(w.observer_events(obs_set_pos).expect("set").len(), 4);
        assert_eq!(w.observer_events(obs_capped).expect("cap").len(), 2);
        assert_eq!(w.observer_dropped_count(obs_capped), Some(2));
        assert_eq!(
            w.observer_events(obs_child_wild).expect("wc"),
            &[Event { kind: EventKind::OnAdd, entity: e1, id: Id::Pair(child_of, p) }]
        );

        w.remove::<Pos>(e1).expect("rem pos");
        assert_eq!(
            w.observer_events(obs_rem_pos).expect("rem"),
            &[Event { kind: EventKind::OnRemove, entity: e1, id: Id::Component(pos_id) }]
        );

        cached.free();
        w.free();
    }
}

#[test]
fn observer_callback_invoked_synchronously() {
    use blaze_own::{Rc as OwnRc, Share as _};

    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");
        let pos_id = w.register_copy_component::<Pos>("Pos").expect("Pos");

        let hit = OwnRc::new_in(Cell::new(0u32), a);
        let hit_cb = hit.share();
        let cb: super::ObserverCallback<'static> = ABox::new_in(
            move |_ev: Event| {
                hit_cb.set(hit_cb.get().saturating_add(1));
            },
            a,
        );
        let obs_id = w
            .observe_with_callback(EventKind::OnAdd, Id::Component(pos_id), cb)
            .expect("observe cb");
        let e = w.spawn().expect("e");
        w.set(e, Pos { x: 7, y: 8 }).expect("set");
        w.set(e, Pos { x: 9, y: 10 }).expect("set again does not re-fire OnAdd");
        assert_eq!(hit.get(), 1);
        assert_eq!(w.observer_events(obs_id).expect("events").len(), 1);
        w.free();
    }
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
        let mut cached = CachedQuery::new(spec);
        let result = (|| -> Result<(), EcsError> {
            let tids = world.query_tables(&mut cached)?;
            for &tid in tids {
                let tbl = world.table_mut(tid)?;
                let (positions, velocities) = tbl.columns_1_mut_1_ref::<Pos, Vel>(pos_id, vel_id)?;
                for (p, v) in positions.iter_mut().zip(velocities.iter()) {
                    p.x += v.dx;
                    p.y += v.dy;
                }
            }
            Ok(())
        })();
        cached.free();
        result?;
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
        let mut cached = CachedQuery::new(spec);
        let result = (|| -> Result<(), EcsError> {
            let tids = world.query_tables(&mut cached)?;
            for &tid in tids {
                let tbl = world.table_mut(tid)?;
                let hps = tbl.column_mut::<Health>(hp_id)?;
                for h in hps.iter_mut() {
                    h.0 += 1;
                }
            }
            Ok(())
        })();
        cached.free();
        result?;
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
fn phased_pipeline_scheduling_batches_and_conflict_detection() {
    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");
        let pos_id = w.register_copy_component::<Pos>("Pos").expect("Pos");
        let vel_id = w.register_copy_component::<Vel>("Vel").expect("Vel");
        let hp_id = w.register_copy_component::<Health>("Health").expect("Health");
        let _log_id = w.register_copy_component::<StepLog>("StepLog").expect("StepLog");

        let log_ent = w.spawn_named("Log").expect("Log");
        w.set(log_ent, StepLog { order: [0; 8], len: 0 }).expect("set log");

        let e = w.spawn().expect("e");
        w.set(e, Pos { x: 10, y: 20 }).expect("pos");
        w.set(e, Vel { dx: 3, dy: -2 }).expect("vel");
        w.set(e, Health(50)).expect("hp");

        let mut pipe = Pipeline::new();

        let bad = SystemDesc::new("bad", Phase::OnUpdate, sys_load)
            .read(Id::Component(pos_id))
            .expect("r")
            .write(Id::Component(pos_id))
            .expect("w");
        assert_eq!(
            pipe.add_system(bad),
            Err(EcsError::SystemAccessConflict { system: "bad", id: Id::Component(pos_id) })
        );

        pipe.add_system(
            SystemDesc::new("store", Phase::OnStore, sys_store)
                .read(Id::Component(pos_id))
                .expect("r"),
        )
        .expect("add store");

        pipe.add_system(
            SystemDesc::new("integrate", Phase::OnUpdate, sys_integrate_pos)
                .write(Id::Component(pos_id))
                .expect("w")
                .read(Id::Component(vel_id))
                .expect("r"),
        )
        .expect("add integrate");

        pipe.add_system(
            SystemDesc::new("regen", Phase::OnUpdate, sys_regen_health)
                .write(Id::Component(hp_id))
                .expect("w"),
        )
        .expect("add regen");

        pipe.add_system(
            SystemDesc::new("post_pos_reader", Phase::OnUpdate, sys_load)
                .read(Id::Component(pos_id))
                .expect("r"),
        )
        .expect("add reader");

        pipe.add_system(SystemDesc::new("load", Phase::OnLoad, sys_load)).expect("add load");

        let schedule = pipe.batches().expect("schedule");
        assert_eq!(schedule.phases.len(), 3);
        assert_eq!(schedule.phases.as_slice().get(0).expect("p0").phase, Phase::OnLoad);
        let update_sched = schedule.phases.as_slice().get(1).expect("p1");
        assert_eq!(update_sched.phase, Phase::OnUpdate);
        let update_batches = schedule.phase_batches(update_sched);
        assert_eq!(update_batches.len(), 2);
        assert_eq!(schedule.batch_systems(&update_batches[0]).len(), 2);
        assert_eq!(schedule.batch_systems(&update_batches[1]).len(), 1);
        assert_eq!(schedule.phases.as_slice().get(2).expect("p2").phase, Phase::OnStore);
        schedule.free();

        pipe.run_tick(&mut w).expect("tick");
        assert_eq!(w.get::<Pos>(e).expect("pos"), Some(&Pos { x: 13, y: 18 }));
        assert_eq!(w.get::<Health>(e).expect("hp"), Some(&Health(51)));
        let log = *w.get::<StepLog>(log_ent).expect("log").expect("some");
        assert_eq!(log.order.get(..log.len), Some(&[1u8, 2, 3, 1, 4][..]));

        pipe.free();
        w.free();
    }
}

#[test]
fn snapshot_tab_is_deterministic_and_complete() {
    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");
        let _pos =
            w.register_copy_component_with_schema::<Pos>("Pos", 0xCAFE_BABE_0000_0001).expect("Pos");
        let _vel = w.register_copy_component::<Vel>("Vel").expect("Vel");

        let ship = w.spawn_prefab("Ship").expect("Ship");
        w.set(ship, Pos { x: 0, y: 0 }).expect("ship pos");
        let s1 = w.instantiate(ship).expect("s1");
        w.set(s1, Vel { dx: 5, dy: 0 }).expect("s1 vel");

        let snap1 = w.snapshot_tab().expect("snap1");
        let snap2 = w.snapshot_tab().expect("snap2");
        assert_eq!(snap1.as_str(), snap2.as_str());
        assert!(snap1.as_str().starts_with("# blaze-ecs snapshot\n"));
        assert!(snap1.as_str().contains("0\tPos\t0xcafebabe00000001\ttrue\n"));
        assert!(snap1.as_str().contains("1\tVel\t-\ttrue\n"));
        assert!(snap1.as_str().contains("[Pos, #Prefab]\n"));
        assert!(snap1.as_str().contains("[Pos, Vel, (IsA, Ship)]\n"));
        snap1.free();
        snap2.free();
        w.free();
    }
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

impl RefWorld {
    fn new() -> Self {
        Self { entities: CapFlatMap::new() }
    }

    fn free(self) using alloc: Alloc<'_> {
        self.entities.free();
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
        let mut queue = CapVec::<Entity>::new();
        queue.push(root);
        let mut head = 0usize;
        while let Some(&cur) = queue.as_slice().get(head) {
            head += 1;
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
            let mut kids = CapVec::<Entity>::new();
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

        let mut dead_isa_holders = CapVec::<Entity>::new();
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
        let mut world = World::new()
            .map_err(|e| Broke::Oracle(format_in!(a, "world init failed: {e}").as_str().into()))?;
        let res = run_ecs_model_body(tape, plant_skip_swap_row, &mut world, a);
        world.free();
        res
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
        .map_err(|e| Broke::Oracle(format_in!(a, "reg Pos: {e}").as_str().into()))?;
    let _hp_id = world
        .register_copy_component::<Health>("Health")
        .map_err(|e| Broke::Oracle(format_in!(a, "reg Health: {e}").as_str().into()))?;

    let child_of = world.child_of();
    let is_a = world.is_a();

    let mut ref_world = RefWorld::new();
    let mut history = CapVec::<Entity>::new();

    let steps = usize::try_from(tape.int_in(4..=48, "steps")).unwrap_or(8);
    let mut outcome: Result<(), Broke> = Ok(());

    'outer: for _ in 0..steps {
        let op = tape.below(8, "op");
        match op {
            0 => {
                let e = match world.spawn() {
                    Ok(e) => e,
                    Err(er) => {
                        outcome = Err(Broke::Oracle(format_in!(a, "spawn: {er}").as_str().into()));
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
                        outcome = Err(Broke::Oracle(format_in!(a, "set Pos: {er}").as_str().into()));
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
                            Err(Broke::Oracle(format_in!(a, "set Health: {er}").as_str().into()));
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
                                Err(Broke::Oracle(format_in!(a, "remove Pos: {er}").as_str().into()));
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
                                format_in!(a, "remove Health: {er}").as_str().into(),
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
                            Err(Broke::Oracle(format_in!(a, "add ChildOf: {er}").as_str().into()));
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
                        outcome = Err(Broke::Oracle(format_in!(a, "rm IsA: {er}").as_str().into()));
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
                            Err(Broke::Oracle(format_in!(a, "add IsA: {er}").as_str().into()));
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
                            Err(Broke::Oracle(format_in!(a, "despawn: {er}").as_str().into()));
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
                Err(Broke::Oracle(format_in!(a, "bijection invariant failed: {er}").as_str().into()));
            break 'outer;
        }

        for &e in history.as_slice() {
            let Some(rec) = ref_world.entities.get(&e) else { continue };
            if world.is_alive(e) != rec.alive {
                outcome =
                    Err(Broke::Oracle(format_in!(a, "liveness mismatch for {e}").as_str().into()));
                break 'outer;
            }
            if !rec.alive {
                continue;
            }
            let got_pos = match world.get::<Pos>(e) {
                Ok(p) => p.copied(),
                Err(er) => {
                    outcome = Err(Broke::Oracle(format_in!(a, "get Pos: {er}").as_str().into()));
                    break 'outer;
                }
            };
            if got_pos != rec.pos {
                outcome = Err(Broke::Oracle(
                    format_in!(a, "Pos mismatch for {e}: got {got_pos:?} vs {:?}", rec.pos)
                        .as_str()
                        .into(),
                ));
                break 'outer;
            }
            let got_hp = match world.get::<Health>(e) {
                Ok(h) => h.copied(),
                Err(er) => {
                    outcome = Err(Broke::Oracle(format_in!(a, "get Health: {er}").as_str().into()));
                    break 'outer;
                }
            };
            if got_hp != rec.hp {
                outcome = Err(Broke::Oracle(
                    format_in!(a, "Health mismatch for {e}: got {got_hp:?} vs {:?}", rec.hp)
                        .as_str()
                        .into(),
                ));
                break 'outer;
            }
            let got_inherited_hp = match world.get_inherited::<Health>(e) {
                Ok(h) => h.copied(),
                Err(er) => {
                    outcome = Err(Broke::Oracle(
                        format_in!(a, "get_inherited Health: {er}").as_str().into(),
                    ));
                    break 'outer;
                }
            };
            let exp_inherited_hp = ref_world.get_inherited_hp(e);
            if got_inherited_hp != exp_inherited_hp {
                outcome = Err(Broke::Oracle(
                    format_in!(
                        a,
                        "inherited Health mismatch for {e}: got {got_inherited_hp:?} vs {exp_inherited_hp:?}"
                    )
                    .as_str()
                    .into(),
                ));
                break 'outer;
            }
            let got_parent = match world.parent_of(e) {
                Ok(p) => p,
                Err(er) => {
                    outcome = Err(Broke::Oracle(format_in!(a, "parent_of: {er}").as_str().into()));
                    break 'outer;
                }
            };
            if got_parent != rec.parent {
                outcome = Err(Broke::Oracle(
                    format_in!(a, "ChildOf parent mismatch for {e}: got {got_parent:?} vs {:?}", rec.parent)
                        .as_str()
                        .into(),
                ));
                break 'outer;
            }
            let parents = match world.targets_of(e, child_of) {
                Ok(ps) => ps,
                Err(er) => {
                    outcome = Err(Broke::Oracle(format_in!(a, "targets_of: {er}").as_str().into()));
                    break 'outer;
                }
            };
            let too_many = parents.len() > 1;
            parents.free();
            if too_many {
                outcome = Err(Broke::Oracle("ChildOf exclusivity violated".into()));
                break 'outer;
            }
        }
    }

    history.free();
    ref_world.free();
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
fn short_type_name_and_lazy_auto_registration() {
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
        let mut w = World::new().expect("world");

        let e = w.spawn().expect("e");
        w.set(e, Pos { x: 4, y: 9 }).expect("lazy set Pos");
        let pos_id = w.component_id::<Pos>().expect("Pos registered");
        assert_eq!(w.component_meta(pos_id).expect("meta").name(), "Pos");
        assert_eq!(w.component::<Pos>().expect("idempotent"), pos_id);

        let dead = w.spawn().expect("dead");
        w.despawn(dead).expect("despawn");
        assert_eq!(w.set(dead, Damage(7)), Err(EcsError::DeadEntity(dead)));
        assert_eq!(w.component_id::<Damage>(), None);

        let dmg_id = w.register::<Damage>().expect("reg Damage");
        assert_eq!(w.component_meta(dmg_id).expect("meta").name(), "Damage");
        assert_eq!(w.register::<Damage>(), Err(EcsError::ComponentAlreadyRegistered(dmg_id)));

        let arm_id = w.register_copy::<Armor>().expect("reg copy Armor");
        assert!(w.component_meta(arm_id).expect("meta").can_copy);

        let prefab = w.spawn_prefab("Unit").expect("prefab");
        w.set_copy(prefab, Pos { x: 11, y: 22 }).expect("upgrade Pos to copyable");
        w.set_copy(prefab, Vel { dx: 1, dy: -1 }).expect("lazy copy Vel");
        let inst = w.instantiate(prefab).expect("instantiate");
        assert_eq!(w.get::<Pos>(inst).expect("pos"), Some(&Pos { x: 11, y: 22 }));
        assert_eq!(w.get::<Vel>(inst).expect("vel"), Some(&Vel { dx: 1, dy: -1 }));
        w.verify_invariants().expect("invariants");
        w.free();
    }
}

#[test]
fn typed_prefab_hierarchy_fluent_entity_tags_and_relations() {
    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");

        let root = w.spawn_ent().expect("root").named("Root").expect("name").id();
        let other = w.spawn_ent().expect("other").named("Companion").expect("name").id();

        let dragon = w
            .spawn_of::<DragonBoss>()
            .expect("spawn_of DragonBoss")
            .with(Pos { x: 10, y: 0 })
            .expect("with Pos")
            .child_of(root)
            .expect("child_of")
            .tag::<Alive>()
            .expect("tag Alive")
            .relate::<AllyRel>(other)
            .expect("relate Ally")
            .named("Smaug")
            .expect("named")
            .id();

        assert_eq!(w.get::<Health>(dragon).expect("hp"), Some(&Health(500)));
        assert_eq!(w.get::<Shield>(dragon).expect("shield"), Some(&Shield(80)));
        assert_eq!(w.get::<Armor>(dragon).expect("armor"), Some(&Armor(5)));
        assert_eq!(w.get::<Pos>(dragon).expect("pos"), Some(&Pos { x: 10, y: 0 }));
        assert_eq!(w.entity_by_name("Smaug"), Some(dragon));

        assert_eq!(w.relation_entity::<super::ChildOf>().expect("child_of"), w.child_of());
        assert_eq!(w.relation_entity::<super::IsA>().expect("is_a"), w.is_a());
        assert_eq!(w.parent_of(dragon).expect("parent"), Some(root));
        assert!(w.has_relation::<super::ChildOf>(dragon, root).expect("has ChildOf"));

        assert!(w.has_tag_typed::<Alive>(dragon).expect("alive"));
        assert!(!w.has_tag_typed::<Stunned>(dragon).expect("not stunned"));
        assert!(w.remove_tag_typed::<Alive>(dragon).expect("untag"));
        assert!(!w.has_tag_typed::<Alive>(dragon).expect("removed"));
        w.entity_mut(dragon).expect("mut").tag::<Alive>().expect("re-tag");
        assert!(w.has_tag_typed::<Alive>(dragon).expect("alive again"));

        assert!(w.has_relation::<AllyRel>(dragon, other).expect("d->o"));
        assert!(w.has_relation::<AllyRel>(other, dragon).expect("o->d"));
        assert!(w.unrelate::<AllyRel>(dragon, other).expect("unrelate"));
        assert!(!w.has_relation::<AllyRel>(other, dragon).expect("mirrored removal"));

        let room = w.spawn().expect("room");
        let tower = w.spawn().expect("tower");
        let city = w.spawn().expect("city");
        w.relate::<LocatedInRel>(room, tower).expect("r->t");
        w.relate::<LocatedInRel>(tower, city).expect("t->c");
        assert!(w.has_transitive_relation::<LocatedInRel>(room, city).expect("transitive"));
        assert!(!w.has_transitive_relation::<LocatedInRel>(city, room).expect("not reverse"));

        let mut health_count = 0usize;
        w.each::<&Health>(|_| {
            health_count += 1;
        })
        .expect("each Health");
        assert_eq!(health_count, 1);

        let bundled = w.spawn_bundle((Pos { x: 1, y: 2 }, Vel { dx: 3, dy: 4 })).expect("bundle");
        assert_eq!(w.get::<Pos>(bundled).expect("p"), Some(&Pos { x: 1, y: 2 }));
        assert_eq!(w.get::<Vel>(bundled).expect("v"), Some(&Vel { dx: 3, dy: 4 }));
        w.verify_invariants().expect("invariants");
        w.free();
    }
}

#[test]
fn typed_queries_chunks_3_and_4_components_filters_and_aliasing_rejection() {
    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");

        let ally_target = w.spawn().expect("ally_target");

        let ship_prefab = w.spawn_prefab("ShipPrefab").expect("prefab");
        w.set_copy(ship_prefab, Pos { x: 999, y: 999 }).expect("prefab pos");
        w.set_copy(ship_prefab, Vel { dx: 100, dy: 100 }).expect("prefab vel");

        let e1 = w
            .spawn_with((Pos { x: 1, y: 2 }, Vel { dx: 10, dy: 20 }))
            .expect("e1")
            .tag::<Alive>()
            .expect("alive")
            .relate::<AllyRel>(ally_target)
            .expect("ally")
            .id();

        let e2 = w
            .spawn_with((Pos { x: 5, y: 6 }, Vel { dx: 2, dy: 3 }, Health(40), Armor(7)))
            .expect("e2")
            .tag::<Alive>()
            .expect("alive")
            .id();

        let e3 = w
            .spawn_with((Pos { x: 10, y: 10 }, Vel { dx: -1, dy: -2 }, Health(80), Armor(12)))
            .expect("e3")
            .tag::<Alive>()
            .expect("alive")
            .tag::<Stunned>()
            .expect("stunned")
            .id();

        w.each::<(&mut Pos, &Vel)>(|(p, v)| {
            p.x += v.dx;
            p.y += v.dy;
        })
        .expect("each 2");
        assert_eq!(w.get::<Pos>(e1).expect("e1"), Some(&Pos { x: 11, y: 22 }));
        assert_eq!(w.get::<Pos>(e2).expect("e2"), Some(&Pos { x: 7, y: 9 }));
        assert_eq!(w.get::<Pos>(e3).expect("e3"), Some(&Pos { x: 9, y: 8 }));
        assert_eq!(w.get::<Pos>(ship_prefab).expect("prefab untouched"), Some(&Pos { x: 999, y: 999 }));

        let mut chunk_tables = 0usize;
        w.each_chunk::<(&mut Pos, &Vel)>(|(ps, vs)| {
            chunk_tables += 1;
            for (p, v) in ps.iter_mut().zip(vs.iter()) {
                p.x += v.dx;
                p.y += v.dy;
            }
        })
        .expect("each_chunk");
        assert_eq!(chunk_tables, 3);
        assert_eq!(w.get::<Pos>(e1).expect("e1"), Some(&Pos { x: 21, y: 42 }));

        let mut visited = CapVec::new();
        w.each_with_entity::<(&Pos, &Vel)>(|ent, _| {
            visited.push(ent);
        })
        .expect("each_with_entity");
        assert_eq!(visited.len(), 3);
        assert!(visited.as_slice().contains(&e1));
        assert!(visited.as_slice().contains(&e2));
        assert!(visited.as_slice().contains(&e3));
        visited.free();

        w.each::<(&mut Health, &Pos, &Armor)>(|(hp, pos, arm)| {
            hp.0 += pos.x + arm.0;
        })
        .expect("each 3");
        assert_eq!(w.get::<Health>(e2).expect("e2 hp"), Some(&Health(40 + 9 + 7)));
        assert_eq!(w.get::<Health>(e3).expect("e3 hp"), Some(&Health(80 + 8 + 12)));

        w.each::<(&mut Pos, &Vel, &Health, &Armor)>(|(p, v, hp, arm)| {
            p.x += v.dx + hp.0 - arm.0;
        })
        .expect("each 4 mut");
        let mut sum_x = 0i32;
        w.each::<(&Pos, &Vel, &Health, &Armor)>(|(p, _, _, _)| {
            sum_x += p.x;
        })
        .expect("each 4 ref");
        assert_eq!(
            sum_x,
            w.get::<Pos>(e2).expect("e2").expect("s").x + w.get::<Pos>(e3).expect("e3").expect("s").x
        );

        let non_stunned_alive = w
            .query::<(&Pos, &Vel)>()
            .with_tag::<Alive>()
            .expect("with Alive")
            .without::<Stunned>()
            .expect("without Stunned")
            .count()
            .expect("count");
        assert_eq!(non_stunned_alive, 2);

        let allied_count = w
            .query::<(&Pos, &Vel)>()
            .with_relation::<AllyRel>(ally_target)
            .expect("with Ally")
            .count()
            .expect("count");
        assert_eq!(allied_count, 1);

        let with_prefabs = w.query::<(&Pos, &Vel)>().include_prefabs().count().expect("count");
        assert_eq!(with_prefabs, 4);

        let pos_id = w.component_id::<Pos>().expect("Pos id");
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
            dup_read_hits += 1;
        })
        .expect("shared duplicate reads ok");
        assert_eq!(dup_read_hits, 3);
        w.verify_invariants().expect("invariants");
        w.free();
    }
}

fn sys_typed_move<'w>(world: &mut World<'w>, alloc: Alloc<'w>) -> Result<(), EcsError> {
    with alloc = alloc {
        world.each::<(&mut Pos, &Vel)>(|(p, v)| {
            p.x += v.dx;
            p.y += v.dy;
        })
    }
}

fn sys_typed_heal<'w>(world: &mut World<'w>, alloc: Alloc<'w>) -> Result<(), EcsError> {
    with alloc = alloc {
        world.each::<&mut Health>(|hp| {
            hp.0 += 5;
        })
    }
}

fn sys_typed_audit<'w>(world: &mut World<'w>, alloc: Alloc<'w>) -> Result<(), EcsError> {
    with alloc = alloc {
        let mut checksum = 0i32;
        world.each::<(&Pos, &Health)>(|(p, hp)| {
            checksum += p.x + p.y + hp.0;
        })?;
        if let Some(sink) = world.entity_by_name("AuditSink") {
            world.set(sink, Damage(checksum))?;
        }
        Ok(())
    }
}

#[test]
fn typed_pipeline_add_query_automatic_disjoint_batching() {
    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");

        let e = w
            .spawn_with((Pos { x: 1, y: 2 }, Vel { dx: 4, dy: 6 }, Health(20)))
            .expect("e")
            .id();
        let sink = w.spawn_named("AuditSink").expect("sink");

        let mut pipe = Pipeline::new();

        let pos_id = w.component_id::<Pos>().expect("Pos id");
        assert_eq!(
            pipe.add_query::<(&mut Pos, &Pos)>(&mut w, Phase::OnUpdate, "bad", sys_typed_move),
            Err(EcsError::ConflictingAccess { id: Id::Component(pos_id) })
        );

        pipe.add_query::<(&mut Pos, &Vel)>(&mut w, Phase::OnUpdate, "move", sys_typed_move)
            .expect("add move");
        pipe.add_query::<&mut Health>(&mut w, Phase::OnUpdate, "heal", sys_typed_heal)
            .expect("add heal");
        pipe.add_query::<(&Pos, &Health)>(&mut w, Phase::OnUpdate, "audit", sys_typed_audit)
            .expect("add audit");

        let schedule = pipe.batches().expect("batches");
        assert_eq!(schedule.phases.len(), 1);
        let update = schedule.phases.as_slice().get(0).expect("OnUpdate");
        let update_batches = schedule.phase_batches(update);
        assert_eq!(update_batches.len(), 2);
        assert_eq!(schedule.batch_systems(&update_batches[0]).len(), 2);
        assert_eq!(schedule.batch_systems(&update_batches[1]).len(), 1);
        schedule.free();

        pipe.run_tick(&mut w).expect("run_tick");
        assert_eq!(w.get::<Pos>(e).expect("pos"), Some(&Pos { x: 5, y: 8 }));
        assert_eq!(w.get::<Health>(e).expect("hp"), Some(&Health(25)));
        assert_eq!(w.get::<Damage>(sink).expect("checksum"), Some(&Damage(5 + 8 + 25)));

        pipe.free();
        w.free();
    }
}

#[test]
fn change_ticks_set_if_changed_and_reverse_relation_indices() {
    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");
        let e1 = w.spawn_named("e1").expect("e1");
        let e2 = w.spawn_named("e2").expect("e2");
        let parent = w.spawn_named("parent").expect("parent");
        let prefab = w.spawn_prefab("BtnStyle").expect("prefab");

        w.set_copy(prefab, Health(100)).expect("pf");
        w.add_pair(e1, w.child_of(), parent).expect("c1");
        w.add_pair(e2, w.child_of(), parent).expect("c2");
        w.add_pair(e1, w.is_a(), prefab).expect("isa1");
        let e3 = w.instantiate(prefab).expect("inst");

        assert_eq!(w.children_slice(parent), &[e1, e2]);
        assert_eq!(w.isa_dependents_slice(prefab), &[e1, e3]);

        let t0 = w.tick();
        assert!(w.set_copy_if_changed(e1, Pos { x: 1, y: 2 }).expect("set1"));
        assert!(w.set_copy_if_changed(e2, Pos { x: 3, y: 4 }).expect("set2"));
        assert!(w.changed_since::<Pos>(e1, 0).expect("ch"));

        let t1 = w.advance_tick();
        assert!(!w.set_copy_if_changed(e1, Pos { x: 1, y: 2 }).expect("noop"));
        assert!(w.set_copy_if_changed(e2, Pos { x: 9, y: 4 }).expect("changed"));

        let mut changed = CapVec::new();
        w.each_changed::<Pos>(t0, |e, _| {
            changed.push(e);
        })
        .expect("each_changed");
        assert_eq!(changed.as_slice(), &[e2], "only e2 changed after t0 (t1={t1})");
        changed.free();

        w.despawn(e1).expect("despawn");
        assert_eq!(w.children_slice(parent), &[e2]);
        assert_eq!(w.isa_dependents_slice(prefab), &[e3]);
        w.free();
    }
}

#[test]
fn glitch_free_push_pull_signals_memos_diamonds_and_incremental_aggregates() {
    use crate::reactive::{IncrementalCount, IncrementalFilter, ReactiveGraph};

    let a = alloc();
    with alloc = a {
        let mut g = ReactiveGraph::new();
        let sig_a = g.signal(2i32).expect("a");
        let flag = g.signal(true).expect("flag");
        let other = g.signal(100i32).expect("other");

        let b = g.memo(move |cx| cx.val(sig_a) % 2).expect("b");
        let c = g.memo(move |cx| cx.val(sig_a) * 2).expect("c");
        let d = g
            .memo(move |cx| {
                if cx.val(flag) {
                    cx.memo_val(b) + cx.memo_val(c)
                } else {
                    cx.val(other)
                }
            })
            .expect("d");

        let parity_memo = g.memo(move |cx| cx.memo_val(b) == 0).expect("pm");

        assert_eq!(g.get_memo(d).expect("d").copied(), Some(4));
        assert_eq!(g.get_memo(parity_memo).expect("pm").copied(), Some(true));

        let evals_before = g.memo_evals;
        assert!(!g.set(sig_a, 2).expect("noop"));
        assert_eq!(g.memo_evals, evals_before);

        let evals_before_even = g.memo_evals;
        assert!(g.set(sig_a, 4).expect("set 4"));
        assert_eq!(g.get_memo(parity_memo).expect("pm2").copied(), Some(true));
        assert_eq!(g.memo_evals - evals_before_even, 1);

        assert_eq!(g.get_memo(d).expect("d2").copied(), Some(8));

        assert!(g.set(flag, false).expect("flag false"));
        assert_eq!(g.get_memo(d).expect("d3").copied(), Some(100));
        let evals_before_a = g.memo_evals;
        assert!(g.set(sig_a, 99).expect("a ignored"));
        assert_eq!(g.get_memo(d).expect("d4").copied(), Some(100));
        assert_eq!(g.memo_evals, evals_before_a, "unsubscribed branch must not recompute d");

        let mut unread = IncrementalCount::<u32>::new(&mut g).expect("cnt");
        let mut filt = IncrementalFilter::<u32>::new(&mut g).expect("filt");
        let unread_sig = unread.signal();
        let double_unread = g.memo(move |cx| cx.val(unread_sig) * 2).expect("du");

        assert!(unread.upsert(&mut g, 1, true).expect("u1"));
        assert!(unread.upsert(&mut g, 2, true).expect("u2"));
        assert!(!unread.upsert(&mut g, 2, true).expect("u2 noop"));
        assert_eq!(g.get_memo(double_unread).expect("du").copied(), Some(4));
        assert!(unread.upsert(&mut g, 1, false).expect("u1 off"));
        assert_eq!(unread.count(), 1);
        assert_eq!(g.get_memo(double_unread).expect("du2").copied(), Some(2));

        assert!(filt.set_match(&mut g, 10, true).expect("f10"));
        assert!(filt.set_match(&mut g, 20, true).expect("f20"));
        assert_eq!(filt.len(), 2);
        assert!(filt.set_match(&mut g, 10, false).expect("f10 off"));
        assert_eq!(filt.matched(), &[20]);

        unread.free();
        filt.free();
        g.free();
    }
}

#[test]
fn flecs_4_2_dont_fragment_ordered_children_and_traversable_traits() {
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
        let mut w = World::new().expect("world");
        let _ = w.mark_tag_dont_fragment::<HoverTag>().expect("df tag");

        let e1 = w.spawn_named("row1").expect("e1");
        let e2 = w.spawn_named("row2").expect("e2");
        let e3 = w.spawn_named("row3").expect("e3");
        let parent = w.spawn_named("list").expect("list");
        w.set_copy(e1, Pos { x: 1, y: 1 }).expect("p1");
        w.set_copy(e2, Pos { x: 2, y: 2 }).expect("p2");

        let (t_before, row_before) = w.entity_table(e1).expect("tbl");
        let tables_before = w.table_count();

        w.add_tag_typed::<HoverTag>(e1).expect("hover on");
        assert!(w.has_tag_typed::<HoverTag>(e1).expect("has hover"));
        assert_eq!(w.entity_table(e1).expect("tbl2"), (t_before, row_before));
        assert_eq!(w.table_count(), tables_before, "DontFragment tag creates 0 new tables");

        w.relate::<InspectsRel>(e1, e2).expect("rel1");
        assert!(w.has_relation::<InspectsRel>(e1, e2).expect("has1"));
        w.relate::<InspectsRel>(e1, e3).expect("rel2");
        assert!(!w.has_relation::<InspectsRel>(e1, e2).expect("replaced"));
        assert!(w.has_relation::<InspectsRel>(e1, e3).expect("has2"));
        assert_eq!(w.entity_table(e1).expect("tbl3"), (t_before, row_before));

        w.relate::<DependsRel>(e1, e2).expect("d1");
        w.relate::<DependsRel>(e2, e3).expect("d2");
        assert!(w.relate::<DependsRel>(e3, e1).is_err(), "Traversable/Acyclic rejects cycle");
        let chain = w.traverse_up::<DependsRel>(e1).expect("up");
        assert_eq!(chain.as_slice(), &[e2, e3]);
        chain.free();

        w.relate::<crate::ChildOf>(e1, parent).expect("c1");
        w.relate::<crate::ChildOf>(e2, parent).expect("c2");
        w.relate::<crate::ChildOf>(e3, parent).expect("c3");
        assert_eq!(w.children_slice(parent), &[e1, e2, e3]);
        w.set_child_order(parent, &[e3, e1, e2]).expect("reorder");
        assert_eq!(w.children_slice(parent), &[e3, e1, e2]);
        w.free();
    }
}

// -----------------------------------------------------------------------------
// Flecs 4.2 Complete Primitive Parity Causal Tests (Rule 23 + `blaze-sim` DST)
// -----------------------------------------------------------------------------

#[test]
fn flecs_4_2_parent_component_storage_1000_nodes_zero_fragmentation() {
    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");
        let pos_cid = w.register_copy::<Pos>().expect("Pos");

        // Pre-warm the single `[Pos, Parent, ParentDepth]` archetype on the first node so we can
        // prove that nesting 999 more distinct parents creates ZERO additional archetype tables!
        let root = w.spawn().expect("root");
        w.set_copy(root, Pos { x: 0, y: 0 }).expect("root pos");

        let first_child = w.spawn().expect("child 1");
        w.set_copy(first_child, Pos { x: 1, y: 0 }).expect("c1 pos");
        w.set_parent(first_child, root).expect("c1 -> root");

        let tables_after_first = w.table_count();
        let (shared_tid, _) = w.entity_table(first_child).expect("c1 table");

        // Build 998 more nested nodes (1,000 total entities across deep chains + wide branches).
        let mut nodes = CapVec::<Entity>::new();
        nodes.try_push(root).expect("push root");
        nodes.try_push(first_child).expect("push c1");
        for i in 2usize..1000 {
            let e = w.spawn().expect("node");
            let x = i32::try_from(i).expect("i32");
            w.set_copy(e, Pos { x, y: 0 }).expect("pos");
            let parent = nodes.as_slice()[i / 2];
            w.set_parent(e, parent).expect("set_parent");
            nodes.try_push(e).expect("push node");
        }

        // Rule-23 causal assertion: ALL 999 parented entities share ONE archetype table!
        assert_eq!(
            w.table_count(),
            tables_after_first,
            "1,000 nested Parent entities must create 0 extra archetype tables"
        );
        for &child in &nodes.as_slice()[1..] {
            let (tid, _) = w.entity_table(child).expect("child table");
            assert_eq!(tid, shared_tid);
        }

        // Verify exact ParentDepth and topological parent-before-child `query_parent_cascade`.
        let leaf = nodes.as_slice()[999];
        assert!(w.parent_depth_of(leaf).expect("depth") >= 8);
        assert_eq!(w.parent_children_slice(root).len(), 2);

        // Cycle rejection on `set_parent`.
        assert!(matches!(
            w.set_parent(root, leaf),
            Err(EcsError::HierarchyCycle { .. })
        ));

        let spec = QuerySpec::new().with_component(pos_cid).expect("spec").cascade_parent();
        let ordered = w.query_parent_cascade(&spec).expect("cascade_parent");
        assert_eq!(ordered.len(), 1000);
        assert_eq!(ordered.as_slice()[0], root);

        // Verify topological invariant: every node appears strictly AFTER its Parent!
        let mut pos_in_order = CapFlatMap::<Entity, usize>::new();
        for (idx, &e) in ordered.as_slice().iter().enumerate() {
            assert!(matches!(pos_in_order.try_insert(e, idx), Ok(None)));
        }
        for &e in &nodes.as_slice()[1..] {
            let p = w.get::<Parent>(e).expect("parent").expect("some").0;
            assert!(
                pos_in_order.get(&p).expect("p idx") < pos_in_order.get(&e).expect("e idx"),
                "parent must precede child in cascade_parent order"
            );
        }
        pos_in_order.free();
        ordered.free();
        spec.free();

        // Reparenting subtree updates descendant depths cleanly.
        let branch = nodes.as_slice()[2];
        let old_depth = w.parent_depth_of(branch).expect("old depth");
        w.set_parent(branch, first_child).expect("reparent branch");
        assert_eq!(w.parent_depth_of(branch).expect("new depth"), old_depth + 1);

        // Despawning root cascades through `Parent` children index to despawn all 1,000 nodes.
        w.despawn(root).expect("despawn root");
        assert!(!w.is_alive(leaf));
        assert!(!w.is_alive(first_child));
        nodes.free();
        w.verify_invariants().expect("invariants");
        w.free();
    }
}

#[test]
fn resolved_slot_iteration_borrows_names_and_preserves_generations() {
    let a = alloc();
    with alloc = a {
        let root = Entity::from_parts(1, 1);
        let body = Entity::from_parts(2, 8);
        let title = Entity::from_parts(3, 17);
        let mut inst = super::TreeInstance { root, entities: CapVec::new(), slots: CapFlatMap::new() };
        assert_eq!(inst.slots().len(), 0);
        inst.entities.push(root);
        for (key, child) in [("title", title), ("body", body)] {
            inst.entities.push(child);
            let name = blaze_own::cap::String::try_from_str(key).expect("name");
            assert_eq!(super::guarded::insert_linear_key(&mut inst.slots, name, child).expect("slot"), None);
        }
        assert_eq!(inst.slots().len(), 2);
        assert!(inst.slots().eq([("body", body), ("title", title)]));
        inst.free();
    }
}

#[test]
fn flecs_4_2_prefab_slots_tree_spawner_on_instantiate_and_reactive_templates() {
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
        let mut w = World::new().expect("world");
        let _ = w.register_copy::<ThemeProp>().expect("ThemeProp");
        let _ = w.register_copy::<Tint>().expect("Tint");
        let _ = w.register_copy::<SharedStyle>().expect("SharedStyle");
        let _ = w.register_copy::<PrefabEditorNote>().expect("PrefabEditorNote");

        // Configure Flecs 4.2 `OnInstantiate::{Copy, Inherit, DontInherit}` policies!
        w.set_on_instantiate::<ThemeProp>(OnInstantiate::Copy).expect("Copy");
        w.set_on_instantiate::<SharedStyle>(OnInstantiate::Inherit).expect("Inherit");
        w.set_on_instantiate::<PrefabEditorNote>(OnInstantiate::DontInherit).expect("DontInherit");

        // Base multi-level prefab tree: `PanelPrefab` -> slot("header"), slot("body") -> slot("title")
        let panel = w.spawn_prefab("PanelPrefab").expect("panel");
        w.set_copy(panel, ThemeProp { accent: 0xAA_00_FF }).expect("theme");
        w.set_copy(panel, SharedStyle(77)).expect("shared");
        w.set_copy(panel, PrefabEditorNote(999)).expect("note");

        let header = w.spawn_prefab("PanelHeader").expect("header");
        w.set_parent(header, panel).expect("header -> panel");
        w.add_slot(header, panel, "header").expect("slot header");

        let body = w.spawn_prefab("PanelBody").expect("body");
        w.set_parent(body, panel).expect("body -> panel");
        w.add_slot(body, panel, "body").expect("slot body");
        w.set_copy(body, Tint(0)).expect("body tint");

        let title = w.spawn_prefab("HeaderTitle").expect("title");
        w.set_parent(title, header).expect("title -> header");
        w.add_slot(title, panel, "title").expect("slot title");

        // Reactive Template rule: whenever `ThemeProp` changes on a `PanelPrefab` instance,
        // automatically compute and push `Tint(prop.accent)` onto its `"body"` slot!
        w.bind_template::<ThemeProp, Tint, _>(panel, "body", |p| Tint(p.accent))
            .expect("bind_template");

        // Prefab Variant inheriting from `PanelPrefab` with overridden default `ThemeProp`.
        let dark_panel = w.spawn_prefab("DarkPanelPrefab").expect("dark_panel");
        w.add_pair(dark_panel, w.is_a(), panel).expect("dark IsA panel");
        w.set_copy(dark_panel, ThemeProp { accent: 0x11_22_33 }).expect("dark theme");

        // Compile & instantiate recursive prefab tree in one fast pass!
        let spawner_nodes = w.compile_tree_spawner(panel).expect("spawner").node_count();
        assert_eq!(spawner_nodes, 4);

        let inst = w.instantiate_tree(panel).expect("instantiate_tree");
        assert_eq!(inst.len(), 4);
        let body_inst = inst.slot("body").expect("body slot");
        let header_inst = inst.slot("header").expect("header slot");
        let title_inst = inst.slot("title").expect("title slot");
        assert_eq!(inst.slots().len(), 3);
        assert!(inst.slots().eq([("body", body_inst), ("header", header_inst), ("title", title_inst)]));
        assert_eq!(w.slot(inst.root, "body"), Some(body_inst));
        assert_eq!(w.get::<Parent>(title_inst).expect("title parent"), Some(&Parent(header_inst)));

        // Verify `OnInstantiate` policies:
        // - Copy: ThemeProp copied directly onto `inst.root`
        assert_eq!(w.get::<ThemeProp>(inst.root).expect("copy"), Some(&ThemeProp { accent: 0xAA_00_FF }));
        // - Inherit: SharedStyle NOT copied onto `inst.root`, read via `get_inherited`!
        assert_eq!(w.get::<SharedStyle>(inst.root).expect("not copied"), None);
        assert_eq!(w.get_inherited::<SharedStyle>(inst.root).expect("inherited"), Some(&SharedStyle(77)));
        // - DontInherit: PrefabEditorNote neither copied nor inherited!
        assert_eq!(w.get::<PrefabEditorNote>(inst.root).expect("not copied"), None);
        assert_eq!(w.get_inherited::<PrefabEditorNote>(inst.root).expect("not inherited"), None);

        // Reactive template evaluated on instantiation!
        assert_eq!(w.get::<Tint>(body_inst).expect("initial tint"), Some(&Tint(0xAA_00_FF)));

        // Mutating `ThemeProp` on `inst.root` reactively propagates updated `Tint` to `body_inst`!
        w.set_copy(inst.root, ThemeProp { accent: 0xFF_66_00 }).expect("update theme");
        assert_eq!(w.get::<Tint>(body_inst).expect("reactive tint"), Some(&Tint(0xFF_66_00)));

        // Prefab Variant inherits the tree structure + reactive template rule with its own default!
        let dark_inst = w.instantiate_tree(dark_panel).expect("dark instantiate_tree");
        let dark_body = dark_inst.slot("body").expect("dark body slot");
        assert_eq!(dark_inst.slots().len(), 3);
        for (name, child) in dark_inst.slots() {
            assert_eq!(dark_inst.slot(name), Some(child));
            assert_ne!(inst.slot(name), Some(child));
        }
        assert_eq!(w.get::<Tint>(dark_body).expect("dark initial tint"), Some(&Tint(0x11_22_33)));

        inst.free();
        dark_inst.free();
        w.verify_invariants().expect("invariants");
        w.free();
    }
}

#[test]
fn flecs_4_2_explicit_deferral_nested_and_mid_query_mutation() {
    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");
        let dead_tag = w.spawn_named("MarkedDead").expect("dead tag");

        let e1 = w.spawn_with((Pos { x: 1, y: 0 }, Health(10))).expect("e1").id();
        let e2 = w.spawn_with((Pos { x: 2, y: 0 }, Health(0))).expect("e2").id();
        let e3 = w.spawn_with((Pos { x: 3, y: 0 }, Health(25))).expect("e3").id();

        // Underflow protection when defer depth is 0.
        assert_eq!(w.defer_end(), Err(EcsError::DeferDepthUnderflow));

        // Nested explicit deferral (`defer_begin` + linear `DeferGuard`).
        w.defer_begin();
        assert_eq!(w.defer_depth(), 1);
        let guard = w.defer_guard();
        assert_eq!(w.defer_depth(), 2);

        // Queue structural mutations (set, tag, despawn) mid-iteration without invalidating tables!
        let mut visited = 0usize;
        let mut to_kill = Entity::NULL;
        w.each_with_entity::<(&Pos, &Health)>(|ent, (_pos, hp)| {
            visited += 1;
            if hp.0 <= 0 {
                to_kill = ent;
            }
        })
        .expect("iterate during defer");
        assert_eq!(visited, 3);
        assert_eq!(to_kill, e2);

        w.set_copy(e1, Vel { dx: 9, dy: 9 }).expect("defer set Vel");
        w.add_tag(e3, dead_tag).expect("defer add tag");
        w.despawn(e2).expect("defer despawn");

        // While depth > 0, none of the queued structural changes have been applied yet!
        assert_eq!(w.get::<Vel>(e1).expect("not flushed"), None);
        assert!(!w.has_tag(e3, dead_tag).expect("not flushed"));
        assert!(w.is_alive(e2));

        // Ending inner guard decrements depth 2 -> 1 (still deferred!).
        guard.end(&mut w).expect("end inner");
        assert_eq!(w.defer_depth(), 1);
        assert!(w.is_alive(e2));

        // Ending outer defer flushes the command queue deterministically!
        w.defer_end().expect("end outer");
        assert_eq!(w.defer_depth(), 0);
        assert_eq!(w.get::<Vel>(e1).expect("flushed Vel"), Some(&Vel { dx: 9, dy: 9 }));
        assert!(w.has_tag(e3, dead_tag).expect("flushed tag"));
        assert!(!w.is_alive(e2));

        w.verify_invariants().expect("invariants");
        w.free();
    }
}

#[test]
fn flecs_4_2_sparse_components_and_can_toggle_zero_archetype_moves() {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct TempBuff(i32);

    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");
        let _ = w.register_copy::<Pos>().expect("Pos");
        let _ = w.register_toggleable::<Vel>().expect("toggleable Vel");
        let _ = w.register_sparse::<TempBuff>().expect("sparse TempBuff");

        let e1 = w.spawn_with((Pos { x: 1, y: 0 }, Vel { dx: 10, dy: 0 })).expect("e1").id();
        let e2 = w.spawn_with((Pos { x: 2, y: 0 }, Vel { dx: 20, dy: 0 })).expect("e2").id();
        let e3 = w.spawn_with((Pos { x: 3, y: 0 }, Vel { dx: 30, dy: 0 })).expect("e3").id();

        let moves_before = w.archetype_moves();
        let tables_before = w.table_count();

        // 1. Sparse component attach / update / remove -> ZERO archetype moves & ZERO new tables!
        w.set(e1, TempBuff(5)).expect("sparse set 1");
        w.set(e2, TempBuff(15)).expect("sparse set 2");
        assert_eq!(w.get::<TempBuff>(e1).expect("get sparse"), Some(&TempBuff(5)));
        w.set(e1, TempBuff(9)).expect("sparse update");
        assert_eq!(w.get::<TempBuff>(e1).expect("get updated"), Some(&TempBuff(9)));
        assert!(w.remove::<TempBuff>(e2).expect("sparse remove"));
        assert_eq!(w.get::<TempBuff>(e2).expect("gone"), None);
        assert_eq!(w.archetype_moves(), moves_before, "Sparse component must perform 0 archetype moves");
        assert_eq!(w.table_count(), tables_before, "Sparse component must create 0 new tables");

        // 2. CanToggle disable / enable -> ZERO archetype moves, data preserved, queries skip row!
        w.disable::<Vel>(e2).expect("disable Vel on e2");
        assert!(!w.is_enabled::<Vel>(e2).expect("is_enabled false"));
        assert!(w.is_enabled::<Vel>(e1).expect("is_enabled true"));
        assert_eq!(w.archetype_moves(), moves_before, "CanToggle disable must perform 0 moves");
        assert_eq!(w.get::<Vel>(e2).expect("data preserved"), Some(&Vel { dx: 20, dy: 0 }));

        // Typed query `each` skips disabled `e2`!
        let mut sum_dx = 0i32;
        w.each::<(&Pos, &Vel)>(|(_p, v)| {
            sum_dx += v.dx;
        })
        .expect("each skips disabled");
        assert_eq!(sum_dx, 40, "e1(10) + e3(30); disabled e2(20) skipped");

        // DSL query ALSO skips disabled `e2`!
        let mut dsl_sum = 0i32;
        let dsl_n = w
            .exec_dsl_query("[in] Pos, [in] Vel", |row| {
                dsl_sum += row.get::<Vel>()?.dx;
                Ok(())
            })
            .expect("dsl skips disabled");
        assert_eq!(dsl_n, 2);
        assert_eq!(dsl_sum, 40);

        // Re-enable `e2`: still 0 moves, now visited again!
        w.enable::<Vel>(e2).expect("enable Vel");
        assert!(w.is_enabled::<Vel>(e2).expect("re-enabled"));
        assert_eq!(w.archetype_moves(), moves_before, "CanToggle enable must perform 0 moves");
        let mut sum_after = 0i32;
        w.each::<(&Pos, &Vel)>(|(_p, v)| {
            sum_after += v.dx;
        })
        .expect("each after re-enable");
        assert_eq!(sum_after, 60);

        // Disabling a non-toggleable component (`Pos`) is cleanly refused!
        let pos_cid = w.component_id::<Pos>().expect("Pos cid");
        assert_eq!(w.disable::<Pos>(e1), Err(EcsError::ComponentNotToggleable(pos_cid)));

        w.verify_invariants().expect("invariants");
        w.free();
    }
}

#[test]
fn with_rules_do_not_expand_through_despawned_pair_targets() {
    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");
        let trigger = w.spawn().expect("trigger");
        let rel = w.spawn().expect("relation");
        let target = w.spawn().expect("target");
        let implied = w.spawn().expect("implied");
        let sibling = w.spawn().expect("sibling");
        let pair = Id::Pair(rel, target);
        w.add_with_trait(Id::Tag(trigger), pair).expect("first hop");
        w.add_with_trait(pair, Id::Tag(implied)).expect("second hop");
        w.add_with_trait(Id::Tag(trigger), Id::Tag(sibling)).expect("direct rule");
        w.despawn(target).expect("remove intermediate target");
        let holder = w.spawn().expect("holder");
        assert!(matches!(
            w.add_with_trait(Id::Tag(trigger), pair),
            Err(EcsError::DeadEntity(dead)) if dead == target
        ));
        w.add_tag(holder, trigger).expect("trigger");
        assert!(!w.has_tag(holder, implied).expect("no stale implication"));
        assert!(w.has_tag(holder, sibling).expect("live rule survives"));
        w.verify_invariants().expect("invariants");
        w.free();
    }
}

#[test]
fn flecs_4_2_monitor_data_bearing_pairs_and_relationship_traits() {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct Amount(u32);

    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");
        let pos_cid = w.register_copy::<Pos>().expect("Pos");
        let vel_cid = w.register_copy::<Vel>().expect("Vel");

        // 1. Multi-term `Monitor` observer: fires ONCE on Enter and ONCE on Leave!
        let mon_spec = QuerySpec::new()
            .with_component(pos_cid)
            .expect("pos")
            .with_component(vel_cid)
            .expect("vel");
        let mon = w.monitor(mon_spec).expect("monitor");

        let e = w.spawn().expect("e");
        w.set_copy(e, Pos { x: 1, y: 1 }).expect("pos only -> not entered yet");
        assert_eq!(w.monitor_events(mon).expect("ev").len(), 0);
        w.set_copy(e, Vel { dx: 2, dy: 2 }).expect("vel -> OnEnter!");
        assert_eq!(w.monitor_events(mon).expect("ev").len(), 1);
        assert_eq!(w.monitor_events(mon).expect("ev")[0].kind, EventKind::OnEnter);
        // Updating component or adding Health must NOT re-fire OnEnter!
        w.set_copy(e, Pos { x: 5, y: 5 }).expect("update pos");
        w.set_copy(e, Health(100)).expect("add health");
        assert_eq!(w.monitor_events(mon).expect("ev").len(), 1);
        // Removing Vel transitions out -> OnLeave!
        w.remove::<Vel>(e).expect("remove vel -> OnLeave");
        assert_eq!(w.monitor_events(mon).expect("ev").len(), 2);
        assert_eq!(w.monitor_events(mon).expect("ev")[1].kind, EventKind::OnLeave);

        // 2. Data-bearing pairs: `(Amount, Gold)` and `(Amount, Wood)`!
        let gold = w.spawn_named("Gold").expect("Gold");
        let wood = w.spawn_named("Wood").expect("Wood");
        w.set_pair::<Amount>(e, gold, Amount(100)).expect("set gold");
        w.set_pair::<Amount>(e, wood, Amount(25)).expect("set wood");
        assert_eq!(w.get_pair::<Amount>(e, gold).expect("get gold"), Some(&Amount(100)));
        assert_eq!(w.get_pair::<Amount>(e, wood).expect("get wood"), Some(&Amount(25)));
        if let Some(amt) = w.get_pair_mut::<Amount>(e, gold).expect("mut gold") {
            amt.0 += 50;
        }
        assert_eq!(w.get_pair::<Amount>(e, gold).expect("get gold 2"), Some(&Amount(150)));
        assert!(w.remove_pair_data::<Amount>(e, wood).expect("rm wood"));
        assert_eq!(w.get_pair::<Amount>(e, wood).expect("wood gone"), None);

        // 3. `OneOf`: target MUST be a child of the configured scope!
        let food_scope = w.spawn_named("Food").expect("Food");
        let apple = w.spawn_named("Apple").expect("Apple");
        w.add_pair(apple, w.child_of(), food_scope).expect("apple in Food");
        let rock = w.spawn_named("Rock").expect("Rock");
        let eats = w.spawn_named("Eats").expect("Eats");
        w.set_one_of(eats, food_scope).expect("OneOf(Food)");
        w.add_pair(e, eats, apple).expect("apple allowed");
        assert!(matches!(
            w.add_pair(e, eats, rock),
            Err(EcsError::OneOfViolation { .. })
        ));

        // 4. `Union`: exclusive + non-fragmenting (0 archetype moves)!
        let state_rel = w.spawn_named("MoveState").expect("MoveState");
        w.mark_union(state_rel).expect("Union");
        let idle = w.spawn_named("Idle").expect("Idle");
        let running = w.spawn_named("Running").expect("Running");
        let moves_before = w.archetype_moves();
        w.add_pair(e, state_rel, idle).expect("state idle");
        assert!(w.has_pair(e, state_rel, idle).expect("has idle"));
        w.add_pair(e, state_rel, running).expect("state running");
        assert!(!w.has_pair(e, state_rel, idle).expect("exclusive replaced"));
        assert!(w.has_pair(e, state_rel, running).expect("has running"));
        assert_eq!(w.archetype_moves(), moves_before, "Union must perform 0 archetype moves");

        // 5. `With` trait: adding trigger auto-attaches required tag/pair!
        let flying = w.spawn_named("Flying").expect("Flying");
        let airborne = w.spawn_named("Airborne").expect("Airborne");
        w.add_with_trait(Id::Tag(flying), Id::Tag(airborne)).expect("With");
        w.add_tag(e, flying).expect("add Flying");
        assert!(w.has_tag(e, airborne).expect("With auto-attached Airborne"));

        // 6. `OnDeleteTarget::{Remove, Delete, Panic}`!
        let owns_rem = w.spawn_named("LikesRem").expect("LikesRem");
        w.set_on_delete_target(owns_rem, OnDeletePolicy::Remove).expect("Remove");
        let t_rem = w.spawn().expect("t_rem");
        w.add_pair(e, owns_rem, t_rem).expect("pair rem");
        w.despawn(t_rem).expect("despawn t_rem");
        assert!(w.is_alive(e));
        assert!(!w.has_pair(e, owns_rem, t_rem).expect("pair stripped"));

        let owns_del = w.spawn_named("BoundDel").expect("BoundDel");
        w.set_on_delete_target(owns_del, OnDeletePolicy::Delete).expect("Delete");
        let victim = w.spawn().expect("victim");
        let t_del = w.spawn().expect("t_del");
        w.add_pair(victim, owns_del, t_del).expect("pair del");
        w.despawn(t_del).expect("despawn t_del cascades to victim");
        assert!(!w.is_alive(victim));

        let owns_panic = w.spawn_named("Protected").expect("Protected");
        w.set_on_delete_target(owns_panic, OnDeletePolicy::Panic).expect("Panic");
        let t_panic = w.spawn().expect("t_panic");
        w.add_pair(e, owns_panic, t_panic).expect("pair panic");
        assert!(matches!(
            w.despawn(t_panic),
            Err(EcsError::OnDeleteTargetPanic { .. })
        ));
        assert!(w.is_alive(t_panic), "Panic policy must refuse without deleting target");
        assert!(w.is_alive(e), "Panic policy must leave holder alive");

        // 7. `Any` (`_`) builtin matches any target in a query!
        let any_spec = QuerySpec::new().with_pair(eats, w.any()).expect("any spec");
        let any_hits = w.query_entities(&any_spec).expect("any query");
        assert_eq!(any_hits.as_slice(), &[e]);
        any_hits.free();
        any_spec.free();

        w.verify_invariants().expect("invariants");
        w.free();
    }
}

#[test]
fn flecs_4_2_group_by_order_by_scene_builder_and_binary_snapshot_roundtrip() {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct GameConfig {
        gravity: i32,
    }

    impl SnapshotCodec for GameConfig {
        fn encode_snapshot(&self, out: &mut CapVec<u8>) -> Result<(), EcsError>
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
        fn encode_snapshot(&self, out: &mut CapVec<u8>) -> Result<(), EcsError>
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
        let mut w = World::new().expect("world");
        let pos_cid = w.register_copy_codec::<Pos>().expect("Pos");
        let _ = w.register_copy_codec::<Vel>().expect("Vel");
        let _ = w.register_toggleable::<Vel>().expect("toggle Vel");
        let _ = w.register_copy_codec::<Health>().expect("Health");
        let _ = w.register_copy_codec::<GameConfig>().expect("GameConfig");
        let _ = w.register_sparse::<SparseMana>().expect("SparseMana");
        let _ = w.register_codec::<SparseMana>().expect("SparseMana codec");

        // Zero-macro typed `SceneBuilder`!
        let faction = w.spawn_named("Faction").expect("Faction");
        let red = w.spawn_named("Red").expect("Red");
        let blue = w.spawn_named("Blue").expect("Blue");

        let (e1, e2, e3) = {
            let mut sb = SceneBuilder::with_parent_storage(&mut w);
            let _ = sb.singleton(GameConfig { gravity: -981 }).expect("singleton");
            let root = sb
                .entity("Hero", |scene: &mut SceneBuilder<'_, '_>, e: Entity| {
                    let world = scene.world_mut();
                    world.set_copy(e, Pos { x: 30, y: 1 })?;
                    world.set_copy(e, Vel { dx: 1, dy: 0 })?;
                    world.set_copy(e, Health(100))
                })
                .expect("hero");
            let c1 = sb
                .entity("Wingman1", |scene: &mut SceneBuilder<'_, '_>, e: Entity| {
                    let world = scene.world_mut();
                    world.set_parent(e, root)?;
                    world.set_copy(e, Pos { x: 10, y: 2 })?;
                    world.set_copy(e, Vel { dx: 2, dy: 0 })
                })
                .expect("w1");
            let c2 = sb
                .entity("Wingman2", |scene: &mut SceneBuilder<'_, '_>, e: Entity| {
                    let world = scene.world_mut();
                    world.set_parent(e, root)?;
                    world.set_copy(e, Pos { x: 20, y: 3 })?;
                    world.set_copy(e, Vel { dx: 3, dy: 0 })
                })
                .expect("w2");
            (root, c1, c2)
        };

        w.add_pair(e1, faction, blue).expect("e1 blue");
        w.add_pair(e2, faction, red).expect("e2 red");
        w.add_pair(e3, faction, blue).expect("e3 blue");
        w.set(e2, SparseMana(77)).expect("sparse mana");
        w.disable::<Vel>(e3).expect("disable Vel on e3");
        w.set_pair::<Health>(e1, red, Health(555)).expect("data pair");

        // `group_by` partitions matching entities into contiguous group slices!
        let g_spec = QuerySpec::new().with_component(pos_cid).expect("spec").group_by(faction);
        let grouped = w.query_grouped(&g_spec).expect("query_grouped");
        assert_eq!(grouped.groups.len(), 2);
        let total_grouped: usize =
            grouped.groups.as_slice().iter().map(|g| grouped.group_entities(g).len()).sum();
        assert_eq!(total_grouped, 3);
        grouped.free();
        g_spec.free();

        // `order_by` sorts deterministically by Pos.x ascending: e2(10), e3(20), e1(30)!
        let o_spec = QuerySpec::new().with_component(pos_cid).expect("spec");
        let ordered = w
            .query_ordered_by(&o_spec, |world, ent| {
                world.get::<Pos>(ent).ok().flatten().map_or(i32::MAX, |p| p.x)
            })
            .expect("order_by");
        assert_eq!(ordered.as_slice(), &[e2, e3, e1]);
        ordered.free();
        o_spec.free();

        // Full deterministic binary snapshot SAVE -> RESTORE into a brand-new World!
        let bytes1 = w.save_snapshot().expect("save 1");
        let bytes2 = w.save_snapshot().expect("save 2");
        assert_eq!(bytes1.as_slice(), bytes2.as_slice(), "binary snapshot must be deterministic");

        let mut w2 = World::new().expect("world 2");
        let restored_pos = w2.register_copy_codec::<Pos>().expect("Pos");
        let _ = w2.register_copy_codec::<Vel>().expect("Vel");
        let _ = w2.register_toggleable::<Vel>().expect("toggle Vel");
        let _ = w2.register_copy_codec::<Health>().expect("Health");
        let _ = w2.register_copy_codec::<GameConfig>().expect("GameConfig");
        let _ = w2.register_sparse::<SparseMana>().expect("SparseMana");
        // The missing sparse codec fails after the dense rows have replayed.
        let original = w2.spawn_named("Original").expect("existing entity");
        w2.set(original, Pos { x: 7, y: 9 }).expect("existing position");
        let mut cached = CachedQuery::new(
            QuerySpec::new().with_component(restored_pos).expect("position query"),
        );
        let prefix = w2.table_count();
        assert_eq!(w2.sync_query(&mut cached).expect("prime"), prefix);
        let mut dsl = w2.compile_cached_dsl_query("changed(Pos)").expect("cached DSL");
        let mut explicit = w2.compile_cached_dsl_query("changed(Pos)").expect("explicit DSL");
        assert_eq!(w2.exec_cached_dsl_query(&mut dsl, |_| Ok(())).expect("prime DSL"), 1);
        let prior_tick = w2.tick();
        assert!(w2.restore_snapshot(bytes1.as_slice()).is_err());
        assert_eq!(w2.sync_query(&mut cached).expect("failed restore keeps tables"), 0);
        dsl.sync(&w2).expect("sync after rejected snapshot");
        assert_eq!(dsl.last_exec_tick(), prior_tick);
        assert_eq!(w2.entity_by_name("Original"), Some(original));
        assert_eq!(w2.get::<Pos>(original).expect("unchanged"), Some(&Pos { x: 7, y: 9 }));
        assert_eq!(w2.entity_by_name("Hero"), None);
        w2.verify_invariants().expect("failed restore preserved world");
        let _ = w2.register_codec::<SparseMana>().expect("SparseMana codec");

        // Corrupted snapshot refused cleanly.
        assert!(matches!(
            w2.restore_snapshot(b"BAD!"),
            Err(EcsError::InvalidSnapshot { .. })
        ));

        w2.restore_snapshot(bytes1.as_slice()).expect("restore_snapshot");
        assert_eq!(w2.sync_query(&mut cached).expect("scan appended tables"), w2.table_count() - prefix);
        assert_eq!(w2.sync_query(&mut cached).expect("steady"), 0);
        dsl.sync(&w2).expect("sync restored timeline");
        assert_eq!(dsl.last_exec_tick(), 0);
        assert!(w2.exec_cached_dsl_query(&mut dsl, |_| Ok(())).expect("restored rows") > 0);
        explicit.set_changed_since(w2.tick());
        assert_eq!(w2.exec_cached_dsl_query(&mut explicit, |_| Ok(())).expect("override"), 0);
        explicit.free();
        dsl.free();
        cached.free();
        assert!(!w2.is_alive(original));
        w2.verify_invariants().expect("restored invariants");

        let r_hero = w2.entity_by_name("Hero").expect("restored Hero");
        let r_w1 = w2.entity_by_name("Wingman1").expect("restored Wingman1");
        let r_w2 = w2.entity_by_name("Wingman2").expect("restored Wingman2");
        let r_red = w2.entity_by_name("Red").expect("restored Red");
        let r_faction = w2.entity_by_name("Faction").expect("restored Faction");

        assert_eq!(w2.singleton::<GameConfig>().expect("cfg"), Some(&GameConfig { gravity: -981 }));
        assert_eq!(w2.get::<Pos>(r_hero).expect("pos"), Some(&Pos { x: 30, y: 1 }));
        assert_eq!(w2.get::<Parent>(r_w1).expect("parent"), Some(&Parent(r_hero)));
        assert_eq!(w2.get::<SparseMana>(r_w1).expect("sparse"), Some(&SparseMana(77)));
        assert!(!w2.is_enabled::<Vel>(r_w2).expect("disabled bit round-tripped"));
        assert!(w2.has_pair(r_w1, r_faction, r_red).expect("pair round-tripped"));
        assert_eq!(w2.get_pair::<Health>(r_hero, r_red).expect("data pair"), Some(&Health(555)));

        bytes1.free();
        bytes2.free();
        w2.free();
        w.free();
    }
}

#[test]
fn blaze_sim_flecs_4_2_sparse_toggle_parent_defer_dst() {
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct SimSparse(i32);

    let config = Config { first: 2026_4200, ..Config::cases(64) };
    blaze_sim::check(config, |tape| {
        let a = alloc();
        with alloc = a {
            let mut w = World::new()
                .map_err(|e| Broke::Oracle(format_in!(a, "init: {e}").as_str().into()))?;
            let setup = (|| -> Result<(), Broke> {
                w.register_copy::<Pos>()
                    .map_err(|e| Broke::Oracle(format_in!(a, "Pos: {e}").as_str().into()))?;
                w.register_toggleable::<Vel>()
                    .map_err(|e| Broke::Oracle(format_in!(a, "Vel: {e}").as_str().into()))?;
                w.register_sparse::<SimSparse>()
                    .map_err(|e| Broke::Oracle(format_in!(a, "Sparse: {e}").as_str().into()))?;
                Ok(())
            })();
            if let Err(e) = setup {
                w.free();
                return Err(e);
            }

            let mut ents = CapVec::<Entity>::new();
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
                                res = Err(Broke::Oracle(format_in!(a, "spawn with Pos and Vel: {err}").as_str().into()));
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
                                res = Err(Broke::Oracle(format_in!(a, "set sparse: {err}").as_str().into()));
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
                                res = Err(Broke::Oracle(format_in!(a, "toggle Vel: {err}").as_str().into()));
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
                                    res = Err(Broke::Oracle(format_in!(a, "set parent: {err}").as_str().into()));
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
                                    res = Err(Broke::Oracle(format_in!(a, "defer_end: {e}").as_str().into()));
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
                                res = Err(Broke::Oracle(format_in!(a, "despawn: {err}").as_str().into()));
                                break;
                            }
                        }
                    }
                    _ => {}
                }
                if w.defer_depth() == 0 {
                    if let Err(e) = w.verify_invariants() {
                        res = Err(Broke::Oracle(format_in!(a, "inv: {e}").as_str().into()));
                        break;
                    }
                }
            }

            while w.defer_depth() > 0 {
                match w.defer_end() {
                    Ok(()) => {}
                    Err(EcsError::HierarchyCycle { relation, .. }) if relation == w.child_of() => break,
                    Err(e) => {
                        res = Err(Broke::Oracle(format_in!(a, "final defer_end: {e}").as_str().into()));
                        break;
                    }
                }
            }
            if res.is_ok() {
                if let Err(e) = w.verify_invariants() {
                    res = Err(Broke::Oracle(format_in!(a, "final inv: {e}").as_str().into()));
                }
            }
            ents.free();
            w.free();
            res
        }
    });
}
