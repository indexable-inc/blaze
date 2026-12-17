use blaze_ecs::{Event, EventKind, Id, ReflectComponent, ReflectError, World};
use blaze_own::{Alloc, format_in, testing::heap};

fn alloc() -> Alloc<'static> {
    heap().alloc()
}

// -----------------------------------------------------------------------------
// Live `bstd::data` Reflection & Sans-IO Flecs Explorer HTTP/JSON/TAB Tests
// -----------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Debug)]
struct Transform2D {
    x: f32,
    y: f32,
    active: bool,
}

impl ReflectComponent for Transform2D {
    fn reflect_to_value<'a>(&self) -> Result<blaze_data::Value<Alloc<'a>>, ReflectError>
    using alloc: Alloc<'a> {
        let mut m = blaze_data::Map::new_in(alloc);
        let _ = m.insert(blaze_own::String::try_from_str_in("x", alloc)?, self.x.reflect_to_value()?);
        let _ = m.insert(blaze_own::String::try_from_str_in("y", alloc)?, self.y.reflect_to_value()?);
        let _ = m.insert(
            blaze_own::String::try_from_str_in("active", alloc)?,
            self.active.reflect_to_value()?,
        );
        Ok(blaze_data::Value::Map(m))
    }

    fn reflect_from_cursor<'a>(
        c: &blaze_data::Cursor<'_, '_, Alloc<'a>>,
    ) -> Result<Self, blaze_data::ShapeError<Alloc<'a>>> {
        c.fields(|f| {
            Ok(Self {
                x: <f32 as ReflectComponent>::reflect_from_cursor(&f.cursor("x")?)?,
                y: <f32 as ReflectComponent>::reflect_from_cursor(&f.cursor("y")?)?,
                active: <bool as ReflectComponent>::reflect_from_cursor(
                    &f.cursor("active")?,
                )?,
            })
        })
    }

    fn schema<'a>() -> Result<blaze_data::Value<Alloc<'a>>, blaze_own::AllocFailure>
    using alloc: Alloc<'a> {
        blaze_ecs::reflect::struct_schema(
            "Transform2D",
            &[("x", "f32"), ("y", "f32"), ("active", "bool")],
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Velocity2D {
    vx: i32,
    vy: i32,
}

impl ReflectComponent for Velocity2D {
    fn reflect_to_value<'a>(&self) -> Result<blaze_data::Value<Alloc<'a>>, ReflectError>
    using alloc: Alloc<'a> {
        let mut m = blaze_data::Map::new_in(alloc);
        let _ =
            m.insert(blaze_own::String::try_from_str_in("vx", alloc)?, self.vx.reflect_to_value()?);
        let _ =
            m.insert(blaze_own::String::try_from_str_in("vy", alloc)?, self.vy.reflect_to_value()?);
        Ok(blaze_data::Value::Map(m))
    }

    fn reflect_from_cursor<'a>(
        c: &blaze_data::Cursor<'_, '_, Alloc<'a>>,
    ) -> Result<Self, blaze_data::ShapeError<Alloc<'a>>> {
        c.fields(|f| {
            Ok(Self {
                vx: <i32 as ReflectComponent>::reflect_from_cursor(&f.cursor("vx")?)?,
                vy: <i32 as ReflectComponent>::reflect_from_cursor(&f.cursor("vy")?)?,
            })
        })
    }

    fn schema<'a>() -> Result<blaze_data::Value<Alloc<'a>>, blaze_own::AllocFailure>
    using alloc: Alloc<'a> {
        blaze_ecs::reflect::struct_schema("Velocity2D", &[("vx", "i32"), ("vy", "i32")])
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Score(u32);

impl ReflectComponent for Score {
    fn reflect_to_value<'a>(&self) -> Result<blaze_data::Value<Alloc<'a>>, ReflectError>
    using alloc: Alloc<'a> {
        self.0.reflect_to_value()
    }

    fn reflect_from_cursor<'a>(
        c: &blaze_data::Cursor<'_, '_, Alloc<'a>>,
    ) -> Result<Self, blaze_data::ShapeError<Alloc<'a>>> {
        Ok(Self(<u32 as ReflectComponent>::reflect_from_cursor(c)?))
    }

    fn schema<'a>() -> Result<blaze_data::Value<Alloc<'a>>, blaze_own::AllocFailure>
    using alloc: Alloc<'a> {
        blaze_ecs::reflect::newtype_schema("Score", "u32")
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct OpaqueSecret(u64);

fn parse_json_body(body: &[u8]) -> blaze_data::Value<Alloc<'static>> {
    blaze_json::read_in(body, blaze_json::Limits::SHIPPED, alloc()).expect("valid json body")
}

#[test]
fn reflect_struct_to_from_value_schema_and_partial_patch() {
    use blaze_data::Cursor;

    let a = alloc();
    with alloc = a {
        let schema = Transform2D::schema().expect("schema");
        assert_eq!(schema.get("kind").and_then(|v| v.as_str()), Some("struct"));
        assert_eq!(schema.get("name").and_then(|v| v.as_str()), Some("Transform2D"));
        let fields = schema.get("fields").and_then(|v| v.as_list()).expect("fields");
        assert_eq!(fields.len(), 3);
        assert_eq!(fields.get(0).and_then(|f| f.get("name")).and_then(|v| v.as_str()), Some("x"));
        assert_eq!(fields.get(0).and_then(|f| f.get("type")).and_then(|v| v.as_str()), Some("f32"));
        assert_eq!(fields.get(2).and_then(|f| f.get("name")).and_then(|v| v.as_str()), Some("active"));
        assert_eq!(fields.get(2).and_then(|f| f.get("type")).and_then(|v| v.as_str()), Some("bool"));

        let prim_schema = i32::schema().expect("i32 schema");
        assert_eq!(prim_schema.get("kind").and_then(|v| v.as_str()), Some("primitive"));
        assert_eq!(prim_schema.get("type").and_then(|v| v.as_str()), Some("i32"));

        let score_schema = Score::schema().expect("Score schema");
        assert_eq!(score_schema.get("kind").and_then(|v| v.as_str()), Some("newtype"));
        assert_eq!(score_schema.get("type").and_then(|v| v.as_str()), Some("u32"));

        let mut tf = Transform2D { x: 1.5, y: -2.25, active: true };
        let val = tf.reflect_to_value().expect("to value");
        let cursor = Cursor::root(&val, a);
        let decoded = Transform2D::reflect_from_cursor(&cursor).expect("decode");
        assert_eq!(decoded, tf);

        let patch = parse_json_body(br#"{"x": 42}"#);
        tf.patch_value(&patch).expect("partial patch");
        assert_eq!(tf, Transform2D { x: 42.0, y: -2.25, active: true });

        let patch_bool = parse_json_body(br#"{"active": false}"#);
        tf.patch_value(&patch_bool).expect("patch bool");
        assert_eq!(tf, Transform2D { x: 42.0, y: -2.25, active: false });

        let bad_field = parse_json_body(br#"{"nope": 1}"#);
        assert!(matches!(tf.patch_value(&bad_field), Err(ReflectError::Shape(_))));

        let bad_type = parse_json_body(br#"{"x": "not-a-number"}"#);
        assert!(matches!(tf.patch_value(&bad_type), Err(ReflectError::Shape(_))));

        let mut isz: isize = 5;
        let isz_patch = parse_json_body(b"-17");
        isz.patch_value(&isz_patch).expect("patch isize");
        assert_eq!(isz, -17);

        let mut score = Score(10);
        score.patch_value(&parse_json_body(b"99")).expect("patch score");
        assert_eq!(score, Score(99));
    }
}

#[test]
fn world_reflection_patch_fires_on_set_and_snapshots_full_graph() {
    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");

        let tf_id = w.register_reflected_copy::<Transform2D>().expect("reg Transform2D");
        let _vel_id = w.register_reflected_copy::<Velocity2D>().expect("reg Velocity2D");
        let opaque_id = w.register_copy::<OpaqueSecret>().expect("reg OpaqueSecret");

        let obs_set = w.observe(EventKind::OnSet, Id::Component(tf_id)).expect("obs set");
        let obs_add = w.observe(EventKind::OnAdd, Id::Component(tf_id)).expect("obs add");

        let ship_prefab = w.spawn_prefab("ShipPrefab").expect("prefab");
        w.set_reflected_copy(ship_prefab, Transform2D { x: 0.0, y: 0.0, active: true })
            .expect("prefab tf");
        w.set_reflected_copy(ship_prefab, Velocity2D { vx: 5, vy: -3 }).expect("prefab vel");

        let fleet = w.spawn_named("Fleet").expect("fleet");
        let ship = w.instantiate(ship_prefab).expect("instantiate");
        w.set_name(ship, "Enterprise").expect("name ship");
        let child_of = w.child_of();
        w.add_pair(ship, child_of, fleet).expect("child_of fleet");
        let hero_tag = w.spawn_named("Hero").expect("Hero tag");
        w.add_tag(ship, hero_tag).expect("tag Hero");
        w.set_copy(ship, OpaqueSecret(0xDEAD)).expect("opaque");

        assert_eq!(w.observer_events(obs_add).expect("add").len(), 2);
        let sets_before = w.observer_events(obs_set).expect("set").len();

        let patch = parse_json_body(br#"{"x": 12.5}"#);
        w.patch_component_value(ship, tf_id, &patch).expect("patch tf");
        assert_eq!(
            w.get::<Transform2D>(ship).expect("get"),
            Some(&Transform2D { x: 12.5, y: 0.0, active: true })
        );
        assert_eq!(w.observer_events(obs_set).expect("set").len(), sets_before + 1);
        assert_eq!(
            w.observer_events(obs_set).expect("set").last().copied(),
            Some(Event { kind: EventKind::OnSet, entity: ship, id: Id::Component(tf_id) })
        );

        let inspected = w.inspect_component_value(ship, tf_id).expect("inspect").expect("some");
        assert_eq!(inspected.get("x").and_then(|v| v.as_f64()), Some(12.5));
        assert_eq!(
            w.inspect_component_value(ship, opaque_id),
            Err(ReflectError::NotReflected(opaque_id))
        );
        assert_eq!(w.inspect_component_value(fleet, tf_id), Ok(None));

        let ship_val = w.entity_to_value(ship).expect("entity_to_value");
        assert_eq!(ship_val.get("name").and_then(|v| v.as_str()), Some("Enterprise"));
        assert_eq!(ship_val.get("slot").and_then(|v| v.as_u64()), Some(u64::from(ship.slot())));
        assert_eq!(ship_val.get("is_prefab").and_then(|v| v.as_bool()), Some(false));
        let parents = ship_val.get("parents").and_then(|v| v.as_list()).expect("parents");
        assert_eq!(parents.len(), 1);
        assert_eq!(parents.get(0).and_then(|v| v.as_u64()), Some(u64::from(fleet.slot())));
        let prefabs = ship_val.get("prefabs").and_then(|v| v.as_list()).expect("prefabs");
        assert_eq!(prefabs.len(), 1);
        assert_eq!(prefabs.get(0).and_then(|v| v.as_u64()), Some(u64::from(ship_prefab.slot())));
        let tags = ship_val.get("tags").and_then(|v| v.as_list()).expect("tags");
        assert!(tags.iter().any(|t| t.as_str() == Some("Hero")));
        let comps = ship_val.get("components").and_then(|v| v.as_map()).expect("components");
        assert_eq!(
            comps.get("Transform2D").and_then(|c| c.get("x")).and_then(|v| v.as_f64()),
            Some(12.5)
        );
        assert_eq!(
            comps.get("Velocity2D").and_then(|c| c.get("vx")).and_then(|v| v.as_i64()),
            Some(5)
        );
        assert_eq!(comps.get("OpaqueSecret").and_then(|v| v.as_str()), Some("<opaque>"));

        let world_val = w.world_to_value().expect("world_to_value");
        let stats = world_val.get("stats").and_then(|v| v.as_map()).expect("stats");
        assert_eq!(stats.get("prefabs").and_then(|v| v.as_u64()), Some(1));
        assert_eq!(stats.get("components").and_then(|v| v.as_u64()), Some(3));
        let w_comps = world_val.get("components").and_then(|v| v.as_list()).expect("comps");
        assert_eq!(w_comps.len(), 3);
        assert_eq!(
            w_comps.get(0).and_then(|c| c.get("reflected")).and_then(|v| v.as_bool()),
            Some(true)
        );
        assert_eq!(
            w_comps.get(2).and_then(|c| c.get("reflected")).and_then(|v| v.as_bool()),
            Some(false)
        );
        let w_prefabs = world_val.get("prefabs").and_then(|v| v.as_list()).expect("prefabs");
        assert_eq!(w_prefabs.len(), 1);
        w.verify_invariants().expect("invariants");
        w.free();
    }
}

#[test]
fn explorer_api_all_endpoints_and_error_cases() {
    use super::{EXPLORER_HTML, handle_request};

    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");
        let tf_id = w.register_reflected_copy::<Transform2D>().expect("reg tf");
        let _vel_id = w.register_reflected_copy::<Velocity2D>().expect("reg vel");
        let _score_id = w.register_reflected_copy::<Score>().expect("reg score");
        let obs_set = w.observe(EventKind::OnSet, Id::Component(tf_id)).expect("obs set");

        let res_ui = handle_request(&mut w, "GET", "/", b"").expect("GET /");
        assert_eq!(res_ui.status, 200);
        assert_eq!(res_ui.content_type, "text/html; charset=utf-8");
        assert_eq!(res_ui.body.as_slice(), EXPLORER_HTML.as_bytes());
        res_ui.free();

        let res_opt = handle_request(&mut w, "OPTIONS", "/api/world", b"").expect("OPTIONS");
        assert_eq!(res_opt.status, 204);
        assert!(res_opt.body.is_empty());
        res_opt.free();

        let res_404 = handle_request(&mut w, "GET", "/api/does-not-exist", b"").expect("404");
        assert_eq!(res_404.status, 404);
        res_404.free();

        let root = w.spawn_named("SceneRoot").expect("root");
        let unit_prefab = w.spawn_prefab("UnitPrefab").expect("prefab");
        w.set_reflected_copy(unit_prefab, Velocity2D { vx: 2, vy: 3 }).expect("prefab vel");

        let post_body = format_in!(
            a,
            r#"{{"name":"Drone1","parent":{},"prefab":{},"tags":["Active","Scout"],"components":{{"Transform2D":{{"x":10.0,"y":20.0,"active":true}},"Score":50}}}}"#,
            root.slot(),
            unit_prefab.slot(),
        );
        let res_post = handle_request(&mut w, "POST", "/api/entity", post_body.as_str().as_bytes())
            .expect("POST /api/entity");
        assert_eq!(res_post.status, 201);
        let created = parse_json_body(res_post.body.as_slice());
        res_post.free();
        let drone_slot = u32::try_from(created.get("slot").and_then(|v| v.as_u64()).expect("slot"))
            .expect("u32");
        assert_eq!(created.get("name").and_then(|v| v.as_str()), Some("Drone1"));
        assert_eq!(
            created
                .get("components")
                .and_then(|c| c.get("Velocity2D"))
                .and_then(|v| v.get("vx"))
                .and_then(|v| v.as_i64()),
            Some(2)
        );
        assert_eq!(
            created.get("components").and_then(|c| c.get("Score")).and_then(|v| v.as_u64()),
            Some(50)
        );

        let live_before_bad_post = w.live_count();
        let res_bad_post = handle_request(
            &mut w,
            "POST",
            "/api/entity",
            br#"{"name":"Broken","components":{"Transform2D":{"x":"bad"}}}"#,
        )
        .expect("bad POST");
        assert_eq!(res_bad_post.status, 400);
        res_bad_post.free();
        assert_eq!(w.live_count(), live_before_bad_post);

        let ent_path = format_in!(a, "/api/entity/{drone_slot}");
        let res_get = handle_request(&mut w, "GET", ent_path.as_str(), b"").expect("GET entity");
        assert_eq!(res_get.status, 200);
        assert_eq!(
            parse_json_body(res_get.body.as_slice()).get("name").and_then(|v| v.as_str()),
            Some("Drone1")
        );
        res_get.free();
        let r404 = handle_request(&mut w, "GET", "/api/entity/99999", b"").expect("404");
        assert_eq!(r404.status, 404);
        r404.free();

        let sets_before = w.observer_events(obs_set).expect("obs").len();
        let patch_path = format_in!(a, "/api/entity/{drone_slot}/component/Transform2D");
        let res_patch =
            handle_request(&mut w, "PATCH", patch_path.as_str(), br#"{"y": 99.5}"#).expect("PATCH");
        assert_eq!(res_patch.status, 200);
        let patched = parse_json_body(res_patch.body.as_slice());
        res_patch.free();
        assert_eq!(
            patched
                .get("components")
                .and_then(|c| c.get("Transform2D"))
                .and_then(|v| v.get("x"))
                .and_then(|v| v.as_f64()),
            Some(10.0)
        );
        assert_eq!(
            patched
                .get("components")
                .and_then(|c| c.get("Transform2D"))
                .and_then(|v| v.get("y"))
                .and_then(|v| v.as_f64()),
            Some(99.5)
        );
        assert_eq!(w.observer_events(obs_set).expect("obs").len(), sets_before + 1);

        let rp1 =
            handle_request(&mut w, "PATCH", patch_path.as_str(), br#"{"x": "oops"}"#).expect("400");
        assert_eq!(rp1.status, 400);
        rp1.free();
        let rp2 = handle_request(&mut w, "PATCH", patch_path.as_str(), b"{broken").expect("400");
        assert_eq!(rp2.status, 400);
        rp2.free();

        let missing_comp = format_in!(a, "/api/entity/{drone_slot}/component/NoSuchComp");
        let rp3 = handle_request(&mut w, "PATCH", missing_comp.as_str(), b"{}").expect("404");
        assert_eq!(rp3.status, 404);
        rp3.free();
        let rp4 =
            handle_request(&mut w, "PATCH", "/api/entity/99999/component/Transform2D", b"{}")
                .expect("404");
        assert_eq!(rp4.status, 404);
        rp4.free();

        let tag_path = format_in!(a, "/api/entity/{drone_slot}/tag/Selected");
        let res_tag = handle_request(&mut w, "POST", tag_path.as_str(), b"").expect("POST tag");
        assert_eq!(res_tag.status, 200);
        assert!(
            parse_json_body(res_tag.body.as_slice())
                .get("tags")
                .and_then(|v| v.as_list())
                .expect("tags")
                .iter()
                .any(|t| t.as_str() == Some("Selected"))
        );
        res_tag.free();
        let res_untag =
            handle_request(&mut w, "DELETE", tag_path.as_str(), b"").expect("DELETE tag");
        assert_eq!(res_untag.status, 200);
        assert!(
            !parse_json_body(res_untag.body.as_slice())
                .get("tags")
                .and_then(|v| v.as_list())
                .expect("tags")
                .iter()
                .any(|t| t.as_str() == Some("Selected"))
        );
        res_untag.free();

        let child_post = format_in!(a, r#"{{"name":"SubDrone","parent":{drone_slot}}}"#);
        let res_child =
            handle_request(&mut w, "POST", "/api/entity", child_post.as_str().as_bytes())
                .expect("spawn child");
        assert_eq!(res_child.status, 201);
        let child_slot = u32::try_from(
            parse_json_body(res_child.body.as_slice())
                .get("slot")
                .and_then(|v| v.as_u64())
                .expect("slot"),
        )
        .expect("u32");
        res_child.free();

        let cycle_path = format_in!(a, "/api/entity/{}/parent/{child_slot}", root.slot());
        let res_cycle = handle_request(&mut w, "POST", cycle_path.as_str(), b"").expect("cycle");
        assert_eq!(res_cycle.status, 400);
        res_cycle.free();

        let clear_parent = format_in!(a, "/api/entity/{drone_slot}/parent");
        let res_clear =
            handle_request(&mut w, "DELETE", clear_parent.as_str(), b"").expect("clear");
        assert_eq!(res_clear.status, 200);
        assert_eq!(
            parse_json_body(res_clear.body.as_slice())
                .get("parents")
                .and_then(|v| v.as_list())
                .expect("parents")
                .len(),
            0
        );
        res_clear.free();

        let reparent = format_in!(a, "/api/entity/{drone_slot}/parent/{}", root.slot());
        let rrep = handle_request(&mut w, "POST", reparent.as_str(), b"").expect("reparent");
        assert_eq!(rrep.status, 200);
        rrep.free();

        let res_q1 = handle_request(
            &mut w,
            "GET",
            "/api/query?with=Transform2D,Velocity2D&without=Dead",
            b"",
        )
        .expect("query 1");
        assert_eq!(res_q1.status, 200);
        let q1 = parse_json_body(res_q1.body.as_slice());
        res_q1.free();
        assert_eq!(q1.get("count").and_then(|v| v.as_u64()), Some(1));

        let res_q2 =
            handle_request(&mut w, "GET", "/api/query?with=Transform2D&without=Scout", b"")
                .expect("query 2");
        assert_eq!(res_q2.status, 200);
        assert_eq!(
            parse_json_body(res_q2.body.as_slice()).get("count").and_then(|v| v.as_u64()),
            Some(0)
        );
        res_q2.free();

        let res_world = handle_request(&mut w, "GET", "/api/world", b"").expect("GET world");
        assert_eq!(res_world.status, 200);
        let world_json = parse_json_body(res_world.body.as_slice());
        res_world.free();

        let res_tab = handle_request(&mut w, "GET", "/api/world.tab", b"").expect("GET world.tab");
        assert_eq!(res_tab.status, 200);
        assert_eq!(res_tab.content_type, "text/plain; charset=utf-8");
        let tab_parsed = blaze_tab::read(res_tab.body.as_slice(), blaze_tab::Limits::SHIPPED, a)
            .expect("parse tab");
        res_tab.free();
        assert_eq!(tab_parsed, world_json);

        let del_root = format_in!(a, "/api/entity/{}", root.slot());
        let res_del = handle_request(&mut w, "DELETE", del_root.as_str(), b"").expect("DELETE");
        assert_eq!(res_del.status, 200);
        assert_eq!(
            parse_json_body(res_del.body.as_slice()).get("deleted").and_then(|v| v.as_u64()),
            Some(u64::from(root.slot()))
        );
        res_del.free();
        let rg1 = handle_request(&mut w, "GET", ent_path.as_str(), b"").expect("dead");
        assert_eq!(rg1.status, 404);
        rg1.free();
        let child_path = format_in!(a, "/api/entity/{child_slot}");
        let rg2 = handle_request(&mut w, "GET", child_path.as_str(), b"").expect("dead child");
        assert_eq!(rg2.status, 404);
        rg2.free();
        let rg3 = handle_request(&mut w, "DELETE", del_root.as_str(), b"").expect("404 del");
        assert_eq!(rg3.status, 404);
        rg3.free();

        w.verify_invariants().expect("invariants");
        w.free();
    }
}

#[test]
fn explorer_http_1_1_wire_framing_round_trip() {
    use super::handle_http_request;

    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");
        let _ = w.register_reflected_copy::<Transform2D>().expect("reg");
        let e = w.spawn_named("Beacon").expect("beacon");
        w.set_reflected_copy(e, Transform2D { x: 1.0, y: 2.0, active: true }).expect("set tf");

        let patch_body = br#"{"x":7.5,"active":false}"#;
        let raw_patch = format_in!(
            a,
            "PATCH /api/entity/{}/component/Transform2D HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{}",
            e.slot(),
            patch_body.len(),
            core::str::from_utf8(patch_body).expect("utf8"),
        );
        let raw_resp = handle_http_request(&mut w, raw_patch.as_str().as_bytes()).expect("http patch");
        let resp_str = core::str::from_utf8(raw_resp.as_slice()).expect("utf8 resp");
        assert!(resp_str.starts_with("HTTP/1.1 200 OK\r\n"));
        assert!(resp_str.contains("Content-Type: application/json\r\n"));
        assert!(resp_str.contains("Access-Control-Allow-Origin: *\r\n"));
        let (_, resp_body) = resp_str.split_once("\r\n\r\n").expect("header/body split");
        let parsed = parse_json_body(resp_body.as_bytes());
        assert_eq!(
            parsed
                .get("components")
                .and_then(|c| c.get("Transform2D"))
                .and_then(|t| t.get("x"))
                .and_then(|v| v.as_f64()),
            Some(7.5)
        );
        raw_resp.free();
        assert_eq!(
            w.get::<Transform2D>(e).expect("get"),
            Some(&Transform2D { x: 7.5, y: 2.0, active: false })
        );

        let raw_get = b"GET / HTTP/1.1\r\nHost: localhost\r\n\r\n";
        let html_resp = handle_http_request(&mut w, raw_get).expect("http get /");
        let html_str = core::str::from_utf8(html_resp.as_slice()).expect("utf8 html");
        assert!(html_str.starts_with("HTTP/1.1 200 OK\r\n"));
        assert!(html_str.contains("Content-Type: text/html; charset=utf-8\r\n"));
        assert!(html_str.contains("Blaze ECS Explorer"));
        html_resp.free();

        let bad_resp = handle_http_request(&mut w, b"NOT_HTTP").expect("bad http");
        let bad_str = core::str::from_utf8(bad_resp.as_slice()).expect("utf8 bad");
        assert!(bad_str.starts_with("HTTP/1.1 400 Bad Request\r\n"));
        bad_resp.free();
        w.free();
    }
}

#[test]
fn explorer_preserves_generation_and_full_width_slots_across_refresh() {
    let a = alloc();
    with alloc = a {
        let mut app = super::ui::ExplorerApp::new().expect("app");
        assert!(app.load_world_json(br#"{"entities":[{"slot":4294967295,"gen":1,"id":8589934591,"components":{}}]}"#));
        app.drag_graph(u32::MAX, 15.0, 20.0, true);
        assert_eq!(app.pick_graph_slot(15.0, 20.0, 0.0), Some(u32::MAX));
        assert_eq!(app.pick_graph(15.0, 20.0, 0.0), -1);
        for bad in [
            r#"{"entities":[{"slot":3,"gen":0}]}"#,
            r#"{"entities":[{"slot":3,"gen":4294967296}]}"#,
            r#"{"entities":[{"slot":3,"gen":2,"id":4294967299}]}"#,
            r#"{"entities":[{"slot":3,"gen":2},{"slot":3,"gen":3}]}"#,
            r#"{"entities":[{"slot":3,"gen":2,"parents":[4]}]}"#,
        ] {
            assert!(!app.load_world_json(bad.as_bytes()));
            assert_eq!(app.selected_slot(), Some(u32::MAX));
        }
        assert!(app.load_world_json(br#"{"entities":[{"slot":4294967295,"gen":4294967295,"id":18446744073709551615,"components":{}}]}"#));
        assert_eq!(app.selected_slot(), None);
        assert!(!app.apply_action_json(br#"{"op":"select","slot":4294967295,"gen":1}"#));
        assert!(app.apply_action_json(br#"{"op":"select","slot":4294967295,"gen":4294967295}"#));
        app.free();
    }
}

#[test]
fn explorer_mirrors_all_bases_and_only_acknowledged_component_versions() {
    let a = alloc();
    with alloc = a {
        let mut app = super::ui::ExplorerApp::new().expect("app");
        assert!(app.load_world_json(br#"{"entities":[
            {"slot":40,"gen":2,"prefabs":[41,42],"components":{"Transform":{"x":1}}},
            {"slot":41,"gen":1},{"slot":42,"gen":1}
        ]}"#));
        app.step_graph(0.016);
        assert_eq!(app.gpu.edges.len(), 16);
        assert!(!app.apply_action_json(br#"{"op":"patch_result","raw":"{\"slot\":40,\"gen\":1,\"components\":{}}"}"#));
        assert!(app.apply_action_json(br#"{"op":"patch_result","raw":"{\"slot\":40,\"gen\":2,\"components\":{\"Transform\":{\"x\":10}}}"}"#));
        assert!(app.apply_action_json(br#"{"op":"graph_mode","mode":"spatial"}"#));
        app.step_graph(0.016);
        assert_eq!(app.gpu.nodes.len(), 8);
        assert_eq!(app.pick_graph_slot(24.0, 0.0, 0.0), Some(40));
        assert!(!app.apply_action_json(br#"{"op":"patch_local","slot":40,"gen":1,"comp":"Transform","field":"x","num":30}"#));
        assert!(!app.apply_action_json(br#"{"op":"patch_local","slot":40,"gen":2,"comp":"Transform","field":"x","num":1e100}"#));
        assert_eq!(app.pick_graph_slot(24.0, 0.0, 0.0), Some(40));
        assert!(!app.apply_action_json(br#"{"op":"query_result","raw":"{\"count\":1,\"entities\":[]}"}"#));
        app.free();
    }
}

#[test]
fn explorer_inspects_sparse_query_rows_and_preserves_parent_storage() {
    use super::handle_request;
    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");
        let cid = w.register_sparse::<Score>().expect("register");
        let child = w.spawn_named("child").expect("child");
        let parent = w.spawn_named("parent").expect("parent");
        let next = w.spawn_named("next").expect("next");
        w.set_parent(child, parent).expect("set parent");
        w.set_reflected_copy(child, Score(17)).expect("score");
        let tag = w.spawn_named("Tracked").expect("tag");
        w.add_tag(tag, w.dont_fragment()).expect("sparse");
        w.add_tag(child, tag).expect("tag");
        w.add_pair(child, tag, next).expect("pair");
        let score = w.inspect_component_value(child, cid).expect("inspect").expect("value");
        assert_eq!(score.as_u64(), Some(17));
        let mut batch = blaze_ecs::guarded::guard(blaze_own::cap::Vec::new(), a);
        w.for_each_entity_value(&[parent, child, next], |row| {
            batch.0.try_push(row).map_err(|r| ReflectError::Alloc(r.why))
        }).expect("batch");
        assert_eq!(batch.0.as_slice().get(1), Some(&w.entity_to_value(child).expect("single")));
        let stopped = w.for_each_entity_value(&[parent, child], |_| Err(ReflectError::NotFinite));
        assert_eq!(stopped, Err(ReflectError::NotFinite));
        assert!(w.is_reserved(w.child_of()));
        assert!(!w.is_reserved(child));
        let query = handle_request(&mut w, "GET", "/api/query?with=Score,Tracked", b"").expect("query");
        let result = parse_json_body(query.body.as_slice());
        let row = result.get("entities").and_then(|v| v.at(0)).expect("query row");
        assert_eq!(row.get("components").and_then(|v| v.get("Score")).and_then(|v| v.as_u64()), Some(17));
        assert_eq!(row.get("tags").and_then(|v| v.at(0)).and_then(|v| v.as_str()), Some("Tracked"));
        assert_eq!(row.get("relations").and_then(|v| v.at(0)).and_then(|v| v.get("target_slot"))
            .and_then(|v| v.as_u64()), Some(u64::from(next.slot())));
        query.free();
        let stale = format_in!(a, "/api/entity/{}:{}/parent/{}:{}",
            child.slot(), child.generation(), next.slot(), next.generation().wrapping_add(1));
        let rejected = handle_request(&mut w, "POST", stale.as_str(), b"").expect("stale parent");
        assert_eq!(rejected.status, 404);
        rejected.free();
        assert_eq!(w.parent_component_of(child).expect("unchanged"), Some(parent));
        let path = format_in!(a, "/api/entity/{}:{}/parent/{}:{}",
            child.slot(), child.generation(), next.slot(), next.generation());
        let response = handle_request(&mut w, "POST", path.as_str(), b"").expect("reparent");
        assert_eq!(response.status, 200);
        response.free();
        assert_eq!(w.parent_component_of(child).expect("parent"), Some(next));
        assert!(!w.has_pair(child, w.child_of(), next).expect("pair"));
        let path = format_in!(a, "/api/entity/{}/parent", child.slot());
        let response = handle_request(&mut w, "DELETE", path.as_str(), b"").expect("detach");
        assert_eq!(response.status, 200);
        response.free();
        assert_eq!(w.parent_of(child).expect("parent"), None);
        w.free();
    }
}

#[test]
fn explorer_rejects_ambiguous_component_writes_and_escapes_schema_types() {
    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");
        let first = w.register_reflected_named::<Score>("Score").expect("register");
        let second = w.register_reflected_named::<u32>("Score").expect("alias");
        assert_eq!(w.component_ids_by_name("Score"), &[first, second]);
        let e = w.spawn().expect("entity");
        w.set_reflected(e, Score(9)).expect("score");
        w.set_reflected(e, 11u32).expect("other score");
        let row = w.entity_to_value(e).expect("inspect");
        let scores = row.get("components").and_then(|v| v.get("Score"))
            .and_then(|v| v.as_list()).expect("both registrations");
        assert_eq!(scores.len(), 2);
        assert_eq!(scores[0].get("value").and_then(|v| v.as_u64()), Some(9));
        assert_eq!(scores[1].get("value").and_then(|v| v.as_u64()), Some(11));
        let path = format_in!(a, "/api/entity/{}/component/Score", e.slot());
        let response = super::handle_request(&mut w, "PATCH", path.as_str(), b"12").expect("patch");
        assert_eq!(response.status, 400);
        response.free();
        assert_eq!(w.get::<Score>(e).expect("score"), Some(&Score(9)));
        for path in [
            "/api/query?with=Missing,Score",
            "/api/query?with=Score,Missing",
            "/api/query?with=Missing&without=%zz",
        ] {
            let response = super::handle_request(&mut w, "GET", path, b"").expect("query");
            assert_eq!(response.status, 400);
            response.free();
        }
        w.free();

        let mut app = super::ui::ExplorerApp::new().expect("app");
        assert!(app.load_world_json(br#"{"entities":[{"slot":9,"gen":1,"components":{"Flag":true,"Score":1}}],
            "components":[{"name":"Score","schema":{"type":"a\" b=\"c"}}]}"#));
        let html = app.render_main();
        assert!(html.contains(r#"title="a&quot; b=&quot;c""#));
        assert!(html.contains(r#"data-type="a&quot; b=&quot;c""#));
        assert!(!html.contains(r#"a" b="c"#));
        assert!(html.contains(r#"data-direct="1" data-type="bool" checked"#));
        app.free();
    }
}

#[test]
fn ui_relational_ecs_app_renders_compact_icons_and_packs_webgpu_buffers() {
    use super::explorer::{handle_request, handle_request_with_wasm};
    use super::ui::ExplorerApp;

    let a = alloc();
    with alloc = a {
        let mut srv = World::new().expect("world");
        let prefab = srv.spawn_named("Spaceship").expect("prefab");
        srv.add_tag(prefab, srv.builtins().prefab).expect("tag prefab");
        srv.set_reflected_copy(prefab, Transform2D { x: 10.0, y: 20.0, active: true }).expect("t");

        let parent = srv.spawn_named("FleetAlpha").expect("parent");
        let ship = srv.spawn_named("Flagship_Apollo").expect("ship");
        srv.add_pair(ship, srv.builtins().child_of, parent).expect("child_of");
        srv.add_pair(ship, srv.builtins().is_a, prefab).expect("is_a");
        let friendly = srv.spawn_named("Friendly").expect("tag");
        srv.add_tag(ship, friendly).expect("add tag");
        srv.set_reflected_copy(ship, Transform2D { x: 42.5, y: 18.0, active: true }).expect("t");

        let wasm_res =
            handle_request_with_wasm(&mut srv, "GET", "/explorer.wasm", b"", Some(b"\0asm"))
                .expect("wasm");
        assert_eq!(wasm_res.status, 200);
        assert_eq!(wasm_res.content_type, "application/wasm");
        assert_eq!(wasm_res.body.as_slice(), b"\0asm");
        wasm_res.free();

        let world_res = handle_request(&mut srv, "GET", "/api/world", b"").expect("world json");
        assert_eq!(world_res.status, 200);

        let mut app = ExplorerApp::new().expect("app");
        assert!(app.load_world_json(world_res.body.as_slice()));
        world_res.free();
        assert!(app.mirrored_entity_count() >= 3);

        let side = app.render_sidebar();
        assert!(side.contains("blaze"));
        assert!(side.contains("Flagship_Apollo"));
        assert!(side.contains("viewBox=\"0 0 24 24\""));

        let main_html = app.render_main();
        assert!(main_html.contains("Transform2D"));
        assert!(!main_html.contains("#Friendly"), "tags must not render ugly # hashtags");

        app.step_graph(0.016);
        assert_eq!(app.gpu.nodes.len() % 8, 0);
        assert!(app.gpu.nodes.len() >= 24);
        assert_eq!(app.gpu.edges.len() % 8, 0);
        assert!(app.gpu.edges.len() >= 16, "expected ChildOf and IsA edges packed for WebGPU");
        assert!(app.gpu.labels.as_str().contains("Flagship_Apollo"));

        app.free();
        srv.free();
    }
}

#[test]
fn reflect_attr_type_reflect_and_soa_columns_in_ecs_world() {
    use blaze_ecs::reflect::{FieldDesc, ReflectType, TypeReflect, TypeTag};

    #[blaze::reflect]
    #[repr(C)]
    #[derive(Clone, Copy, PartialEq, Debug)]
    struct AutoParticle {
        pub x: f32,
        pub y: f32,
        pub active: bool,
        pub id: u64,
    }

    impl ReflectType for AutoParticle {
        const TYPE_REFLECT: TypeReflect = TypeReflect::of::<Self>(
            "AutoParticle",
            0x2026_1203,
            &[
                FieldDesc::of::<f32>("x", 0, core::mem::offset_of!(Self, x), "f32", TypeTag::F32),
                FieldDesc::of::<f32>("y", 1, core::mem::offset_of!(Self, y), "f32", TypeTag::F32),
                FieldDesc::of::<bool>(
                    "active",
                    2,
                    core::mem::offset_of!(Self, active),
                    "bool",
                    TypeTag::Bool,
                ),
                FieldDesc::of::<u64>(
                    "id",
                    3,
                    core::mem::offset_of!(Self, id),
                    "u64",
                    TypeTag::U64,
                ),
            ],
        );
    }

    impl ReflectComponent for AutoParticle {
        fn reflect_to_value<'a>(&self) -> Result<blaze_data::Value<Alloc<'a>>, ReflectError>
        using alloc: Alloc<'a> {
            let mut m = blaze_data::Map::new_in(alloc);
            let _ =
                m.insert(blaze_own::String::try_from_str_in("x", alloc)?, self.x.reflect_to_value()?);
            let _ =
                m.insert(blaze_own::String::try_from_str_in("y", alloc)?, self.y.reflect_to_value()?);
            let _ = m.insert(
                blaze_own::String::try_from_str_in("active", alloc)?,
                self.active.reflect_to_value()?,
            );
            let _ = m.insert(
                blaze_own::String::try_from_str_in("id", alloc)?,
                self.id.reflect_to_value()?,
            );
            Ok(blaze_data::Value::Map(m))
        }

        fn reflect_from_cursor<'a>(
            c: &blaze_data::Cursor<'_, '_, Alloc<'a>>,
        ) -> Result<Self, blaze_data::ShapeError<Alloc<'a>>> {
            c.fields(|f| {
                Ok(Self {
                    x: <f32 as ReflectComponent>::reflect_from_cursor(&f.cursor("x")?)?,
                    y: <f32 as ReflectComponent>::reflect_from_cursor(&f.cursor("y")?)?,
                    active: <bool as ReflectComponent>::reflect_from_cursor(&f.cursor("active")?)?,
                    id: <u64 as ReflectComponent>::reflect_from_cursor(&f.cursor("id")?)?,
                })
            })
        }

        fn schema<'a>() -> Result<blaze_data::Value<Alloc<'a>>, blaze_own::AllocFailure>
        using alloc: Alloc<'a> {
            blaze_ecs::reflect::struct_schema_from_reflect(&Self::TYPE_REFLECT)
        }

        fn type_reflect() -> Option<&'static TypeReflect> {
            Some(&Self::TYPE_REFLECT)
        }
    }

    let a = alloc();
    with alloc = a {
        let mut w = World::new().expect("world");
        let cid = w.register_reflected_copy::<AutoParticle>().expect("register AutoParticle");

        let tr = w.component_type_reflect_of::<AutoParticle>().expect("type_reflect");
        assert!(w.component_type_reflect(cid) == Some(tr));
        assert_eq!(tr.name, "AutoParticle");
        assert_eq!(tr.size, core::mem::size_of::<AutoParticle>());
        assert_eq!(tr.align, core::mem::align_of::<AutoParticle>());
        assert_eq!(tr.field_count(), 4);
        assert_eq!(tr.field_by_name("x").expect("x").offset, core::mem::offset_of!(AutoParticle, x));
        assert_eq!(tr.field_by_name("y").expect("y").offset, core::mem::offset_of!(AutoParticle, y));
        assert_eq!(
            tr.field_by_name("active").expect("active").offset,
            core::mem::offset_of!(AutoParticle, active)
        );
        assert_eq!(tr.field_by_name("id").expect("id").offset, core::mem::offset_of!(AutoParticle, id));

        let e1 = w.spawn_named("p1").expect("p1");
        let e2 = w.spawn_named("p2").expect("p2");
        w.set_reflected_copy(e1, AutoParticle { x: 1.0, y: 2.0, active: true, id: 10 })
            .expect("set e1");
        w.set_reflected_copy(e2, AutoParticle { x: 3.0, y: 4.0, active: false, id: 20 })
            .expect("set e2");

        let val1 = w.inspect_component_value(e1, cid).expect("inspect").expect("present");
        assert_eq!(val1.get("id").and_then(|v| v.as_int()).and_then(|n| n.as_u64()), Some(10));
        assert_eq!(val1.get("active").and_then(|v| v.as_bool()), Some(true));

        let resp = super::handle_request(&mut w, "GET", "/api/world", &[]).expect("explorer");
        assert_eq!(resp.status, 200);
        let body_val = parse_json_body(resp.body.as_slice());
        resp.free();
        let comps = body_val.get("components").and_then(|v| v.as_list()).expect("components list");
        let found = comps
            .iter()
            .find(|c| c.get("name").and_then(|v| v.as_str()) == Some("AutoParticle"))
            .expect("AutoParticle listed in Explorer");
        let schema_fields = found
            .get("schema")
            .and_then(|s| s.get("fields"))
            .and_then(|f| f.as_list())
            .expect("schema fields");
        assert_eq!(schema_fields.len(), 4);
        assert_eq!(
            schema_fields
                .get(3)
                .and_then(|f| f.get("offset"))
                .and_then(|v| v.as_int())
                .and_then(|n| n.as_u64()),
            Some(u64::try_from(core::mem::offset_of!(AutoParticle, id)).expect("u64")),
        );

        w.for_each_column_mut::<AutoParticle, _>(|col| {
            for item in col.iter_mut() {
                item.x += 10.0;
            }
        })
        .expect("for_each_column_mut");

        let mut x_sum = 0.0f32;
        let mut id_sum = 0u64;
        w.for_each_column::<AutoParticle, _>(|col| {
            for item in col {
                x_sum += item.x;
                id_sum += item.id;
            }
        })
        .expect("for_each_column");
        assert_eq!(x_sum, 24.0);
        assert_eq!(id_sum, 30);
        w.free();
    }
}
