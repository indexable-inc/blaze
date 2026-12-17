//! Pure `#![no_std]` end-to-end tests for `blaze-site`:
//! - Iterative JSON `PageModel` parsing & relational ECS mounting (`DontFragment` hover tags = 0 moves!)
//! - `selshape` liquid selection row merging, concave inner-corner fillets, and 300ms copy pulse
//! - Responsive column layout, `find_matches`, and copy-text reconstruction
//! - Cursor-anchored trackpad pinch-to-zoom mathematical invariance (`0.25x..=16.0x`)
//! - `BlazeSite` single-pass `den` Slug + SDF instance emission & native WebGPU Cmd+F Find Bar

use blaze_ecs::guarded::guard_in;
use blaze_own::cap::Vec;
use blaze_own::String as OwnString;
use blaze_own::testing::heap;
use blaze_ui::slug_shader::site_kind;

use crate::layout::{Viewport, copy_text, find_matches, layout_page, word_range};
use crate::model::{PageModel, SiteHovered};
use crate::palette::ImageName;
use crate::selshape::{Row, join_rows, outline_rows, pulse_scale, shape_of};
use crate::site::{BlazeSite, key};

fn alloc() -> blaze_own::Alloc<'static> {
    heap().alloc()
}

const SAMPLE_PAGE_JSON: &[u8] = br#"{
  "version": 1,
  "table": "/fonts/text.bin",
  "blocks": [
    {
      "kind": "bar",
      "name": [{ "text": "Blaze", "role": "wordmark", "glyphs": [0, 1, 2, 3, 4], "xs": [0.0, 0.6, 0.9, 1.4, 1.9], "adv": 2.4, "space": 0.0 }],
      "backed": [{ "text": "YC", "role": "backed", "glyphs": [0, 1], "xs": [0.0, 0.6], "adv": 1.2, "space": 0.0 }],
      "links": [{ "text": "GitHub", "role": "bar", "glyphs": [0, 1, 2, 3, 4, 5], "xs": [0.0, 0.5, 0.8, 1.1, 1.6, 2.1], "adv": 2.7, "space": 0.0, "link": 0 }]
    },
    {
      "kind": "title",
      "words": [
        { "text": "Blaze", "role": "title", "glyphs": [0, 1, 2, 3, 4], "xs": [0.0, 0.6, 0.9, 1.4, 1.9], "adv": 2.4, "space": 0.3 },
        { "text": "Rust", "role": "title", "glyphs": [0, 1, 2, 3], "xs": [0.0, 0.6, 1.1, 1.5], "adv": 2.0, "space": 0.0 }
      ]
    },
    {
      "kind": "command",
      "words": [
        { "text": "curl", "role": "cmd", "glyphs": [0, 1, 2, 3], "xs": [0.0, 0.6, 1.2, 1.8], "adv": 2.4, "space": 0.6, "part": 0 },
        { "text": "-fsSL", "role": "cmdDim", "glyphs": [0, 1, 2, 3, 4], "xs": [0.0, 0.6, 1.2, 1.8, 2.4], "adv": 3.0, "space": 0.0, "part": 1 }
      ],
      "parts": ["part:curl", "part:flags"],
      "copy": "curl -fsSL https://blazelang.dev/install.sh | sh",
      "button": [{ "text": "Copy", "role": "button", "glyphs": [0, 1, 2, 3], "xs": [0.0, 0.5, 1.0, 1.5], "adv": 2.0, "space": 0.0 }],
      "copied": [{ "text": "Copied", "role": "button", "glyphs": [0, 1, 2, 3, 4, 5], "xs": [0.0, 0.5, 1.0, 1.5, 2.0, 2.5], "adv": 3.0, "space": 0.0 }]
    },
    {
      "kind": "list",
      "items": [
        {
          "words": [
            { "text": "Deterministic", "role": "item", "glyphs": [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], "xs": [0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 5.5, 6.0], "adv": 6.5, "space": 0.3 },
            { "text": "Rust", "role": "item", "glyphs": [0, 1, 2, 3], "xs": [0.0, 0.5, 1.0, 1.5], "adv": 2.0, "space": 0.0 }
          ],
          "children": [
            {
              "words": [{ "text": "ReadOnly", "role": "rsTy", "glyphs": [0, 1, 2, 3, 4, 5, 6, 7], "xs": [0.0, 0.6, 1.2, 1.8, 2.4, 3.0, 3.6, 4.2], "adv": 4.8, "space": 0.0, "chip": 1, "link": 1 }]
            }
          ]
        }
      ]
    }
  ],
  "links": [
    { "href": "https://github.com/indexable-inc/blaze" },
    { "href": "", "tip": "ref:ReadOnly" }
  ],
  "tips": {
    "part:flags": {
      "rows": [
        {
          "says": [{ "text": "-f", "role": "tipCode", "glyphs": [0, 1], "xs": [0.0, 0.6], "adv": 1.2, "space": 0.0 }],
          "does": [{ "text": "fail loudly", "role": "tip", "glyphs": [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], "xs": [0.0, 0.4, 0.8, 1.1, 1.4, 1.7, 2.0, 2.4, 2.9, 3.4, 3.8], "adv": 4.3, "space": 0.0 }]
        }
      ]
    },
    "ref:ReadOnly": {
      "title": [{ "text": "ReadOnly", "role": "tipTitle", "glyphs": [0, 1, 2, 3, 4, 5, 6, 7], "xs": [0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5], "adv": 4.0, "space": 0.0 }],
      "body": [{ "text": "Read-only directory capability.", "role": "tip", "glyphs": [0, 1], "xs": [0.0, 0.5], "adv": 8.0, "space": 0.0 }]
    }
  },
  "scramble": { "note": [0, 1], "tip": [0, 1] }
}"#;

#[test]
fn parses_page_model_and_mounts_ecs_with_dont_fragment_tags() {
    let a = alloc();
    with alloc = a {
        let model = PageModel::parse_json(SAMPLE_PAGE_JSON, a).expect("parse sample json");
        assert_eq!(model.blocks.len(), 4);
        assert_eq!(model.links.len(), 2);
        assert_eq!(model.items_arena.len(), 2);
        assert!(model.find_tip("part:flags").is_some());
        assert!(model.find_tip("ref:ReadOnly").is_some());

        let mut owner = guard_in(BlazeSite::new_in(a).expect("new site"), a);
        let site = &mut owner.0;
        site.load_page_json(SAMPLE_PAGE_JSON).expect("load json");
        let handles = site.handles.as_ref().expect("ecs handles");
        assert_eq!(handles.link_entities.len(), 2);
        assert_eq!(handles.part_entities.len(), 2);

        // Toggling Flecs 4.2 `DontFragment` tag `SiteHovered` MUST cause zero archetype table migrations,
        // and the typed query must filter on both the parent and the sparse tag.
        let tables_before = site.world.table_count();
        let root = handles.root;
        let e0 = handles.link_entities.first().copied().expect("link 0");
        site.world.add_tag_typed::<SiteHovered>(e0).expect("add hover");
        assert!(site.world.has_tag_typed::<SiteHovered>(e0).expect("has hover"));

        let mut hovered_links = 0usize;
        site.world.query::<&crate::SiteNodeKind>()
            .with_relation::<blaze_ecs::ChildOf>(root).expect("child")
            .with_tag::<SiteHovered>().expect("hover")
            .each_with_entity(|ent, kind| {
                assert_eq!(ent, e0);
                assert_eq!(*kind, crate::SiteNodeKind::Link(0));
                hovered_links += 1;
            })
            .expect("hovered link query");
        assert_eq!(hovered_links, 1);

        let _ = site.world.remove_tag_typed::<SiteHovered>(e0).expect("remove hover");
        assert!(!site.world.has_tag_typed::<SiteHovered>(e0).expect("no hover"));
        assert_eq!(site.world.table_count(), tables_before);
    }
}

#[test]
fn selshape_merges_rows_emits_concave_fillets_and_pulses() {
    let a = alloc();
    let frags = [
        Row { left: 10.0, top: 10.0, right: 120.0, bottom: 30.0 },
        Row { left: 40.0, top: 34.0, right: 160.0, bottom: 54.0 },
    ];
    let joined = with alloc = a { join_rows(&frags, 10.0, 1.0) }.expect("join_rows");
    let joined = guard_in(joined, a);
    assert_eq!(joined.0.len(), 2);
    // Neighboring lines snapped together cleanly
    assert!((joined.0.first().unwrap().bottom - joined.0.get(1).unwrap().top).abs() < 0.01);

    let (radii, fillets) = with alloc = a { outline_rows(joined.0.as_slice(), 4.0) }.expect("outline_rows");
    let radii = guard_in(radii, a);
    let fillets = guard_in(fillets, a);
    assert_eq!(radii.0.len(), 2);
    // Both left and right edges stepped, producing 2 concave inner-corner fillets!
    assert_eq!(fillets.0.len(), 2);

    let peak = pulse_scale(0.18);
    assert!(peak > 1.02);
    let ps = shape_of(joined.0.as_slice(), 50.0, false);
    assert!(ps.live);
    assert!(ps.scale > 1.0);
}

#[test]
fn layout_find_matches_and_cursor_anchored_pinch_zoom_work() {
    let a = alloc();
    with alloc = a {
        let mut owner = guard_in(BlazeSite::new_in(a).expect("site"), a);
        let site = &mut owner.0;
        site.load_page_json(SAMPLE_PAGE_JSON).expect("load");
        assert!(site.render_frame(1440.0, 400.0, 2.0, 100.0).is_ok());

        // Find case-insensitively matches both occurrences of "Rust"
        let matches = find_matches(&site.layout, "rust", a).expect("find");
        assert_eq!(matches.len(), 2);
        let mut out = OwnString::new_in(a);
        copy_text(&site.layout, matches.first().unwrap().from, matches.first().unwrap().to, &mut out).expect("copy");
        assert_eq!(out.as_str(), "Rust");

        // Word range selection around first match
        let wr = word_range(&site.layout, matches.first().unwrap().from);
        assert_eq!(wr.from, matches.first().unwrap().from);
        assert_eq!(wr.to, matches.first().unwrap().to);
        drop(matches);

        // Trackpad pinch-to-zoom keeps the point under cursor (sx, sy) pinned in page coordinates!
        let sx = 680.0;
        let sy = 120.0;
        let (before_px, before_py) = site.screen_to_page(sx, sy);
        assert!(site.on_pinch(sx, sy, 3.0).expect("pinch 3x"));
        assert!((site.zoom() - 3.0).abs() < 1e-4);
        let (after_px, after_py) = site.screen_to_page(sx, sy);
        assert!((before_px - after_px).abs() < 0.05);
        assert!((before_py - after_py).abs() < 0.05);

        // Cmd+F opens native WebGPU find bar and finds "rust"
        assert!(site.on_key_down(key::FIND_F, false, true, 200.0).expect("cmd+f"));
        assert!(site.find_open());
        for ch in "rust".chars() {
            assert!(site.on_text_char(ch, 210.0).expect("type"));
        }
        assert_eq!(site.find_match_count(), 2);

        // Frame emits shapes, find highlights, native find bar, and zoom HUD pill!
        let wants_next = site.render_frame(1440.0, 900.0, 2.0, 220.0).expect("render");
        assert!(wants_next);
        assert!(site.instances().len() > 10);
        assert!(site.instances().iter().any(|i| (i.fx.x - site_kind::SHADOW).abs() < 0.1));

        // All 9 SVGs are embedded directly inside `blaze-site` and declare explicit `viewBox`
        for img in ImageName::ALL {
            let src = img.svg_source();
            assert!(src.contains("<svg"));
            assert!(src.contains("viewBox="));
            assert!(!src.contains("<?xml"));
        }

        // Reset zoom returns to 100% centered
        assert!(site.reset_zoom().expect("reset"));
        assert!((site.zoom() - 1.0).abs() < 1e-5);
        assert!((site.pan_x()).abs() < 1e-5);

        // Verify responsive narrow layout builds cleanly too
        let narrow_layout = layout_page(
            &site.model,
            390.0,
            &site.table,
            Viewport { width: 390.0, height: 844.0 },
            a,
        )
        .expect("narrow layout");
        assert!(narrow_layout.height > 100.0);
    }
}

#[test]
fn projects_live_ecs_world_into_semantic_html_for_non_webgpu_browsers() {
    let a = alloc();
    with alloc = a {
        let mut owner = guard_in(BlazeSite::new_in(a).expect("site"), a);
        let site = &mut owner.0;
        site.load_page_json(SAMPLE_PAGE_JSON).expect("load");
        let mut html = OwnString::new_in(a);
        let count = site.project_html(&mut html).expect("project_html");
        assert!(count >= 8);

        let s = html.as_str();
        assert!(s.contains("data-ecs-kind=\"page-root\""));
        assert!(s.contains("data-ecs-kind=\"block:bar\""));
        assert!(s.contains("data-ecs-kind=\"block:title\""));
        assert!(s.contains("data-ecs-kind=\"block:command\""));
        assert!(s.contains("data-ecs-kind=\"block:list\""));
        assert!(s.contains("data-ecs-kind=\"list-item\""));
        assert!(s.contains("data-ecs-kind=\"copy-button\""));
        assert!(s.contains("data-copy=\"curl -fsSL https://blazelang.dev/install.sh | sh\""));
        assert!(s.contains("data-tip=\"part:1\""));
        assert!(s.contains("<template data-tip-key=\"ref:ReadOnly\">"));
        assert!(s.contains("ReadOnly"));
        assert!(s.contains("<ul class=\"sub-list\">"));
    }
}

#[test]
fn projection_uses_svg_presentation_attributes_and_escaped_links() {
    let a = alloc();
    with alloc = a {
        let mut owner = guard_in(BlazeSite::new_in(a).expect("site"), a);
        let site = &mut owner.0;
        site.load_page_json(br#"{
            "blocks": [{"kind":"title","words":[{"image":"helix"},{"text":"A&B","link":0}]}],
            "links": [{"href":"/docs?a=1&b=2"}]
        }"#).expect("load");
        let mut html = OwnString::new_in(a);
        site.project_html(&mut html).expect("project");
        let s = html.as_str();
        assert!(!s.contains(" style="));
        assert!(s.contains("fill-rule=\"evenodd\""));
        assert!(s.contains("href=\"/docs?a=1&amp;b=2\""));
        assert!(s.contains("A&amp;B"));
    }
}

#[test]
fn typed_query_supports_fetches_filters_relations_dont_fragment_and_cascade() {
    use blaze_ecs::{ChildOf, Entity, Relation, World};

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct Pos {
        x: i32,
        y: i32,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct Vel {
        dx: i32,
        dy: i32,
    }
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct Depth(u32);
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct Frozen;
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct Active;
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct HoveredSparse;
    struct Likes;
    impl Relation for Likes {}

    let a = alloc();
    with alloc = a {
        let mut owner = guard_in(World::new().expect("world"), a);
        let w = &mut owner.0;
        w.mark_tag_dont_fragment::<HoveredSparse>().expect("df");

        let hero = w.spawn().expect("hero");
        let enemy = w.spawn().expect("enemy");
        let root = w.spawn().expect("root");
        let child = w.spawn().expect("child");
        let grandchild = w.spawn().expect("grandchild");
        let frozen = w.spawn().expect("frozen");
        let prefab = w.spawn().expect("prefab");

        // Hierarchy: root (depth 0) -> child (depth 1) -> grandchild (depth 2)
        w.set_copy(root, Pos { x: 10, y: 0 }).expect("p");
        w.set_copy(root, Vel { dx: 1, dy: 0 }).expect("v");
        w.set_copy(root, Depth(0)).expect("d");
        w.add_tag_typed::<Active>(root).expect("t");

        w.set_copy(child, Pos { x: 20, y: 0 }).expect("p");
        w.set_copy(child, Vel { dx: 2, dy: 0 }).expect("v");
        w.set_copy(child, Depth(1)).expect("d");
        w.add_tag_typed::<Active>(child).expect("t");
        w.relate::<ChildOf>(child, root).expect("r");
        w.relate::<Likes>(child, hero).expect("likes");
        w.add_tag_typed::<HoveredSparse>(child).expect("df hover");

        w.set_copy(grandchild, Pos { x: 30, y: 0 }).expect("p");
        w.set_copy(grandchild, Vel { dx: 3, dy: 0 }).expect("v");
        w.set_copy(grandchild, Depth(2)).expect("d");
        w.add_tag_typed::<Active>(grandchild).expect("t");
        w.relate::<ChildOf>(grandchild, child).expect("r");
        w.relate::<Likes>(grandchild, enemy).expect("likes enemy");

        w.set_copy(frozen, Pos { x: 100, y: 0 }).expect("p");
        w.set_copy(frozen, Vel { dx: 50, dy: 0 }).expect("v");
        w.add_tag_typed::<Active>(frozen).expect("t");
        w.add_tag_typed::<Frozen>(frozen).expect("frozen");

        w.set_copy(prefab, Pos { x: 999, y: 0 }).expect("p");
        w.set_copy(prefab, Vel { dx: 1, dy: 0 }).expect("v");
        w.add_tag(prefab, w.prefab()).expect("prefab");

        // 1. Inline Flecs `each` query with `&mut`, `&`, `!Frozen`, `tag(Active)` (excludes prefab & frozen)
        w.query::<(&mut Pos, &Vel)>()
            .without::<Frozen>().expect("not frozen")
            .with_tag::<Active>().expect("active")
            .each(|(p, v)| p.x += v.dx)
            .expect("inline each");
        assert_eq!(w.get::<Pos>(root).unwrap().unwrap().x, 11);
        assert_eq!(w.get::<Pos>(child).unwrap().unwrap().x, 22);
        assert_eq!(w.get::<Pos>(grandchild).unwrap().unwrap().x, 33);
        assert_eq!(w.get::<Pos>(frozen).unwrap().unwrap().x, 100);
        assert_eq!(w.get::<Pos>(prefab).unwrap().unwrap().x, 999);

        // 2. Flecs `cascade(ChildOf)` visits strictly parent-before-child (`0 -> 1 -> 2`)!
        let mut visited_depths = guard_in(Vec::<u32>::new(), a);
        w.query::<&Depth>().cascade::<ChildOf>().expect("cascade filter")
            .each(|d| visited_depths.0.try_push(d.0).expect("depth"))
            .expect("cascade");
        assert_eq!(visited_depths.0.as_slice(), &[0, 1, 2]);

        // 3. Flecs 4.2 `DontFragment` sparse tag filtering (`tag(HoveredSparse)` & `!tag(HoveredSparse)`)!
        let mut hovered_ents = guard_in(Vec::<Entity>::new(), a);
        w.query::<&Pos>().with_tag::<HoveredSparse>().expect("hovered")
            .each_with_entity(|ent, _p| hovered_ents.0.try_push(ent).expect("entity"))
            .expect("sparse tag query");
        assert_eq!(hovered_ents.0.as_slice(), &[child]);

        let not_hovered = w.query::<&Pos>()
            .with_tag::<Active>().expect("active")
            .without::<Frozen>().expect("not frozen")
            .without_tag::<HoveredSparse>()
            .expect("not hovered")
            .count()
            .expect("count");
        assert_eq!(not_hovered, 2); // root and grandchild

        // 4. Exact & wildcard relation pairs: `(Likes, *)`, `!(Likes, enemy)`, `(ChildOf, root)`!
        let likes_any = w.query::<&Pos>().with_any_relation::<Likes>().expect("q").count().expect("c");
        assert_eq!(likes_any, 2);
        let likes_not_enemy = w.query::<&Pos>()
            .with_any_relation::<Likes>().expect("likes")
            .without_relation::<Likes>(enemy)
            .expect("q")
            .count()
            .expect("c");
        assert_eq!(likes_not_enemy, 1);

        // 5. SoA `chunk` mode & `prefabs` inclusion + `.build_cached()`
        let mut chunk_sum = 0i32;
        w.query::<&Pos>().with_relation::<ChildOf>(root).expect("child")
            .each_chunk(|ps| {
                for p in ps {
                    chunk_sum += p.x;
                }
            })
            .expect("chunk");
        assert_eq!(chunk_sum, 22);

        let with_prefabs = w.query::<&Pos>().include_prefabs().count().expect("prefabs");
        assert_eq!(with_prefabs, 5);

        let cached = w.query::<(&Pos, &Vel)>().without::<Frozen>()
            .expect("build")
            .build_cached()
            .expect("cached");
        let mut cached = guard_in(cached, a);
        let matched_tables = w.query_tables(&mut cached.0).expect("sync");
        assert!(!matched_tables.is_empty());
    }
}

#[test]
fn renders_ecs_driven_open_graph_card_via_rust_gpu_slug_shader() {
    let a = alloc();
    with alloc = a {
        let mut owner = guard_in(BlazeSite::new_in(a).expect("site"), a);
        let site = &mut owner.0;
        site.load_page_json(SAMPLE_PAGE_JSON).expect("load");
        let (stats, rgba) = site.render_og_rgba().expect("render_og_rgba");
        assert_eq!(stats.width, crate::OG_WIDTH);
        assert_eq!(stats.height, crate::OG_HEIGHT);
        assert_eq!(rgba.len(), 1200 * 630 * 4);
        assert!(stats.ecs_entities_queried >= 4);
        assert!(stats.inst_count >= 6);
        // Verify the obsidian border card / ember accent actually painted non-uniform pixels
        let first_px = rgba.as_slice().get(0..4).unwrap_or(&[]);
        let mut diff_pixels = 0usize;
        for chunk in rgba.as_slice().chunks_exact(4) {
            if chunk != first_px {
                diff_pixels += 1;
            }
        }
        assert!(stats.view_entities_laid_out >= 10);
        assert!(diff_pixels > 1000, "expected rendered SDF plates/rings/accent on OG card");
        drop(rgba);
    }
}

#[test]
fn scene_builder_declares_prefabs_relations_tags_singletons_and_hierarchies() {
    use blaze_ecs::{ChildOf, Relation, SceneBuilder, World};

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct Mass(u32);
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct Radius(u32);
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct Gravity(u32);
    struct Habitable;
    struct Orbits;
    impl Relation for Orbits {}

    let a = alloc();
    with alloc = a {
        let mut owner = guard_in(World::new().expect("world"), a);
        let w = &mut owner.0;

        let mut scene = SceneBuilder::new(w);
        scene.singleton(Gravity(98)).expect("gravity");
        let planet = scene.prefab("Planet", |scene, planet| {
            scene.world_mut().set_copy(planet, Mass(100))?;
            scene.world_mut().set_copy(planet, Radius(64))
        }).expect("planet");
        scene.entity("SolarSystem", |scene, _| {
            scene.instantiate(planet, "Earth", |scene, earth| {
                scene.world_mut().add_tag_typed::<Habitable>(earth)?;
                scene.world_mut().set_copy(earth, Radius(6371))?;
                scene.entity("Moon", |scene, moon| {
                    scene.world_mut().relate::<Orbits>(moon, earth)?;
                    scene.world_mut().set_copy(moon, Mass(1))
                })?;
                Ok(())
            })?;
            Ok(())
        }).expect("solar system");

        assert_eq!(w.singleton::<Gravity>().unwrap().copied(), Some(Gravity(98)));
        let sys = w.entity_by_name("SolarSystem").expect("SolarSystem");
        let earth = w.entity_by_name("Earth").expect("Earth");
        let moon = w.entity_by_name("Moon").expect("Moon");
        assert_eq!(w.parent_of(earth).unwrap(), Some(sys));
        assert_eq!(w.parent_of(moon).unwrap(), Some(earth));
        assert!(w.has_tag_typed::<Habitable>(earth).unwrap());
        assert!(w.has_relation::<Orbits>(moon, earth).unwrap());
        assert_eq!(w.get::<Mass>(earth).unwrap().copied(), Some(Mass(100)));
        assert_eq!(w.get::<Radius>(earth).unwrap().copied(), Some(Radius(6371)));

        let orbiters = w.query::<&Mass>()
            .with_relation::<Orbits>(earth).expect("orbits")
            .with_relation::<ChildOf>(earth)
            .expect("q")
            .count()
            .expect("c");
        assert_eq!(orbiters, 1);
    }
}

#[test]
fn ios_touch_selection_long_press_handles_drag_copy_and_dismiss() {
    let a = alloc();
    with alloc = a {
        let mut owner = guard_in(BlazeSite::new_in(a).expect("site"), a);
        let site = &mut owner.0;
        site.load_page_json(SAMPLE_PAGE_JSON).expect("load");
        let _ = site.render_frame(390.0, 844.0, 2.0, 100.0).expect("render");
        assert!(!site.has_selection());

        // Find "Rust" in the title ("What if Rust compiled instantly?") and press the RIGHT HALF of 't'
        // to verify word selection converts to the character under the touch (not the next separator).
        let total_chars = site.layout.chars.len();
        assert!(total_chars > 20, "expected laid out chars");
        let r_idx = site
            .layout
            .chars
            .as_slice()
            .iter()
            .position(|c| c.ch == 'R')
            .expect("expected 'R' in sample page");
        let last_of_rust = site.layout.chars.as_slice()[r_idx + 3];
        assert_eq!(last_of_rust.ch, 't');
        let right_half_x = last_of_rust.x0 + (last_of_rust.x1 - last_of_rust.x0) * 0.85;
        let (sx, sy) = site.page_to_screen(right_half_x, (last_of_rust.top + last_of_rust.bottom) * 0.5);

        // 1. Long-press on the right half of 't' selects "Rust" cleanly (never crossing space boundaries)
        assert!(site.on_touch_long_press(sx, sy, 500.0).expect("long_press"));
        assert!(site.has_selection());
        let word_sel = site.selection_range().expect("word_sel");
        let mut word_txt = OwnString::new_in(a);
        crate::layout::copy_text(&site.layout, word_sel.from, word_sel.to, &mut word_txt).expect("copy");
        assert_eq!(word_txt.as_str(), "Rust");

        // 2. Dragging while still holding long-press extends selection to a later word
        let last_c = site.layout.chars.as_slice()[word_sel.to + 4];
        let (ex, ey) = site.page_to_screen((last_c.x0 + last_c.x1) * 0.5, (last_c.top + last_c.bottom) * 0.5);
        assert!(site.on_touch_drag_selection(ex, ey, 550.0).expect("drag"));
        let ext_sel = site.selection_range().expect("ext_sel");
        assert!(ext_sel.to > word_sel.to, "expected extended selection");

        // 3. Releasing drag reveals the floating Copy | Select All pill and handles
        site.on_touch_end_selection();
        let inst_before = site.instances().len();
        let _ = site.render_frame(390.0, 844.0, 2.0, 600.0).expect("render with handles & pill");
        assert!(site.instances().len() > inst_before, "expected handle + menu instances");

        // 4. Hitting end handle grabs mode 2 and drags cleanly (and supports start handle grab too)
        let end_char = site.layout.chars.as_slice()[ext_sel.to - 1];
        let (hx, hy) = site.page_to_screen(end_char.x1, end_char.bottom + 5.0);
        assert_eq!(site.on_touch_hit_selection(hx, hy), 2);
        assert!(!site.has_touch_handle_moved());
        let more_c = site.layout.chars.as_slice()[(ext_sel.to + 3).min(total_chars - 1)];
        let (mx, my) = site.page_to_screen(more_c.x1, (more_c.top + more_c.bottom) * 0.5);
        assert!(site.on_touch_drag_selection(mx, my + 8.0, 650.0).expect("handle drag"));
        assert!(site.has_touch_handle_moved());
        site.on_touch_end_selection();

        // 5. Tapping the Copy button in the floating pill copies the selected text
        let sel_now = site.selection_range().expect("sel_now");
        let mut expected_copy = OwnString::new_in(a);
        crate::layout::copy_text(&site.layout, sel_now.from, sel_now.to, &mut expected_copy).expect("expected");
        let first_c = site.layout.chars.as_slice()[sel_now.from];
        let (fx, fy) = site.page_to_screen(first_c.x0, first_c.top);
        let pill_y = if fy - 54.0 >= 12.0 { fy - 36.0 } else { fy + 40.0 };
        let mut hit_x = None;
        for dx in (-120..=120).step_by(10) {
            let test_x = (fx + f32::from(i16::try_from(dx).unwrap_or(0))).clamp(14.0, 376.0);
            if site.on_touch_hit_selection(test_x, pill_y) == 3 {
                hit_x = Some(test_x);
                break;
            }
        }
        let copy_tap_x = hit_x.expect("expected to hit floating Copy pill");
        assert_eq!(site.on_touch_tap(copy_tap_x, pill_y, 700.0).expect("tap copy"), 1);
        let mut copied = OwnString::new_in(a);
        assert!(site.take_pending_copy(&mut copied).expect("pending copy"));
        assert_eq!(copied.as_str(), expected_copy.as_str());

        // 6. Tapping outside dismisses selection cleanly
        assert_eq!(site.on_touch_tap(10.0, 800.0, 1200.0).expect("dismiss"), 1);
        assert!(!site.has_selection());
    }
}

#[test]
fn ios_touch_double_tap_word_and_triple_tap_paragraph_selection() {
    let a = alloc();
    with alloc = a {
        let mut owner = guard_in(BlazeSite::new_in(a).expect("site"), a);
        let site = &mut owner.0;
        site.load_page_json(SAMPLE_PAGE_JSON).expect("load");
        let _ = site.render_frame(390.0, 844.0, 2.0, 100.0).expect("render");

        let r_idx = site
            .layout
            .chars
            .as_slice()
            .iter()
            .position(|c| c.ch == 'R')
            .expect("expected 'R' in sample page");
        let last_of_rust = site.layout.chars.as_slice()[r_idx + 3];
        let (sx, sy) = site.page_to_screen(
            last_of_rust.x0 + (last_of_rust.x1 - last_of_rust.x0) * 0.85,
            (last_of_rust.top + last_of_rust.bottom) * 0.5,
        );

        // Tap 1 + Tap 2 => selects word "Rust"
        let _ = site.on_touch_tap(sx, sy, 200.0).expect("tap1");
        assert!(!site.has_selection());
        assert_eq!(site.on_touch_tap(sx, sy, 320.0).expect("tap2"), 1);
        let word_sel = site.selection_range().expect("word_sel");
        let mut txt = OwnString::new_in(a);
        crate::layout::copy_text(&site.layout, word_sel.from, word_sel.to, &mut txt).expect("copy");
        assert_eq!(txt.as_str(), "Rust");

        // Tap 3 (even if touchstart hit a nearby handle without moving) => upgrades to full paragraph/item
        let hit = site.on_touch_hit_selection(sx, sy);
        if hit == 1 || hit == 2 {
            assert!(!site.has_touch_handle_moved());
            site.on_touch_end_selection();
        }
        assert_eq!(site.on_touch_tap(sx, sy, 460.0).expect("tap3"), 1);
        let para_sel = site.selection_range().expect("para_sel");
        assert!(para_sel.from < word_sel.from && para_sel.to == word_sel.to);
        crate::layout::copy_text(&site.layout, para_sel.from, para_sel.to, &mut txt).expect("copy");
        assert_eq!(txt.as_str(), "Blaze Rust");
    }
}

#[test]
fn touch_scroll_inertia_friction_decay_and_overscroll_clamping() {
    let a = alloc();
    with alloc = a {
        let mut owner = guard_in(BlazeSite::new_in(a).expect("site"), a);
        let site = &mut owner.0;
        site.load_page_json(SAMPLE_PAGE_JSON).expect("load");
        // Use a short viewport so the page has plenty of scrollable height
        let _ = site.render_frame(390.0, 260.0, 2.0, 100.0).expect("render");
        assert!(site.layout.height > 320.0, "expected scrollable layout");
        assert_eq!(site.scroll_y(), 0.0);

        // Overscroll upward from top clamps cleanly at 0.0
        site.on_touch_scroll_start(200.0, 100.0, 110.0);
        assert!(site.on_touch_scroll_move(200.0, 180.0, 126.0));
        assert_eq!(site.scroll_y(), 0.0);
        let _ = site.on_touch_scroll_end(130.0, false);
        site.stop_touch_momentum();

        // Flick downward (finger moves up: sy decreases -> positive scroll_y)
        site.on_touch_scroll_start(200.0, 220.0, 200.0);
        assert!(site.on_touch_scroll_move(200.0, 180.0, 216.0));
        assert!(site.on_touch_scroll_move(200.0, 130.0, 232.0));
        let scroll_after_drag = site.scroll_y();
        assert!(scroll_after_drag > 0.0, "expected downward scroll");
        assert!(site.on_touch_scroll_end(240.0, false), "expected inertial momentum to start");
        assert!(site.is_momentum_active());
        let (_, vy0) = site.touch_momentum_velocity();
        assert!(vy0 > 0.0 && vy0 <= crate::site::TOUCH_MOMENTUM_MAX_VEL);

        // Stepping frames advances scroll while velocity monotonically decays until stopping
        let wants = site.render_frame(390.0, 260.0, 2.0, 256.0).expect("step1");
        assert!(wants);
        let scroll_after_step = site.scroll_y();
        assert!(scroll_after_step >= scroll_after_drag);
        let (_, vy1) = site.touch_momentum_velocity();
        assert!(vy1 < vy0, "expected friction decay");

        let mut now = 256.0;
        for _ in 0..200 {
            now += 16.0;
            if !site.step_touch_momentum(now) {
                break;
            }
        }
        assert!(!site.is_momentum_active(), "expected momentum to decay to rest");
        let max_scroll = (site.layout.height - 260.0).max(0.0);
        assert!(site.scroll_y() >= 0.0 && site.scroll_y() <= max_scroll + 1e-3);
    }
}

#[test]
fn touch_pinch_to_zoom_focal_scaling_and_zoom_bounds() {
    let a = alloc();
    with alloc = a {
        let mut owner = guard_in(BlazeSite::new_in(a).expect("site"), a);
        let site = &mut owner.0;
        site.load_page_json(SAMPLE_PAGE_JSON).expect("load");
        let _ = site.render_frame(390.0, 260.0, 2.0, 100.0).expect("render");
        assert!((site.zoom() - 1.0).abs() < 1e-4);

        // Pinch out around (200, 120): distance doubles from 100 -> 200 => zoom doubles to 2.0
        // with focal point preserved on screen.
        let (anchor_px, anchor_py) = site.screen_to_page(200.0, 120.0);
        site.on_touch_pinch_start(150.0, 120.0, 250.0, 120.0);
        assert!(site.on_touch_pinch_move(100.0, 120.0, 300.0, 120.0).expect("pinch_in"));
        assert!((site.zoom() - 2.0).abs() < 0.02, "got zoom {}", site.zoom());
        let (after_sx, after_sy) = site.page_to_screen(anchor_px, anchor_py);
        assert!((after_sx - 200.0).abs() < 2.0, "expected focal x preserved, got {after_sx}");
        assert!((after_sy - 120.0).abs() < 2.0, "expected focal y preserved, got {after_sy}");

        // Repeated extreme pinch-out clamps strictly at MAX_ZOOM
        for _ in 0..16 {
            site.on_touch_pinch_start(150.0, 120.0, 250.0, 120.0);
            let _ = site.on_touch_pinch_move(50.0, 120.0, 350.0, 120.0).expect("max_zoom");
        }
        assert!((site.zoom() - crate::MAX_ZOOM).abs() < 1e-4, "expected MAX_ZOOM clamp");

        // Repeated extreme pinch-in clamps strictly at MIN_ZOOM
        for _ in 0..24 {
            site.on_touch_pinch_start(50.0, 120.0, 350.0, 120.0);
            let _ = site.on_touch_pinch_move(150.0, 120.0, 250.0, 120.0).expect("min_zoom");
        }
        assert!((site.zoom() - crate::MIN_ZOOM).abs() < 1e-4, "expected MIN_ZOOM clamp");
        site.on_touch_pinch_end();
    }
}
