use blaze_data::Value;
use blaze_json::{Limits, read_in};
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard, replace_linear};

use crate::{
    ApiError, EntityId, EntityKind, EntityMeta, MAX_MESSAGE_BYTES, OSC_CODE, PROTOCOL_VERSION,
    PUA_END, PUA_START, ServerMeta, SymbolSource, TermRegistry, encode_osc_7770_json,
    format_hex_color, parse_hex_color,
};

const TEST_META: ServerMeta<'static> =
    ServerMeta { pid: 4242, socket_path: "/tmp/blaze-shell-4242.sock" };

fn test_alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn parse_json<'a>(raw: &str, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
    read_in(raw.as_bytes(), Limits::SHIPPED, alloc).expect("valid JSON response")
}

fn parse_response<'a>(#[blaze::consumes] resp: String) -> Value<Alloc<'a>> using alloc: Alloc<'a> {
    let value = read_in(resp.as_bytes(), Limits::SHIPPED, alloc);
    resp.free();
    value.expect("valid JSON response")
}

#[test]
fn color_requires_exactly_three_or_four_ascii_pairs_after_hash() {
    assert_eq!(parse_hex_color("#00fF098a"), Some([0, 255, 9, 138]));
    assert_eq!(parse_hex_color("#00fF0900"), Some([0, 255, 9, 0]));
    for invalid in ["x000000", "#1234é", "#123456é", "#1234567", "#123456789", "#123456g0"] {
        assert_eq!(parse_hex_color(invalid), None);
    }
}

#[test]
fn pua_auto_assign_explicit_conflict_out_of_range_and_update() {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut reg = TermRegistry::new_in(alloc);
        assert_eq!(reg.revision(), 0);

        // Auto-assigns lowest unused PUA codepoint starting at PUA_START.
        let s1 = reg
            .register_symbol(
                "flame",
                None,
                1,
                SymbolSource::Text { text: String::from_str("🔥") },
            )
            .expect("register flame");
        assert_eq!(s1.codepoint, PUA_START);
        assert_eq!(s1.width_cells, 1);
        assert_eq!(s1.revision, 1);

        let s2 = reg
            .register_symbol(
                "bolt",
                None,
                99, // clamped to 2
                SymbolSource::Text { text: String::from_str("⚡") },
            )
            .expect("register bolt");
        assert_eq!(s2.codepoint, PUA_START + 1);
        assert_eq!(s2.width_cells, 2);
        assert_eq!(s2.revision, 2);

        // Explicit PUA slot.
        let s3 = reg
            .register_symbol(
                "star",
                Some(0xE250),
                0, // clamped to 1
                SymbolSource::Text { text: String::from_str("★") },
            )
            .expect("register star");
        assert_eq!(s3.codepoint, 0xE250);
        assert_eq!(s3.width_cells, 1);
        assert_eq!(s3.revision, 3);

        // Conflict error when another symbol requests an occupied slot.
        let conflict = reg
            .register_symbol(
                "other",
                Some(0xE250),
                1,
                SymbolSource::Text { text: String::from_str("x") },
            )
            .unwrap_err();
        assert!(matches!(&conflict, ApiError::CodepointInUse { codepoint: 0xE250, owner } if owner.as_str() == "star"));
        conflict.drop_with(alloc);

        // Out-of-range codepoint rejected (both below PUA_START and above PUA_END).
        let low = reg
            .register_symbol(
                "low",
                Some(PUA_START - 1),
                1,
                SymbolSource::Text { text: String::from_str("x") },
            )
            .unwrap_err();
        assert!(matches!(&low, ApiError::CodepointOutOfRange { codepoint } if *codepoint == PUA_START - 1));
        low.drop_with(alloc);

        let high = reg
            .register_symbol(
                "high",
                Some(PUA_END + 1),
                1,
                SymbolSource::Text { text: String::from_str("x") },
            )
            .unwrap_err();
        assert!(matches!(&high, ApiError::CodepointOutOfRange { codepoint } if *codepoint == PUA_END + 1));
        high.drop_with(alloc);

        // Updating an existing symbol with `requested_cp: None` preserves its codepoint & bumps revision.
        let updated = reg
            .register_symbol(
                "star",
                None,
                2,
                SymbolSource::Text { text: String::from_str("🌟") },
            )
            .expect("update star");
        assert_eq!(updated.codepoint, 0xE250);
        assert_eq!(updated.width_cells, 2);
        assert_eq!(updated.revision, 4);
        assert_eq!(reg.revision(), 4);

        // Updating an existing symbol with a new free PUA slot moves it cleanly.
        let moved = reg
            .register_symbol(
                "star",
                Some(0xE251),
                2,
                SymbolSource::Text { text: String::from_str("🌟") },
            )
            .expect("move star");
        assert_eq!(moved.codepoint, 0xE251);
        assert!(reg.symbol_by_codepoint(0xE250).is_none());
        assert_eq!(reg.symbol_by_codepoint(0xE251).unwrap().name.as_str(), "star");

        // Unregistering frees the lowest slot so the next auto-assigned symbol reuses it.
        assert!(reg.unregister_symbol("flame"));
        assert!(!reg.unregister_symbol("flame"));
        let reused = reg
            .register_symbol(
                "spark",
                None,
                1,
                SymbolSource::Text { text: String::from_str("✨") },
            )
            .expect("register spark");
        assert_eq!(reused.codepoint, PUA_START);

        // Invalid symbol slug names rejected.
        let too_long = [b'a'; crate::MAX_SYMBOL_NAME_BYTES + 1];
        for bad in ["", "has space", "bad/slash", core::str::from_utf8(&too_long).unwrap()] {
            let err = reg
                .register_symbol(
                    bad,
                    None,
                    1,
                    SymbolSource::Text { text: String::from_str("x") },
                )
                .unwrap_err();
            assert_eq!(err.code(), "invalid_field");
            err.drop_with(alloc);
        }
    }
}

#[test]
fn all_four_symbol_sources_and_base64_validation() {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut reg = TermRegistry::new_in(alloc);

        let png_b64 = blaze_base64::STANDARD.encode_in(b"\x89PNG\r\n\x1a\nfake-png-bytes", alloc);
        let font_b64 = blaze_base64::STANDARD.encode_in(b"OTTO-fake-font-payload-1234567890", alloc);

        reg.register_symbol(
            "logo.svg",
            None,
            1,
            SymbolSource::Svg {
                markup: String::from_str("<svg viewBox=\"0 0 16 16\"><circle r=\"8\"/></svg>"),
                monochrome: true,
            },
        )
        .expect("svg");

        reg.register_symbol(
            "nf:rust",
            None,
            1,
            SymbolSource::FontGlyph {
                font_name: Some(String::from_str("Symbols Nerd Font")),
                font_data_b64: Some(String::from_str(font_b64.as_str())),
                codepoint: 0xE7A8,
                tint: Some([0xDE, 0xA5, 0x84, 0xFF]),
            },
        )
        .expect("font_glyph");

        reg.register_symbol(
            "badge_png",
            None,
            2,
            SymbolSource::Png { data_b64: String::from_str(png_b64.as_str()) },
        )
        .expect("png");

        reg.register_symbol(
            "emoji-fire",
            None,
            2,
            SymbolSource::Text { text: String::from_str("🔥") },
        )
        .expect("text");

        assert_eq!(reg.symbol_by_name("logo.svg").unwrap().source.kind_str(), "svg");
        assert_eq!(reg.symbol_by_name("nf:rust").unwrap().source.kind_str(), "font_glyph");
        assert_eq!(reg.symbol_by_name("badge_png").unwrap().source.kind_str(), "png");
        assert_eq!(reg.symbol_by_name("emoji-fire").unwrap().source.kind_str(), "text");

        // Invalid base64 rejected for both Png and FontGlyph.
        for bad_b64 in ["", "abc", "!!!!", "AA==AAAA", "AAB="] {
            let err_png = reg
                .register_symbol(
                    "bad-png",
                    None,
                    1,
                    SymbolSource::Png { data_b64: String::from_str(bad_b64) },
                )
                .unwrap_err();
            assert_eq!(err_png.code(), "invalid_base64", "bad png b64 `{bad_b64}`");
            err_png.drop_with(alloc);

            let err_font = reg
                .register_symbol(
                    "bad-font",
                    None,
                    1,
                    SymbolSource::FontGlyph {
                        font_name: None,
                        font_data_b64: Some(String::from_str(bad_b64)),
                        codepoint: 0xE7A8,
                        tint: None,
                    },
                )
                .unwrap_err();
            assert_eq!(err_font.code(), "invalid_base64", "bad font b64 `{bad_b64}`");
            err_font.drop_with(alloc);
        }
    }
}

#[test]
fn entity_id_file_lookup_compact_parse_and_hex_colors() {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut reg = TermRegistry::new_in(alloc);

        let file_id = LinearGuard::new(EntityId::file(16777234, 9812345), |id| id.drop_with(alloc));
        assert_eq!(file_id.kind, EntityKind::File);
        assert_eq!(file_id.id.as_str(), "16777234:9812345");
        assert_eq!(file_id.parse_file_dev_ino(), Some((16777234, 9812345)));

        let compact_file = LinearGuard::new(EntityId::parse_compact("file:16777234:9812345").unwrap().expect("compact file"), |id| id.drop_with(alloc));
        assert_eq!(*compact_file, *file_id);

        let compact_host = LinearGuard::new(EntityId::parse_compact("host:hydra").unwrap().expect("compact host"), |id| id.drop_with(alloc));
        assert_eq!(compact_host.kind, EntityKind::Host);
        assert_eq!(compact_host.id.as_str(), "hydra");
        assert_eq!(compact_host.parse_file_dev_ino(), None);

        let compact_repo = LinearGuard::new(EntityId::parse_compact("repo:abc123").unwrap().expect("compact repo"), |id| id.drop_with(alloc));
        assert_eq!(compact_repo.kind, EntityKind::Repo);
        assert_eq!(compact_repo.id.as_str(), "abc123");

        for raw in ["unknown:123", "host:", "no-colon"] {
            let invalid = LinearGuard::new(EntityId::parse_compact(raw).unwrap(), |id| id.drop_with(alloc));
            assert!(invalid.is_none());
        }

        // Zero-alloc lookup via entity_file(dev, ino), including boundary u64 values.
        let mut meta = EntityMeta::new(LinearGuard::dismiss(file_id));
        replace_linear(&mut meta.display_name, Some(String::from_str("blaze"))).drop_with(alloc);
        replace_linear(&mut meta.symbol, Some(String::from_str("flame"))).drop_with(alloc);
        meta.color = parse_hex_color("#ff8800");
        reg.bind_entity(meta).expect("bind file");

        let mut max_meta = EntityMeta::new(EntityId::file(0, u64::MAX));
        replace_linear(&mut max_meta.display_name, Some(String::from_str("edge"))).drop_with(alloc);
        reg.bind_entity(max_meta).expect("bind max file");

        let found = reg.entity_file(16777234, 9812345).expect("entity_file hit");
        assert_eq!(found.display_name.as_ref().unwrap().as_str(), "blaze");
        assert_eq!(found.color, Some([0xFF, 0x88, 0x00, 0xFF]));

        let found_edge = reg.entity_file(0, u64::MAX).expect("entity_file u64::MAX hit");
        assert_eq!(found_edge.display_name.as_ref().unwrap().as_str(), "edge");
        assert!(reg.entity_file(1, 2).is_none());

        // Hex color parse & format round-trip.
        assert_eq!(parse_hex_color("#12Ab34"), Some([0x12, 0xAB, 0x34, 0xFF]));
        let hex = format_hex_color([0x12, 0xAB, 0x34, 0xFF]);
        assert_eq!(hex.as_str(), "#12ab34");
        hex.free();
        assert_eq!(parse_hex_color("#12ab3480"), Some([0x12, 0xAB, 0x34, 0x80]));
        let hex = format_hex_color([0x12, 0xAB, 0x34, 0x80]);
        assert_eq!(hex.as_str(), "#12ab3480");
        hex.free();
        assert_eq!(parse_hex_color("123456"), None);
        assert_eq!(parse_hex_color("#12345"), None);
        assert_eq!(parse_hex_color("#12345g"), None);
    }
}

#[test]
fn json_rpc_all_ops_and_error_paths() {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut reg = TermRegistry::new_in(alloc);

        // ping
        let (resp, mutated) = reg.apply_json(br#"{"op":"ping"}"#, TEST_META, alloc);
        assert!(!mutated);
        let v = parse_response(resp);
        assert_eq!(v.get("ok").unwrap().as_bool(), Some(true));
        assert_eq!(v.get("protocol").unwrap().as_u64(), Some(u64::from(PROTOCOL_VERSION)));
        assert_eq!(v.get("revision").unwrap().as_u64(), Some(0));

        // symbol.register (text, auto-assigned PUA)
        let (resp, mutated) = reg.apply_json(
            r#"{"op":"symbol.register","name":"flame","kind":"text","text":"🔥","width":2}"#.as_bytes(),
            TEST_META,
            alloc,
        );
        assert!(mutated);
        let v = parse_response(resp);
        assert_eq!(v.get("ok").unwrap().as_bool(), Some(true));
        let sym = v.get("symbol").unwrap();
        assert_eq!(sym.get("codepoint").unwrap().as_u64(), Some(u64::from(PUA_START)));
        assert_eq!(sym.get("codepoint_hex").unwrap().as_str(), Some("U+E100"));
        let expected_utf8 = char::from_u32(PUA_START).unwrap();
        let mut expected_str = String::new();
        expected_str.push(expected_utf8);
        assert_eq!(sym.get("utf8").unwrap().as_str(), Some(expected_str.as_str()));
        expected_str.free();

        // symbol.register (svg, explicit U+E200)
        let (resp, mutated) = reg.apply_json(
            br#"{"op":"symbol.register","name":"logo","codepoint":"U+E200","kind":"svg","svg":"<svg/>","monochrome":true}"#,
            TEST_META,
            alloc,
        );
        assert!(mutated);
        let v = parse_response(resp);
        assert_eq!(v.get("symbol").unwrap().get("codepoint").unwrap().as_u64(), Some(0xE200));

        // symbol.register (font_glyph with 0xE201 + base64 font)
        let font_b64 = blaze_base64::STANDARD.encode_in(b"TTF-DATA", alloc);
        let font_req = blaze_own::text::format(alloc, format_args!(
            r##"{{"op":"symbol.register","name":"glyph","codepoint":"0xE201","kind":"font_glyph","font_name":"Mono","font_data_b64":"{}","glyph_codepoint":"U+F120","tint":"#aabbcc80"}}"##,
            font_b64.as_str()
        ));
        let (resp, mutated) = reg.apply_json(font_req.as_bytes(), TEST_META, alloc);
        assert!(mutated);
        let v = parse_response(resp);
        assert_eq!(v.get("ok").unwrap().as_bool(), Some(true));
        assert_eq!(v.get("symbol").unwrap().get("tint").unwrap().as_str(), Some("#aabbcc80"));

        // symbol.register (png)
        let png_b64 = blaze_base64::STANDARD.encode_in(b"PNG-DATA", alloc);
        let png_req = blaze_own::text::format(alloc, format_args!(
            r#"{{"op":"symbol.register","name":"pic","kind":"png","data_b64":"{}"}}"#,
            png_b64.as_str()
        ));
        let (resp, mutated) = reg.apply_json(png_req.as_bytes(), TEST_META, alloc);
        assert!(mutated);
        assert_eq!(parse_response(resp).get("ok").unwrap().as_bool(), Some(true));

        // symbol.get by name and by codepoint
        let (resp, mutated) =
            reg.apply_json(br#"{"op":"symbol.get","name":"logo"}"#, TEST_META, alloc);
        assert!(!mutated);
        assert_eq!(
            parse_response(resp)
                .get("symbol")
                .unwrap()
                .get("codepoint")
                .unwrap()
                .as_u64(),
            Some(0xE200)
        );

        let (resp, mutated) =
            reg.apply_json(br#"{"op":"symbol.get","codepoint":"U+E200"}"#, TEST_META, alloc);
        assert!(!mutated);
        assert_eq!(
            parse_response(resp)
                .get("symbol")
                .unwrap()
                .get("name")
                .unwrap()
                .as_str(),
            Some("logo")
        );

        // A name and a codepoint must identify the same symbol in both wire formats.
        let (resp, mutated) = reg.apply_json(
            br#"{"op":"symbol.get","name":"logo","codepoint":"U+E200"}"#,
            TEST_META,
            alloc,
        );
        assert!(!mutated);
        assert_eq!(parse_response(resp).get("ok").unwrap().as_bool(), Some(true));
        let conflict = LinearGuard::new(reg.apply_osc_7770(b"op=symbol.get;name=logo;cp=U+E201", TEST_META, alloc), |o| o.drop_with(alloc));
        assert!(!conflict.mutated);
        let error = parse_json(conflict.response_json.as_str(), alloc);
        assert_eq!(error.get("code").unwrap().as_str(), Some("invalid_field"));

        // symbol.list (sorted by name)
        let (resp, mutated) = reg.apply_json(br#"{"op":"symbol.list"}"#, TEST_META, alloc);
        assert!(!mutated);
        let list_v = parse_response(resp);
        let syms = list_v.get("symbols").unwrap().as_list().unwrap();
        let names = syms.iter().map(|s| s.get("name").unwrap().as_str().unwrap());
        assert!(names.eq(["flame", "glyph", "logo", "pic"]));

        // entity.bind (file via dev + ino)
        let (resp, mutated) = reg.apply_json(
            r##"{"op":"entity.bind","kind":"file","dev":10,"ino":20,"symbol":"flame","display_name":"Blaze","color":"#ff5500","badge":"v2","hint_path":"/Volumes/Projects/blaze","attrs":{"b":"2","a":"1"}}"##
                .as_bytes(),
            TEST_META,
            alloc,
        );
        assert!(mutated);
        let ent_v = parse_response(resp);
        assert_eq!(ent_v.get("ok").unwrap().as_bool(), Some(true));
        assert_eq!(ent_v.get("entity").unwrap().get("id").unwrap().as_str(), Some("10:20"));
        assert_eq!(ent_v.get("entity").unwrap().get("dev").unwrap().as_u64(), Some(10));
        assert_eq!(ent_v.get("entity").unwrap().get("ino").unwrap().as_u64(), Some(20));

        // entity.bind (host via id)
        let (resp, mutated) = reg.apply_json(
            r#"{"op":"entity.bind","kind":"host","id":"hydra","symbol":"🦑","display_name":"Hydra"}"#
                .as_bytes(),
            TEST_META,
            alloc,
        );
        assert!(mutated);
        assert_eq!(parse_response(resp).get("ok").unwrap().as_bool(), Some(true));

        // entity.get (file via dev + ino)
        let (resp, mutated) =
            reg.apply_json(br#"{"op":"entity.get","kind":"file","dev":10,"ino":20}"#, TEST_META, alloc);
        assert!(!mutated);
        assert_eq!(
            parse_response(resp)
                .get("entity")
                .unwrap()
                .get("display_name")
                .unwrap()
                .as_str(),
            Some("Blaze")
        );

        // entity.list (all and filtered)
        let (resp, mutated) = reg.apply_json(br#"{"op":"entity.list"}"#, TEST_META, alloc);
        assert!(!mutated);
        assert_eq!(
            parse_response(resp).get("entities").unwrap().as_list().unwrap().len(),
            2
        );

        let (resp, mutated) =
            reg.apply_json(br#"{"op":"entity.list","kind":"host"}"#, TEST_META, alloc);
        assert!(!mutated);
        let hosts = parse_response(resp);
        assert_eq!(hosts.get("entities").unwrap().as_list().unwrap().len(), 1);
        assert_eq!(
            hosts.get("entities").unwrap().at(0).unwrap().get("id").unwrap().as_str(),
            Some("hydra")
        );

        // info
        let (resp, mutated) = reg.apply_json(br#"{"op":"info"}"#, TEST_META, alloc);
        assert!(!mutated);
        let info = parse_response(resp);
        assert_eq!(info.get("pid").unwrap().as_u64(), Some(4242));
        assert_eq!(info.get("socket").unwrap().as_str(), Some("/tmp/blaze-shell-4242.sock"));
        assert_eq!(info.get("symbols").unwrap().as_u64(), Some(4));
        assert_eq!(info.get("entities").unwrap().as_u64(), Some(2));
        assert_eq!(info.get("pua_range").unwrap().at(0).unwrap().as_str(), Some("U+E100"));
        assert_eq!(info.get("pua_range").unwrap().at(1).unwrap().as_str(), Some("U+EFFF"));

        // entity.unbind
        let (resp, mutated) = reg.apply_json(
            br#"{"op":"entity.unbind","kind":"file","dev":10,"ino":20}"#,
            TEST_META,
            alloc,
        );
        assert!(mutated);
        assert_eq!(parse_response(resp).get("removed").unwrap().as_bool(), Some(true));

        let (resp, mutated) = reg.apply_json(
            br#"{"op":"entity.unbind","kind":"file","dev":10,"ino":20}"#,
            TEST_META,
            alloc,
        );
        assert!(!mutated);
        assert_eq!(parse_response(resp).get("removed").unwrap().as_bool(), Some(false));

        // symbol.unregister
        let (resp, mutated) =
            reg.apply_json(br#"{"op":"symbol.unregister","name":"pic"}"#, TEST_META, alloc);
        assert!(mutated);
        assert_eq!(parse_response(resp).get("removed").unwrap().as_bool(), Some(true));

        // Error paths
        let (resp, mutated) = reg.apply_json(b"{not json", TEST_META, alloc);
        assert!(!mutated);
        assert_eq!(parse_response(resp).get("code").unwrap().as_str(), Some("invalid_json"));

        let (resp, mutated) = reg.apply_json(br#"{"op":"nope"}"#, TEST_META, alloc);
        assert!(!mutated);
        assert_eq!(parse_response(resp).get("code").unwrap().as_str(), Some("unknown_op"));

        let (resp, mutated) =
            reg.apply_json(br#"{"op":"symbol.get","name":"missing"}"#, TEST_META, alloc);
        assert!(!mutated);
        assert_eq!(parse_response(resp).get("code").unwrap().as_str(), Some("not_found"));

        let (resp, mutated) =
            reg.apply_json(br#"{"op":"entity.get","kind":"host","id":"missing"}"#, TEST_META, alloc);
        assert!(!mutated);
        assert_eq!(parse_response(resp).get("code").unwrap().as_str(), Some("not_found"));

        let (resp, mutated) = reg.apply_json(
            br#"{"op":"entity.bind","kind":"file","id":"1:2","dev":1,"ino":3}"#,
            TEST_META,
            alloc,
        );
        assert!(!mutated);
        assert_eq!(
            parse_response(resp).get("code").unwrap().as_str(),
            Some("invalid_field")
        );

        // TooLarge check
        let (resp, mutated) = {
            let mut oversized = LinearGuard::new(Vec::with_capacity(MAX_MESSAGE_BYTES + 1), |v| v.drop_with(alloc));
            oversized.resize(MAX_MESSAGE_BYTES + 1, b' ');
            reg.apply_json(oversized.as_slice(), TEST_META, alloc)
        };
        assert!(!mutated);
        assert_eq!(parse_response(resp).get("code").unwrap().as_str(), Some("too_large"));
    }
}

#[test]
fn osc_7770_json_and_compact_kv_modes() {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut reg = TermRegistry::new_in(alloc);

        // 1. JSON mode without reply
        let out1 = LinearGuard::new(reg.apply_osc_7770(
            r#"{"op":"symbol.register","name":"rocket","kind":"text","text":"🚀"}"#.as_bytes(),
            TEST_META,
            alloc,
        ), |o| o.drop_with(alloc));
        assert!(out1.mutated);
        assert!(out1.reply_osc.is_none());
        assert_eq!(parse_json(out1.response_json.as_str(), alloc).get("ok").unwrap().as_bool(), Some(true));

        // 2. JSON mode with reply: true
        let out2 = LinearGuard::new(reg.apply_osc_7770(
            br#"{"op":"ping","reply":true}"#,
            TEST_META,
            alloc,
        ), |o| o.drop_with(alloc));
        assert!(!out2.mutated);
        let expected_reply = LinearGuard::new(
            encode_osc_7770_json(out2.response_json.as_str()).expect("OSC reply"),
            |s| s.drop_with(alloc),
        );
        assert_eq!(out2.reply_osc.as_deref(), Some(expected_reply.as_str()));
        let (code, _) = expected_reply.as_str().strip_prefix("\x1b]").unwrap().split_once(';').unwrap();
        assert_eq!(code.parse::<u32>(), Ok(OSC_CODE));
        assert!(expected_reply.as_str().ends_with("\x1b\\"));

        // 3. Compact k=v mode: symbol.register with inferred kind=text
        let out3 = LinearGuard::new(reg.apply_osc_7770(
            "op=symbol.register;name=flame;text=🔥".as_bytes(),
            TEST_META,
            alloc,
        ), |o| o.drop_with(alloc));
        assert!(out3.mutated);
        assert!(out3.reply_osc.is_none());
        assert_eq!(reg.symbol_by_name("flame").unwrap().source.kind_str(), "text");

        // 4. Compact k=v mode: entity.bind with dev+ino, name->display_name, color, attr.*, reply=true
        let out4 = LinearGuard::new(reg.apply_osc_7770(
            "op=entity.bind;kind=file;dev=1;ino=2;symbol=flame;name=MyDir;color=#33aa99;attr.vcs=git;reply=true"
                .as_bytes(),
            TEST_META,
            alloc,
        ), |o| o.drop_with(alloc));
        assert!(out4.mutated);
        assert!(out4.reply_osc.is_some());
        let ent = reg.entity_file(1, 2).expect("bound file entity via OSC 7770");
        assert_eq!(ent.symbol.as_ref().unwrap().as_str(), "flame");
        assert_eq!(ent.display_name.as_ref().unwrap().as_str(), "MyDir");
        assert_eq!(ent.color, Some([0x33, 0xAA, 0x99, 0xFF]));
        assert_eq!(ent.attrs.len(), 1);
        assert_eq!(ent.attrs[0].0.as_str(), "vcs");
        assert_eq!(ent.attrs[0].1.as_str(), "git");

        // 5. Compact k=v error handling (missing '=')
        let bad = LinearGuard::new(reg.apply_osc_7770(b"op=ping;broken_segment", TEST_META, alloc), |o| o.drop_with(alloc));
        assert!(!bad.mutated);
        assert!(bad.reply_osc.is_none());
        assert_eq!(
            parse_json(bad.response_json.as_str(), alloc).get("code").unwrap().as_str(),
            Some("invalid_field")
        );
    }
}

#[test]
fn canonical_snapshot_exact_deterministic_roundtrip() {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut reg = TermRegistry::new_in(alloc);

        let png_b64 = blaze_base64::STANDARD.encode_in(b"\x89PNG-payload", alloc);
        let font_b64 = blaze_base64::STANDARD.encode_in(b"OTTO-font", alloc);

        // Insert symbols and entities out of alphabetical order.
        reg.register_symbol(
            "zeta",
            Some(0xE300),
            2,
            SymbolSource::Svg {
                markup: String::from_str("<svg><rect/></svg>"),
                monochrome: false,
            },
        )
        .unwrap();
        reg.register_symbol(
            "alpha",
            None,
            1,
            SymbolSource::FontGlyph {
                font_name: Some(String::from_str("NerdFont")),
                font_data_b64: Some(String::from_str(font_b64.as_str())),
                codepoint: 0xE7A8,
                tint: Some([0x10, 0x20, 0x30, 0x40]),
            },
        )
        .unwrap();
        reg.register_symbol("mid", None, 1, SymbolSource::Png { data_b64: String::from_str(png_b64.as_str()) })
            .unwrap();

        let mut e_host = LinearGuard::new(EntityMeta::new(EntityId::new(EntityKind::Host, "hydra")), |m| m.drop_with(alloc));
        e_host.attrs.reserve(2);
        replace_linear(&mut e_host.symbol, Some(String::from_str("alpha"))).drop_with(alloc);
        replace_linear(&mut e_host.display_name, Some(String::from_str("Hydra"))).drop_with(alloc);
        e_host.attrs.push((String::from_str("z"), String::from_str("last")));
        e_host.attrs.push((String::from_str("a"), String::from_str("first")));
        reg.bind_entity(LinearGuard::dismiss(e_host)).unwrap();

        let mut e_file = EntityMeta::new(EntityId::file(99, 1234));
        replace_linear(&mut e_file.symbol, Some(String::from_str("zeta"))).drop_with(alloc);
        e_file.color = Some([0xFF, 0x00, 0xAA, 0xFF]);
        replace_linear(&mut e_file.badge, Some(String::from_str("main"))).drop_with(alloc);
        replace_linear(&mut e_file.hint_path, Some(String::from_str("/repo"))).drop_with(alloc);
        reg.bind_entity(e_file).unwrap();

        let snap1 = LinearGuard::new(reg.encode_snapshot(alloc), |s| s.drop_with(alloc));
        let decoded = TermRegistry::decode_snapshot(snap1.as_bytes(), alloc).expect("decode snapshot");
        let snap2 = LinearGuard::new(decoded.encode_snapshot(alloc), |s| s.drop_with(alloc));

        // Exact byte-for-byte deterministic round-trip!
        assert_eq!(snap1.as_str(), snap2.as_str());
        assert_eq!(decoded.revision(), reg.revision());
        assert_eq!(decoded.symbols().len(), 3);
        assert_eq!(decoded.entities().len(), 2);

        // Verify canonical sorted order in snapshot: symbols alpha, mid, zeta; entities file then host.
        let v = parse_json(snap1.as_str(), alloc);
        assert_eq!(v.get("version").unwrap().as_u64(), Some(u64::from(PROTOCOL_VERSION)));
        assert_eq!(v.get("symbols").unwrap().at(0).unwrap().get("name").unwrap().as_str(), Some("alpha"));
        assert_eq!(v.get("symbols").unwrap().at(1).unwrap().get("name").unwrap().as_str(), Some("mid"));
        assert_eq!(v.get("symbols").unwrap().at(2).unwrap().get("name").unwrap().as_str(), Some("zeta"));
        assert_eq!(v.get("entities").unwrap().at(0).unwrap().get("kind").unwrap().as_str(), Some("file"));
        assert_eq!(v.get("entities").unwrap().at(1).unwrap().get("kind").unwrap().as_str(), Some("host"));

        // Invalid snapshot version rejected.
        let bad_ver = TermRegistry::decode_snapshot(
            br#"{"version":99,"revision":0,"symbols":[],"entities":[]}"#,
            alloc,
        )
        .unwrap_err();
        assert_eq!(bad_ver.code(), "invalid_field");
        bad_ver.drop_with(alloc);

        // Duplicate codepoint in snapshot rejected.
        let dup_cp = TermRegistry::decode_snapshot(
            br#"{"version":1,"revision":2,"symbols":[{"name":"a","codepoint":57600,"width":1,"kind":"text","text":"a","revision":1},{"name":"b","codepoint":57600,"width":1,"kind":"text","text":"b","revision":2}],"entities":[]}"#,
            alloc,
        )
        .unwrap_err();
        assert_eq!(dup_cp.code(), "codepoint_in_use");
        dup_cp.drop_with(alloc);
    }
}

#[test]
fn binding_deduplicates_before_replacement_and_snapshot_failure() {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut reg = TermRegistry::new_in(alloc);
        let mut meta = LinearGuard::new(EntityMeta::new(EntityId::new(EntityKind::Host, "host")), |m| m.drop_with(alloc));
        meta.attrs.reserve(3);
        for (key, value) in [("b", "old"), ("a", "first"), ("b", "new")] {
            meta.attrs.push((String::from_str(key), String::from_str(value)));
        }
        let stored = reg.bind_entity(LinearGuard::dismiss(meta)).unwrap();
        assert_eq!(stored.attrs.len(), 2);
        assert_eq!(stored.attrs[0].0.as_str(), "a");
        assert_eq!(stored.attrs[1].1.as_str(), "new");

        let copy = reg.try_clone().expect("clone registry");
        reg.bind_entity(EntityMeta::new(EntityId::new(EntityKind::Host, "host"))).unwrap();
        assert!(reg.entities()[0].attrs.is_empty());
        assert_eq!(copy.entities()[0].attrs.len(), 2);
        assert!(reg.unbind_entity(EntityKind::Host, "host"));

        let invalid = br#"{"version":1,"revision":2,"symbols":[],"entities":[
            {"kind":"host","id":"a","revision":1,"attrs":{"a":"1"}},
            {"kind":"host","id":"b","revision":2,"attrs":{"a":"1","b":2}}
        ]}"#;
        let error = TermRegistry::decode_snapshot(invalid, alloc).unwrap_err();
        assert_eq!(error.code(), "invalid_field");
        error.drop_with(alloc);
    }
}

#[test]
fn framing_conflicts_and_opaque_ids() {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut reg = TermRegistry::new_in(alloc);
        let frame = LinearGuard::new(encode_osc_7770_json("\"\u{9c}🔥\x07\x1b\"").expect("OSC frame"), |s| s.drop_with(alloc));
        assert_eq!(frame.as_str(), "\x1b]7770;\"\\u009c\\ud83d\\udd25\\u0007\\u001b\"\x1b\\");
        let out = LinearGuard::new(reg.apply_osc_7770(
            b"op=entity.bind;kind=file;id=01:2;name=a;display_name=b", TEST_META, alloc,
        ), |o| o.drop_with(alloc));
        assert!(!out.mutated);
        reg.bind_entity(EntityMeta::new(EntityId::new(EntityKind::File, "01:2"))).unwrap();
        let snap = LinearGuard::new(reg.encode_snapshot(alloc), |s| s.drop_with(alloc));
        let restored = TermRegistry::decode_snapshot(snap.as_bytes(), alloc).unwrap();
        assert_eq!(reg, restored);

        let bad = br#"{"version":1,"revision":0,"symbols":[],"entities":[{"kind":"host","id":"h","revision":1}]}"#;
        let error = TermRegistry::decode_snapshot(bad, alloc).unwrap_err();
        assert_eq!(error.code(), "invalid_field");
        error.drop_with(alloc);
    }
}

#[test]
fn aggregate_snapshot_limit_is_atomic() {
    let alloc = test_alloc();
    with alloc = alloc {
        let mut reg = TermRegistry::new_in(alloc);
        let mut half = String::with_capacity(MAX_MESSAGE_BYTES / 2);
        for _ in 0..MAX_MESSAGE_BYTES / 2 {
            half.push('a');
        }
        reg.register_symbol("a", None, 1, SymbolSource::Text { text: String::from_str(half.as_str()) }).unwrap();
        let err = reg.register_symbol("b", None, 1, SymbolSource::Text { text: String::from_str(half.as_str()) }).unwrap_err();
        assert_eq!(err.code(), "too_large");
        err.drop_with(alloc);
        assert_eq!(reg.revision(), 1);
        assert!(reg.unregister_symbol("a"));
        reg.register_symbol("b", None, 1, SymbolSource::Text { text: half }).unwrap();
    }
}
