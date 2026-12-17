//! Tests for explicit strict vs. lossy decoding, evolving schema round-tripping, finite version
//! dispatch, per-item fault isolation, and `blaze-sim` property tests with planted-bug controls.

use core::fmt;

use blaze_own::{BTreeMap, String, cap, planted::Planted, text::format};
use blaze_sim::{Broken, Config, Expect, NoPlant, Plant, Tape, controls};

use crate::{
    Cursor, Decoded, FromValue, FromValueLossy, Int, ItemOutcome, Kind, LossyPlant, Map, Shape,
    ShapeError, ToValue, Value, decode_list_isolated, decode_lossy, decode_strict,
    decode_versioned_str, merge_unknown_into, merge_unknown_into_planted,
};

use crate::test_support::{err as failure, ok, some};
use crate::tests::{Heap, deep_case, heap, shown, text};

#[test]
fn strict_decode_rejects_nested_fields_skipped_by_permissive_readers() {
    #[derive(Debug)]
    struct Permissive;

    impl FromValue<Heap> for Permissive {
        fn from_value(c: &Cursor<'_, '_, Heap>) -> Result<Self, ShapeError<Heap>> {
            let rows = c.field("rows")?;
            let (use_lossy, _extra) = rows.index(0)?.fields_allowing_extra(|f| f.take::<bool>("lossy"))?;
            if use_lossy {
                let decoded = rows.index(1)?.fields_lossy(|f| f.req::<bool>("enabled"))?;
                assert!(decoded.value);
            }
            Ok(Self)
        }
    }

    let strict = Value::record(heap()).field("lossy", &false).field("other", &1).build();
    let lossy = Value::record(heap()).field("lossy", &true).build();
    let enabled = Value::record(heap()).field("enabled", &true).field("other", &1).build();
    for (rows, path) in [
        (Value::array_from([strict], heap()), "rows[0]"),
        (Value::array_from([lossy, enabled], heap()), "rows[1]"),
    ] {
        let value = Value::record(heap()).entry("rows", rows).build();
        let root = Cursor::root(&value, heap());
        assert!(root.get::<Permissive>().is_ok());
        let error = failure(decode_strict::<Permissive, _>(&root));
        assert_eq!(error.path.as_str(), path);
        assert_eq!(error.shape, Shape::UnknownFields { count: 1 });
        assert!(error.note.as_str().contains("other"));

        // The plain child readers cannot return the unknowns to the parent.
        let wrapped = Value::record(heap()).entry("child", value).build();
        let parent = Cursor::root(&wrapped, heap());
        for error in [
            failure(parent.fields_lossy(|f| f.req::<Permissive>("child"))),
            failure(parent.fields_lossy(|f| f.opt::<Permissive>("child"))),
            failure(parent.fields_lossy(|f| f.opt_or_default("child", || Permissive))),
        ] {
            assert_eq!(error.path.as_str().strip_prefix("child."), Some(path));
            assert_eq!(error.shape, Shape::UnknownFields { count: 1 });
        }
    }
}

// ---------------------------------------------------------------------------
// Evolving schema fixtures: V1 <-> V2 with nested `Theme` structs
// ---------------------------------------------------------------------------

#[derive(Debug, PartialEq, Eq)]
struct ThemeV1 {
    name: String<Heap>,
    bold: bool,
}

impl FromValue<Heap> for ThemeV1 {
    fn from_value(c: &Cursor<'_, '_, Heap>) -> Result<ThemeV1, ShapeError<Heap>> {
        c.fields(|f| {
            Ok(ThemeV1 {
                name: text(f.cursor("name")?.text()?),
                bold: f.take_opt("bold")?.unwrap_or(false),
            })
        })
    }
}

impl FromValueLossy<Heap> for ThemeV1 {
    fn from_value_lossy(c: &Cursor<'_, '_, Heap>) -> Result<Decoded<ThemeV1, Heap>, ShapeError<Heap>> {
        c.fields_lossy(|f| {
            Ok(ThemeV1 {
                name: text(f.cursor("name")?.text()?),
                bold: f.opt_or_default("bold", || false)?,
            })
        })
    }
}

impl ToValue<Heap> for ThemeV1 {
    fn to_value(&self, alloc: Heap) -> Value<Heap> {
        Value::record(alloc).field("name", self.name.as_str()).field("bold", &self.bold).build()
    }
}

#[derive(Debug, PartialEq, Eq)]
struct ConfigV1 {
    schema: String<Heap>,
    font_size: u32,
    theme: ThemeV1,
}

impl FromValue<Heap> for ConfigV1 {
    fn from_value(c: &Cursor<'_, '_, Heap>) -> Result<ConfigV1, ShapeError<Heap>> {
        c.fields(|f| {
            let schema = text(f.cursor("schema")?.text()?);
            let font_size = f.take_opt("font_size")?.unwrap_or(12);
            let theme = f.take("theme")?;
            Ok(ConfigV1 { schema, font_size, theme })
        })
    }
}

impl FromValueLossy<Heap> for ConfigV1 {
    fn from_value_lossy(c: &Cursor<'_, '_, Heap>) -> Result<Decoded<ConfigV1, Heap>, ShapeError<Heap>> {
        c.fields_lossy(|f| {
            let schema = text(f.version_str("schema", &["v1", "v2"])?);
            let font_size = f.opt_or_default("font_size", || 12)?;
            let theme = f.req_lossy("theme")?;
            Ok(ConfigV1 { schema, font_size, theme })
        })
    }
}

impl ToValue<Heap> for ConfigV1 {
    fn to_value(&self, alloc: Heap) -> Value<Heap> {
        Value::record(alloc)
            .field("schema", self.schema.as_str())
            .field("font_size", &self.font_size)
            .field("theme", &self.theme)
            .build()
    }
}

#[derive(Debug, PartialEq, Eq)]
struct ShaderV2 {
    bloom: u32,
}

impl FromValue<Heap> for ShaderV2 {
    fn from_value(c: &Cursor<'_, '_, Heap>) -> Result<ShaderV2, ShapeError<Heap>> {
        c.fields(|f| Ok(ShaderV2 { bloom: f.take("bloom")? }))
    }
}

impl FromValueLossy<Heap> for ShaderV2 {
    fn from_value_lossy(c: &Cursor<'_, '_, Heap>) -> Result<Decoded<ShaderV2, Heap>, ShapeError<Heap>> {
        c.fields_lossy(|f| Ok(ShaderV2 { bloom: f.opt_or_default("bloom", || 0)? }))
    }
}

impl ToValue<Heap> for ShaderV2 {
    fn to_value(&self, alloc: Heap) -> Value<Heap> {
        Value::record(alloc).field("bloom", &self.bloom).build()
    }
}

#[derive(Debug, PartialEq, Eq)]
struct ThemeV2 {
    name: String<Heap>,
    bold: bool,
    accent: String<Heap>,
    shader: ShaderV2,
}

impl FromValue<Heap> for ThemeV2 {
    fn from_value(c: &Cursor<'_, '_, Heap>) -> Result<ThemeV2, ShapeError<Heap>> {
        c.fields(|f| {
            Ok(ThemeV2 {
                name: text(f.cursor("name")?.text()?),
                bold: f.take("bold")?,
                accent: text(f.cursor("accent")?.text()?),
                shader: f.take("shader")?,
            })
        })
    }
}

impl FromValueLossy<Heap> for ThemeV2 {
    fn from_value_lossy(c: &Cursor<'_, '_, Heap>) -> Result<Decoded<ThemeV2, Heap>, ShapeError<Heap>> {
        c.fields_lossy(|f| {
            Ok(ThemeV2 {
                name: text(f.cursor("name")?.text()?),
                bold: f.opt_or_default("bold", || false)?,
                accent: f.opt_or_default("accent", || text("#00ffaa"))?,
                shader: f.opt_lossy_or_default("shader", || ShaderV2 { bloom: 0 })?,
            })
        })
    }
}

impl ToValue<Heap> for ThemeV2 {
    fn to_value(&self, alloc: Heap) -> Value<Heap> {
        Value::record(alloc)
            .field("name", self.name.as_str())
            .field("bold", &self.bold)
            .field("accent", self.accent.as_str())
            .field("shader", &self.shader)
            .build()
    }
}

#[derive(Debug, PartialEq, Eq)]
struct ConfigV2 {
    schema: String<Heap>,
    font_size: u32,
    telemetry: bool,
    theme: ThemeV2,
}

impl FromValue<Heap> for ConfigV2 {
    fn from_value(c: &Cursor<'_, '_, Heap>) -> Result<ConfigV2, ShapeError<Heap>> {
        c.fields(|f| {
            let schema = text(f.cursor("schema")?.text()?);
            let font_size = f.take("font_size")?;
            let telemetry = f.take("telemetry")?;
            let theme = f.take("theme")?;
            Ok(ConfigV2 { schema, font_size, telemetry, theme })
        })
    }
}

impl FromValueLossy<Heap> for ConfigV2 {
    fn from_value_lossy(c: &Cursor<'_, '_, Heap>) -> Result<Decoded<ConfigV2, Heap>, ShapeError<Heap>> {
        c.fields_lossy(|f| {
            let schema = text(f.version_str("schema", &["v1", "v2"])?);
            let font_size = f.opt_or_default("font_size", || 12)?;
            let telemetry = f.opt_or_default("telemetry", || false)?;
            let theme = f.req_lossy("theme")?;
            Ok(ConfigV2 { schema, font_size, telemetry, theme })
        })
    }
}

impl ToValue<Heap> for ConfigV2 {
    fn to_value(&self, alloc: Heap) -> Value<Heap> {
        Value::record(alloc)
            .field("schema", self.schema.as_str())
            .field("font_size", &self.font_size)
            .field("telemetry", &self.telemetry)
            .field("theme", &self.theme)
            .build()
    }
}

// ---------------------------------------------------------------------------
// 1. Strict vs. lossy decoding semantics
// ---------------------------------------------------------------------------

#[test]
fn strict_vs_lossy_missing_required_defaulted_and_unknown_fields() {
    // Missing required field ("theme") is refused in BOTH strict and lossy.
    let v1 = || Value::record(heap()).field("schema", "v1");
    let dark = || Value::record(heap()).field("name", "dark");
    let missing_req = v1().field("font_size", &14).build();
    let root = Cursor::root(&missing_req, heap());
    assert_eq!(failure(decode_strict::<ConfigV1, _>(&root)).shape, Shape::Missing);
    let lossy_err = failure(decode_lossy::<ConfigV1, _>(&root));
    assert_eq!(lossy_err.shape, Shape::Missing);
    assert_eq!(shown(lossy_err), "theme: missing");

    // Near-miss typo on missing required field still gives the helpful hint in lossy mode.
    let typo_req = v1().entry("theem", dark().build()).build();
    let err = failure(decode_lossy::<ConfigV1, _>(&Cursor::root(&typo_req, heap())));
    assert_eq!(shown(err), r#"theme: missing (found unknown field "theem")"#);

    // Wrong kind on a defaulted field is REFUSED (never silently replaced with default!).
    let bad_kind = v1().field("font_size", "fourteen").entry("theme", dark().build()).build();
    let err = failure(decode_lossy::<ConfigV1, _>(&Cursor::root(&bad_kind, heap())));
    assert_eq!(shown(err), "font_size: expected integer, found text");

    // Missing and null defaulted fields are recorded with exact dotted paths.
    let with_defaults = v1().entry("font_size", Value::Null).entry("theme", dark().build()).build();
    let decoded = ok(decode_lossy::<ConfigV1, _>(&Cursor::root(&with_defaults, heap())));
    assert_eq!(
        decoded.value,
        ConfigV1 {
            schema: text("v1"),
            font_size: 12,
            theme: ThemeV1 { name: text("dark"), bold: false },
        }
    );
    assert!(!decoded.is_exact());
    assert!(!decoded.has_unknown());
    assert!(decoded.has_defaulted());
    assert!(decoded.defaulted.iter().map(String::as_str).eq(["font_size", "theme.bold"]));

    // Unknown extra fields are refused in strict mode, preserved in `unknown` in lossy mode.
    let future = || Value::array(heap()).item(&1).item(&2).item(&3).build();
    let with_extra = v1()
        .field("font_size", &14)
        .entry("future_top", future())
        .entry("theme", dark().field("bold", &true).field("accent", "#ff00aa").build())
        .build();
    let cursor = Cursor::root(&with_extra, heap());
    let strict_err = failure(decode_strict::<ConfigV1, _>(&cursor));
    assert!(matches!(strict_err.shape, Shape::UnknownFields { count: 1 }));
    let decoded = ok(decode_lossy::<ConfigV1, _>(&cursor));
    assert!(!decoded.is_exact());
    assert!(decoded.has_unknown());
    assert!(!decoded.has_defaulted());
    assert_eq!(
        decoded.unknown,
        Value::record(heap())
            .entry("future_top", future())
            .entry("theme", Value::record(heap()).field("accent", "#ff00aa").build())
            .build_map()
    );
    let paths = decoded.unknown_paths(heap());
    assert!(paths.iter().map(String::as_str).eq(["future_top", "theme.accent"]));

    // Exact document reports `is_exact() == true`.
    let exact = v1()
        .field("font_size", &14)
        .entry("theme", dark().field("bold", &true).build())
        .build();
    let decoded = ok(decode_lossy::<ConfigV1, _>(&Cursor::root(&exact, heap())));
    assert!(decoded.is_exact());
    assert!(!decoded.has_unknown());
    assert!(!decoded.has_defaulted());
    assert!(decoded.unknown_paths(heap()).is_empty());

    // `Decoded::map` preserves `unknown` and `defaulted`.
    let mapped = decoded.map(|cfg| cfg.font_size);
    assert_eq!(mapped.value, 14);
    assert!(mapped.is_exact());
}

// ---------------------------------------------------------------------------
// 2. Full evolving-schema lifecycle: V1 -> V2 -> V1 downgrade + edit -> V2 strict
// ---------------------------------------------------------------------------

#[test]
fn evolving_schema_v1_to_v2_downgrade_and_reupgrade_zero_data_loss() {
    // Step 1: Start with a V1 document on disk.
    let v1_disk = Value::record(heap())
        .field("schema", "v1")
        .field("font_size", &14)
        .entry("theme", Value::record(heap()).field("name", "nord").field("bold", &true).build())
        .build();

    // Step 2: Upgrade V1 -> V2 using `decode_lossy`; V2 explicitly reports every newly defaulted path.
    let upgraded = ok(decode_lossy::<ConfigV2, _>(&Cursor::root(&v1_disk, heap())));
    assert!(!upgraded.has_unknown());
    assert!(upgraded.has_defaulted());
    assert!(upgraded.defaulted.iter().map(String::as_str).eq(["telemetry", "theme.accent", "theme.shader"]));

    // Step 3: User configures V2-only features and writes the V2 document to disk.
    let v2_config = ConfigV2 {
        schema: text("v2"),
        font_size: upgraded.value.font_size,
        telemetry: true,
        theme: ThemeV2 {
            name: upgraded.value.theme.name,
            bold: upgraded.value.theme.bold,
            accent: text("#88c0d0"),
            shader: ShaderV2 { bloom: 7 },
        },
    };
    let v2_disk = v2_config.to_value(heap());

    // Verify V2 reads strictly.
    assert_eq!(ok(decode_strict::<ConfigV2, _>(&Cursor::root(&v2_disk, heap()))), v2_config);

    // Step 4: Older V1 binary opens the V2 file via `decode_lossy`!
    let mut downgraded = ok(decode_lossy::<ConfigV1, _>(&Cursor::root(&v2_disk, heap())));
    assert!(downgraded.has_unknown());
    assert!(!downgraded.has_defaulted());
    assert_eq!(
        downgraded.unknown,
        Value::record(heap())
            .field("telemetry", &true)
            .entry(
                "theme",
                Value::record(heap())
                    .field("accent", "#88c0d0")
                    .entry("shader", Value::record(heap()).field("bloom", &7).build())
                    .build(),
            )
            .build_map()
    );

    // Step 5: V1 user edits V1-known fields and saves back using `merge_unknown_into`.
    downgraded.value.font_size = 18;
    downgraded.value.theme.name = text("solarized");
    let mut saved_map = some(downgraded.value.to_value(heap()).into_map());
    merge_unknown_into(&mut saved_map, &downgraded.unknown, heap());
    let saved_disk = Value::Map(saved_map);

    // Step 6: V2 binary re-opens the V1-edited file STRICTLY with `decode_strict`:
    // ZERO data loss across downgrade + edit + re-upgrade, and V1 edits were preserved!
    let reupgraded = ok(decode_strict::<ConfigV2, _>(&Cursor::root(&saved_disk, heap())));
    assert_eq!(
        reupgraded,
        ConfigV2 {
            schema: text("v2"),
            font_size: 18,
            telemetry: true,
            theme: ThemeV2 {
                name: text("solarized"),
                bold: true,
                accent: text("#88c0d0"),
                shader: ShaderV2 { bloom: 7 },
            },
        }
    );
}

#[test]
fn merge_unknown_into_never_overwrites_existing_current_fields() {
    let theme = || Value::record(heap()).field("name", "solarized").field("nested", &42);
    let mut current = Value::record(heap())
        .field("font_size", &18)
        .entry("theme", theme().build())
        .build_map();

    let stale = Value::record(heap())
        .field("name", "stale")
        .entry("nested", Value::record(heap()).field("would_clobber", &true).build())
        .field("accent", "#ff00aa")
        .build();
    let unknown = Value::record(heap())
        .field("font_size", &999)
        .field("future", &true)
        .entry("theme", stale)
        .build_map();

    merge_unknown_into(&mut current, &unknown, heap());

    assert_eq!(
        Value::Map(current),
        Value::record(heap())
            .field("font_size", &18)
            .field("future", &true)
            .entry("theme", theme().field("accent", "#ff00aa").build())
            .build()
    );
}

// ---------------------------------------------------------------------------
// 3. Finite version dispatch (`decode_versioned_str`)
// ---------------------------------------------------------------------------

#[test]
fn present_version_at_depth_limit_is_not_a_typo() {
    fn read(cursor: &Cursor<'_, '_, Heap>, remaining: usize) -> Result<(), ShapeError<Heap>> {
        if remaining == 0 {
            return decode_versioned_str(cursor, "version", &["v1"]).map(|_| ());
        }
        read(&cursor.field("child")?, remaining - 1)
    }

    let mut doc = Value::record(heap()).field("version", "v1").build();
    for _ in 0..64 {
        let mut parent = Map::new_in(heap());
        parent.insert(text("child"), doc);
        doc = Value::Map(parent);
    }
    let error = failure(read(&Cursor::root(&doc, heap()), 64));
    assert_eq!(error.shape, Shape::Invalid { ty: "value" });
    assert_eq!(error.note.as_str(), "cursor nesting exceeds 64 steps");
}

#[test]
fn versioned_str_dispatches_strictly_with_closest_match_hints() {
    let ok_doc = Value::record(heap()).field("version", "v2").field("payload", &1).build();
    let root = Cursor::root(&ok_doc, heap());
    let tag: &str = ok(decode_versioned_str(&root, "version", &["v1", "v2"]));
    assert_eq!(tag, "v2");

    // Unknown version -> Shape::UnknownVariant with closest-match suggestion.
    let bad_ver = Value::record(heap()).field("version", "v3").build();
    let err = failure(decode_versioned_str(&Cursor::root(&bad_ver, heap()), "version", &["v1", "v2"]));
    assert_eq!(err.shape, Shape::UnknownVariant);
    assert_eq!(
        shown(err),
        r#"version: unknown variant "v3" (did you mean "v1"?); known: "v1", "v2""#
    );

    // Missing version key with near-miss typo.
    let typo_key = Value::record(heap()).field("verson", "v1").build();
    let err = failure(decode_versioned_str(&Cursor::root(&typo_key, heap()), "version", &["v1", "v2"]));
    assert_eq!(err.shape, Shape::Missing);
    assert_eq!(shown(err), r#"version: missing (found unknown field "verson")"#);

    // Non-text version value -> Shape::Expected.
    let int_ver = Value::record(heap()).field("version", &2).build();
    let err = failure(decode_versioned_str(&Cursor::root(&int_ver, heap()), "version", &["v1", "v2"]));
    assert_eq!(err.shape, Shape::Expected { expected: Kind::Text, found: Kind::Int });
    assert_eq!(shown(err), "version: expected text, found integer");
}

// ---------------------------------------------------------------------------
// 4. Per-item fault isolation (`decode_list_isolated`)
// ---------------------------------------------------------------------------

#[derive(Debug, PartialEq, Eq)]
struct HistoryBlock {
    version: String<Heap>,
    command: String<Heap>,
    exit_code: i32,
}

impl FromValue<Heap> for HistoryBlock {
    fn from_value(c: &Cursor<'_, '_, Heap>) -> Result<HistoryBlock, ShapeError<Heap>> {
        decode_versioned_str(c, "version", &["v1"])?;
        c.fields(|f| {
            Ok(HistoryBlock {
                version: text(f.cursor("version")?.text()?),
                command: text(f.cursor("command")?.text()?),
                exit_code: f.take("exit_code")?,
            })
        })
    }
}

impl FromValueLossy<Heap> for HistoryBlock {
    fn from_value_lossy(
        c: &Cursor<'_, '_, Heap>,
    ) -> Result<Decoded<HistoryBlock, Heap>, ShapeError<Heap>> {
        c.fields_lossy(|f| {
            let version = text(f.version_str("version", &["v1"])?);
            let command = text(f.cursor("command")?.text()?);
            let exit_code = f.opt_or_default("exit_code", || 0)?;
            Ok(HistoryBlock { version, command, exit_code })
        })
    }
}

#[test]
fn list_fault_isolation_degrades_corrupt_blocks_without_losing_session() {
    let block = |version: &str, command: &str| {
        Value::record(heap()).field("version", version).field("command", command)
    };
    let broken = || block("v1", "broken").field("exit_code", "not-an-int").build();
    let future = || block("v99", "future block").field("exit_code", &0).build();
    let blocks = Value::array_from(
        [
            block("v1", "cargo check").field("exit_code", &0).build(),
            broken(),
            block("v1", "git status").field("exit_code", &0).build(),
            future(),
        ],
        heap(),
    );
    let session = Value::record(heap()).entry("blocks", blocks).build();

    let root = Cursor::root(&session, heap());
    let blocks_cursor = ok(root.field("blocks"));
    let isolated = ok(decode_list_isolated(&blocks_cursor, decode_strict::<HistoryBlock, _>));

    assert_eq!(isolated.len(), 4);
    assert_eq!(isolated.ok_count(), 2);
    assert_eq!(isolated.degraded_count(), 2);
    assert!(isolated.has_degraded());
    assert!(!isolated.is_all_ok());

    assert!(isolated.ok_items().map(|b| b.command.as_str()).eq(["cargo check", "git status"]));

    let mut degraded = isolated.degraded_items();
    let first = some(degraded.next());
    let second = some(degraded.next());
    assert!(degraded.next().is_none());
    assert_eq!(first.0, 1);
    assert_eq!(shown(first.1), "blocks[1].exit_code: expected integer, found text");
    assert_eq!(*first.2, broken());

    assert_eq!(second.0, 3);
    assert_eq!(second.1.shape, Shape::UnknownVariant);
    assert_eq!(
        shown(second.1),
        r#"blocks[3].version: unknown variant "v99" (did you mean "v1"?); known: "v1""#
    );
    assert_eq!(*second.2, future());

    // Composes with `decode_lossy` directly too (preserving per-item `Decoded` with full `[i]` paths).
    let blocks = Value::array(heap())
        .value(block("v1", "ls").field("future_meta", &42).build())
        .item("not-even-a-map")
        .build();
    let lossy_session = Value::record(heap()).entry("blocks", blocks).build();
    let lossy_root = Cursor::root(&lossy_session, heap());
    let blocks_cursor = ok(lossy_root.field("blocks"));
    let lossy_list = ok(decode_list_isolated(&blocks_cursor, decode_lossy::<HistoryBlock, _>));
    assert_eq!(lossy_list.ok_count(), 1);
    assert_eq!(lossy_list.degraded_count(), 1);
    match &lossy_list.items[0] {
        ItemOutcome::Ok(decoded) => {
            assert_eq!(decoded.value.command, "ls");
            assert_eq!(decoded.value.exit_code, 0);
            assert!(decoded.defaulted.iter().map(String::as_str).eq(["blocks[0].exit_code"]));
            assert_eq!(decoded.unknown.get("future_meta"), Some(&Value::Int(Int::from_u64(42))));
        }
        ItemOutcome::Degraded { .. } => panic!("block 0 should decode lossily"),
    }
    match &lossy_list.items[1] {
        ItemOutcome::Degraded { index, error, raw } => {
            assert_eq!(*index, 1);
            assert_eq!(shown(error), "blocks[1]: expected map, found text");
            assert_eq!(*raw, Value::text("not-even-a-map", heap()));
        }
        ItemOutcome::Ok(_) => panic!("block 1 should be degraded"),
    }

    // Non-list container is still refused at the container level.
    let not_a_list = Value::record(heap()).field("blocks", &123).build();
    let err = failure(decode_list_isolated(
        &ok(Cursor::root(&not_a_list, heap()).field("blocks")),
        decode_strict::<HistoryBlock, _>,
    ));
    assert_eq!(shown(err), "blocks: expected list, found integer");
}

// ---------------------------------------------------------------------------
// 5. `blaze-sim` property test + planted-bug controls
// ---------------------------------------------------------------------------

#[derive(Debug, PartialEq, Eq)]
struct SimNested {
    req_n: u64,
    opt_a: u64,
    opt_b: u64,
}

#[derive(Debug, PartialEq, Eq)]
struct SimDoc {
    req_id: u64,
    opt_x: u64,
    opt_y: u64,
    nested: SimNested,
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum LossyBroken {
    /// `Decoded::unknown` did not match the model's exact unknown sub-map.
    UnknownMismatch { got_keys: String<Heap>, want_keys: String<Heap> },
    /// `Decoded::defaulted` did not match the model's exact list of defaulted dotted paths.
    DefaultedMismatch { got: String<Heap>, want: String<Heap> },
    /// `is_exact` / `has_unknown` / `has_defaulted` disagreed with `unknown` and `defaulted`.
    FlagsMismatch,
    /// Round-tripping through `merge_unknown_into_planted` lost an unknown field.
    MergeLostUnknown { key: String<Heap> },
    /// `merge_unknown_into_planted` overwrote a current field.
    MergeOverwroteCurrent { key: String<Heap> },
}

impl fmt::Display for LossyBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LossyBroken::UnknownMismatch { got_keys, want_keys } => {
                write!(f, "unknown mismatch: got {got_keys}, want {want_keys}")
            }
            LossyBroken::DefaultedMismatch { got, want } => {
                write!(f, "defaulted mismatch: got {got}, want {want}")
            }
            LossyBroken::FlagsMismatch => write!(f, "Decoded helper flags disagreed with contents"),
            LossyBroken::MergeLostUnknown { key } => {
                write!(f, "merge_unknown_into lost unknown field {key:?}")
            }
            LossyBroken::MergeOverwroteCurrent { key } => {
                write!(f, "merge_unknown_into overwrote current field {key:?}")
            }
        }
    }
}

fn lossy_agrees(tape: &Tape, plant: impl Planted<LossyPlant>) -> Result<(), Broken<LossyBroken>> {
    // Generate a random subset of present/missing/null optional fields and extra unknown fields
    // at both top-level and nested levels.
    let top_opt_x = tape.range(0..3, "top_opt_x"); // 0 = missing, 1 = null, 2 = present
    let top_opt_y = tape.range(0..3, "top_opt_y");
    let nested_opt_a = tape.range(0..3, "nested_opt_a");
    let nested_opt_b = tape.range(0..3, "nested_opt_b");

    let top_extra_pool = ["extra_1", "extra_2", "a.dotted", "sub_map"];
    let nested_extra_pool = ["n_extra_1", "n_extra_2", "k.dot"];

    let mut top_extras: BTreeMap<&str, u64, Heap> = BTreeMap::new_in(heap());
    for &k in &top_extra_pool {
        if tape.coin("include_top_extra") {
            top_extras.insert(k, tape.range(1..100, "top_extra_val"));
        }
    }
    let mut nested_extras: BTreeMap<&str, u64, Heap> = BTreeMap::new_in(heap());
    for &k in &nested_extra_pool {
        if tape.coin("include_nested_extra") {
            nested_extras.insert(k, tape.range(1..100, "nested_extra_val"));
        }
    }

    // Build nested input map.
    let mut nested_map = Map::new_in(heap());
    nested_map.insert(text("req_n"), Value::Int(Int::from_u64(7)));
    if nested_opt_a == 1 {
        nested_map.insert(text("opt_a"), Value::Null);
    } else if nested_opt_a == 2 {
        nested_map.insert(text("opt_a"), Value::Int(Int::from_u64(11)));
    }
    if nested_opt_b == 1 {
        nested_map.insert(text("opt_b"), Value::Null);
    } else if nested_opt_b == 2 {
        nested_map.insert(text("opt_b"), Value::Int(Int::from_u64(22)));
    }
    for (&k, &v) in &nested_extras {
        nested_map.insert(text(k), Value::Int(Int::from_u64(v)));
    }

    // Build top-level input map.
    let mut top_map = Map::new_in(heap());
    top_map.insert(text("req_id"), Value::Int(Int::from_u64(1)));
    if top_opt_x == 1 {
        top_map.insert(text("opt_x"), Value::Null);
    } else if top_opt_x == 2 {
        top_map.insert(text("opt_x"), Value::Int(Int::from_u64(10)));
    }
    if top_opt_y == 1 {
        top_map.insert(text("opt_y"), Value::Null);
    } else if top_opt_y == 2 {
        top_map.insert(text("opt_y"), Value::Int(Int::from_u64(20)));
    }
    top_map.insert(text("nested"), Value::Map(nested_map));
    for (&k, &v) in &top_extras {
        let val = if k == "sub_map" {
            Value::record(heap()).field("inner", &v).build()
        } else {
            Value::Int(Int::from_u64(v))
        };
        top_map.insert(text(k), val);
    }
    let input = Value::Map(top_map);

    // Decode lossily with the active plant.
    let root = Cursor::root(&input, heap());
    let decoded = ok(
        root.fields_lossy_planted(plant, |f| {
            let req_id = f.req::<u64>("req_id")?;
            let opt_x = f.opt_or_default("opt_x", || 100u64)?;
            let opt_y = f.opt_or_default("opt_y", || 200u64)?;
            let nested_cursor = f.cursor("nested")?;
            let nested_decoded = nested_cursor.fields_lossy_planted(plant, |nf| {
                Ok::<_, ShapeError<Heap>>(SimNested {
                    req_n: nf.req::<u64>("req_n")?,
                    opt_a: nf.opt_or_default("opt_a", || 300u64)?,
                    opt_b: nf.opt_or_default("opt_b", || 400u64)?,
                })
            })?;
            let nested = f.merge_child("nested", nested_decoded);
            Ok::<_, ShapeError<Heap>>(SimDoc { req_id, opt_x, opt_y, nested })
        }),
    );

    // Oracle 1: Build exact expected `unknown` sub-map.
    let mut want_unknown = Map::new_in(heap());
    if !nested_extras.is_empty() {
        let mut sub = Map::new_in(heap());
        for (&k, &v) in &nested_extras {
            sub.insert(text(k), Value::Int(Int::from_u64(v)));
        }
        want_unknown.insert(text("nested"), Value::Map(sub));
    }
    for (&k, &v) in &top_extras {
        let val = if k == "sub_map" {
            Value::record(heap()).field("inner", &v).build()
        } else {
            Value::Int(Int::from_u64(v))
        };
        want_unknown.insert(text(k), val);
    }
    if decoded.unknown != want_unknown {
        with alloc = heap() {
            let mut got_keys = cap::Vec::new();
            got_keys.extend_from_iter(decoded.unknown.sorted().map(|(k, _)| k));
            let mut want_keys = cap::Vec::new();
            want_keys.extend_from_iter(want_unknown.sorted().map(|(k, _)| k));
            let mismatch = LossyBroken::UnknownMismatch {
                got_keys: format(heap(), format_args!("{got_keys:?}")),
                want_keys: format(heap(), format_args!("{want_keys:?}")),
            };
            got_keys.free();
            want_keys.free();
            return Err(Broken::Oracle(mismatch));
        }
    }

    // Oracle 2: Exact dotted paths in `defaulted`.
    let want_has_defaulted = with alloc = heap() {
        let mut want_defaulted = cap::Vec::new();
        for (state, path) in [
            (top_opt_x, "opt_x"),
            (top_opt_y, "opt_y"),
            (nested_opt_a, "nested.opt_a"),
            (nested_opt_b, "nested.opt_b"),
        ] {
            if state != 2 {
                want_defaulted.push(path);
            }
        }
        if !decoded.defaulted.iter().map(String::as_str).eq(want_defaulted.iter().copied()) {
            let mismatch = LossyBroken::DefaultedMismatch {
                got: format(heap(), format_args!("{:?}", decoded.defaulted)),
                want: format(heap(), format_args!("{want_defaulted:?}")),
            };
            want_defaulted.free();
            return Err(Broken::Oracle(mismatch));
        }
        let any = !want_defaulted.is_empty();
        want_defaulted.free();
        any
    };

    // Oracle 3: Helper flags.
    let want_has_unknown = !want_unknown.is_empty();
    if decoded.has_unknown() != want_has_unknown
        || decoded.has_defaulted() != want_has_defaulted
        || decoded.is_exact() != (!want_has_unknown && !want_has_defaulted)
    {
        return Err(Broken::Oracle(LossyBroken::FlagsMismatch));
    }

    // Oracle 4: Downgrade-safe re-serialization + non-overwrite check via `merge_unknown_into_planted`.
    let nested = Value::record(heap())
        .field("req_n", &(decoded.value.nested.req_n + 500))
        .field("opt_a", &decoded.value.nested.opt_a)
        .field("opt_b", &decoded.value.nested.opt_b)
        .build();
    let mut resaved = Value::record(heap())
        .field("req_id", &(decoded.value.req_id + 1000))
        .field("opt_x", &decoded.value.opt_x)
        .field("opt_y", &decoded.value.opt_y)
        .entry("nested", nested)
        .build_map();

    // Also include a colliding key in a synthetic unknown overlay to exercise non-overwrite.
    let mut overlay = decoded.unknown.copy_in(heap());
    overlay.insert(text("req_id"), Value::Int(Int::from_u64(0)));
    merge_unknown_into_planted(&mut resaved, &overlay, heap(), plant);

    if resaved.get("req_id").and_then(Value::as_u64) != Some(decoded.value.req_id + 1000) {
        return Err(Broken::Oracle(LossyBroken::MergeOverwroteCurrent {
            key: text("req_id"),
        }));
    }
    for (&k, &v) in &top_extras {
        let want_val = if k == "sub_map" {
            Value::record(heap()).field("inner", &v).build()
        } else {
            Value::Int(Int::from_u64(v))
        };
        if resaved.get(k) != Some(&want_val) {
            return Err(Broken::Oracle(LossyBroken::MergeLostUnknown { key: text(k) }));
        }
    }
    let resaved_nested = some(resaved.get("nested").and_then(Value::as_map));
    for (&k, &v) in &nested_extras {
        if resaved_nested.get(k) != Some(&Value::Int(Int::from_u64(v))) {
            return Err(Broken::Oracle(LossyBroken::MergeLostUnknown {
                key: format(heap(), format_args!("nested.{k}")),
            }));
        }
    }

    Ok(())
}

impl Plant<LossyBroken> for LossyPlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::DropUnknownFields, Self::DropDefaultedPath, Self::OverwriteOnMerge];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::DropUnknownFields => "DropUnknownFields",
            Self::DropDefaultedPath => "DropDefaultedPath",
            Self::OverwriteOnMerge => "OverwriteOnMerge",
        }
    }

    fn breaks(self) -> Expect<LossyBroken> {
        match self {
            Self::None => Expect::new("no invariant", |_| false),
            Self::DropUnknownFields => Expect::new("unknown fields", |e| matches!(e, LossyBroken::UnknownMismatch { .. })),
            Self::DropDefaultedPath => Expect::new("default paths", |e| matches!(e, LossyBroken::DefaultedMismatch { .. })),
            Self::OverwriteOnMerge => Expect::new("preserved fields", |e| matches!(e, LossyBroken::MergeOverwroteCurrent { .. })),
        }
    }
}

#[test]
fn lossy_decoding_accounts_for_every_extra_and_defaulted_field() {
    blaze_sim::check(Config::cases(500), |tape| lossy_agrees(tape, NoPlant));
}

#[test]
fn every_lossy_plant_is_caught_by_its_invariant() {
    controls(Config::cases(500), |tape, plant: LossyPlant| lossy_agrees(tape, plant));
}

#[test]
fn deep_merge_and_unknown_paths_run_without_recursion() {
    deep_case(|| {
        let depth = 4_000usize;
        let mut dst_val = Value::record(heap()).field("keep", &1).build();
        let mut src_val = Value::record(heap()).field("extra", &2).build();
        for _ in 0..depth {
            let mut d = Map::new_in(heap());
            d.insert(text("n"), dst_val);
            dst_val = Value::Map(d);
            let mut s = Map::new_in(heap());
            s.insert(text("n"), src_val);
            src_val = Value::Map(s);
        }
        let mut dst = some(dst_val.into_map());
        let src = some(src_val.into_map());

        let mut decoded = Decoded::exact((), heap());
        decoded.unknown = src.copy_in(heap());
        let paths = decoded.unknown_paths(heap());
        assert_eq!(paths.len(), 1);
        assert!(paths[0].as_str().ends_with(".extra"));

        merge_unknown_into(&mut dst, &src, heap());
        // Walk to the bottom iteratively to confirm both `keep` and `extra` survived.
        let mut cur = &dst;
        for _ in 0..depth {
            cur = some(cur.get("n").and_then(Value::as_map));
        }
        assert_eq!(cur.get("keep").and_then(Value::as_u64), Some(1));
        assert_eq!(cur.get("extra").and_then(Value::as_u64), Some(2));
    });
}
