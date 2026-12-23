//! cargo's rustflags rule (rustflags.rs), on turso's own config: its `[build]` and
//! `[target.'cfg(target_vendor = "apple")']` tables both carry `--cfg=tokio_unstable`, and tokio
//! exports `runtime::RngSeed` only under that cfg.

use alloc::borrow::ToOwned;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use alloc::{format, vec};

use super::{CfgSpecError, Chosen, FlagsFrom, RustflagsConfig, RustflagsEnv, RustflagsError, Unit, cfg_spec, choose, target_variable};

const TRIPLE: &str = "aarch64-apple-darwin";
/// Part of what the pinned toolchain states for [`TRIPLE`].
const APPLE: [(&str, Option<&str>); 4] = [("unix", None), ("target_os", Some("macos")), ("target_vendor", Some("apple")), ("debug_assertions", None)];
const LINUX: [(&str, Option<&str>); 3] = [("unix", None), ("target_os", Some("linux")), ("target_env", Some("gnu"))];
/// No `--target` (blaze takes none): every unit gets the flags.
const LIB: Unit = Unit { target_given: false, host_unit: false };
const SCRIPT: Unit = Unit { target_given: false, host_unit: true };

fn chosen(files: &[&str], env: RustflagsEnv<'_>, atoms: &[(&str, Option<&str>)], unit: Unit) -> Result<(FlagsFrom, Vec<String>, Vec<String>, bool), String> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut config = RustflagsConfig::new(alloc);
    for (at, text) in files.iter().enumerate() {
        config.read(if at == 0 { ".cargo/config.toml" } else { ".cargo/more.toml" }, text).map_err(|e| e.to_string())?;
    }
    let Chosen { from, cfg, not_applied, settled } = choose(&config, env, TRIPLE, atoms, unit, alloc).map_err(|e| e.to_string())?;
    let cfg = cfg.iter().map(|(name, value)| match value {
        Some(value) => format!("{}=\"{}\"", name.as_str(), value.as_str()),
        None => name.as_str().to_owned(),
    });
    Ok((from, cfg.collect(), not_applied.iter().map(|flag| flag.as_str().to_owned()).collect(), settled))
}

const BUILD: &str = "[build]\nrustflags = [\"--cfg=tokio_unstable\"]\n";

#[test]
fn merged_lists_keep_argument_order_and_free_partial_values() -> Result<(), String> {
    let counting = blaze_own::testing::Counting::new(blaze_own::testing::heap().alloc());
    let erased = blaze_own::Erased::new(&counting);
    {
        let mut config = RustflagsConfig::new(erased.handle());
        config.read("a", "[build]\nrustflags='first'\n[target.t]\nrustflags=['a']").map_err(|e| e.to_string())?;
        config.read("b", "[build]\nrustflags='second'\n[target.t]\nrustflags=['b', 'c']").map_err(|e| e.to_string())?;
        assert!(matches!(config.read("c", "[target.t]\nrustflags='mixed'"), Err(RustflagsError::Mixed { .. })));
        assert!(matches!(config.read("d", "[target.t]\nrustflags=['partial', 1]"), Err(RustflagsError::NotFlags { .. })));
        let chosen = choose(&config, RustflagsEnv::default(), "t", &[], LIB, erased.handle()).map_err(|e| e.to_string())?;
        assert!(chosen.not_applied.iter().map(|flag| flag.as_str()).eq(["a", "b", "c"]));
    }
    counting.assert_empty();
    Ok(())
}

/// ORACLE: `[build] rustflags` reaches the unit's cfg. CONTROL (rule 23): the same file with
/// `--cfg=other` gives `other` and not `tokio_unstable`, so the atom is the flag's. TWIN, no
/// config: nothing.
#[test]
fn a_build_rustflags_cfg_is_a_unit_cfg() {
    assert_eq!(chosen(&[BUILD], RustflagsEnv::default(), &APPLE, LIB), Ok((FlagsFrom::Build, vec!["tokio_unstable".into()], vec![], true)));
    let other = "[build]\nrustflags = [\"--cfg=other\"]\n";
    assert_eq!(chosen(&[other], RustflagsEnv::default(), &APPLE, LIB).map(|c| c.1), Ok(vec!["other".into()]));
    assert_eq!(chosen(&[], RustflagsEnv::default(), &APPLE, LIB), Ok((FlagsFrom::Unset, vec![], vec![], true)));
}

/// The sources are mutually exclusive: a matching `target.'cfg(..)'` table with no `--cfg` is
/// the one source, and `[build]` is not read (TWIN: on Linux the apple table does not match, and
/// `[build]` is the source). Its other flags are named, not applied.
#[test]
fn a_matching_target_table_shadows_build() {
    let both = "[build]\nrustflags = [\"--cfg=tokio_unstable\"]\n[target.'cfg(target_vendor = \"apple\")']\nrustflags = [\"-C\", \"link-args=-Wl,-undefined,dynamic_lookup\"]\n";
    assert_eq!(
        chosen(&[both], RustflagsEnv::default(), &APPLE, LIB),
        Ok((FlagsFrom::Target, vec![], vec!["-C".into(), "link-args=-Wl,-undefined,dynamic_lookup".into()], true))
    );
    assert_eq!(chosen(&[both], RustflagsEnv::default(), &LINUX, LIB).map(|c| (c.0, c.1)), Ok((FlagsFrom::Build, vec!["tokio_unstable".into()])));
    let identical = "[target.'cfg(unix)']\nrustflags = [\"--cfg=tokio_unstable\"]\n";
    assert_eq!(chosen(&[BUILD, identical], RustflagsEnv::default(), &APPLE, LIB).map(|c| c.0), Ok(FlagsFrom::Target));
}

/// The environment comes first: `CARGO_ENCODED_RUSTFLAGS` over `RUSTFLAGS` over every file,
/// and `--cfg X` (two flags) reads as `--cfg=X`.
#[test]
fn the_environment_is_the_first_source() {
    let plain = RustflagsEnv { plain: Some(" --cfg tokio_unstable "), ..RustflagsEnv::default() };
    assert_eq!(chosen(&[], plain, &APPLE, LIB), Ok((FlagsFrom::Env, vec!["tokio_unstable".into()], vec![], true)));
    assert_eq!(chosen(&[BUILD], RustflagsEnv { plain: Some("--cfg=a"), ..RustflagsEnv::default() }, &APPLE, LIB).map(|c| c.1), Ok(vec!["a".into()]));
    let encoded = RustflagsEnv { encoded: Some("--cfg\x1ffeature=\"x\""), plain: Some("--cfg=a"), ..RustflagsEnv::default() };
    assert_eq!(chosen(&[BUILD], encoded, &APPLE, LIB), Ok((FlagsFrom::EncodedEnv, vec!["feature=\"x\"".into()], vec![], true)));
    // An empty encoded value is no flags, and still the one source.
    assert_eq!(chosen(&[BUILD], RustflagsEnv { encoded: Some(""), ..RustflagsEnv::default() }, &APPLE, LIB), Ok((FlagsFrom::EncodedEnv, vec![], vec![], true)));
}

/// Without `--target` a build script gets the flags too; with `--target` it gets none (the
/// TWIN), while a target unit of that build still does (the CONTROL).
#[test]
fn with_a_target_given_a_host_unit_gets_no_flags() {
    assert_eq!(chosen(&[BUILD], RustflagsEnv::default(), &APPLE, SCRIPT).map(|c| c.1), Ok(vec!["tokio_unstable".into()]));
    let script_of_target = Unit { target_given: true, host_unit: true };
    assert_eq!(chosen(&[BUILD], RustflagsEnv::default(), &APPLE, script_of_target), Ok((FlagsFrom::HostOfTarget, vec![], vec![], true)));
    let lib_of_target = Unit { target_given: true, host_unit: false };
    assert_eq!(chosen(&[BUILD], RustflagsEnv::default(), &APPLE, lib_of_target).map(|c| c.1), Ok(vec!["tokio_unstable".into()]));
}

/// cargo's second turn: a `cfg(..)` table matched by a `--cfg` the first turn's flags set
/// (rustc prints it in `--print cfg`) joins on the second, after the triple's table.
#[test]
fn a_cfg_table_matched_by_a_flag_joins_on_the_second_turn() {
    let text = "[target.aarch64-apple-darwin]\nrustflags = [\"--cfg=tokio_unstable\"]\n[target.'cfg(tokio_unstable)']\nrustflags = [\"--cfg=second\"]\n";
    assert_eq!(chosen(&[text], RustflagsEnv::default(), &APPLE, LIB), Ok((FlagsFrom::Target, vec!["tokio_unstable".into(), "second".into()], vec![], true)));
}

/// An included file is read first, the including one after: arrays join in that order, a
/// string replaces, a string over an array is refused by key.
#[test]
fn config_files_merge_as_cargo_merges_them() -> Result<(), RustflagsError<'static>> {
    let more = "[build]\nrustflags = [\"--cfg=b\"]\n";
    assert_eq!(chosen(&["[build]\nrustflags = [\"--cfg=a\"]\n", more], RustflagsEnv::default(), &APPLE, LIB).map(|c| c.1), Ok(vec!["a".into(), "b".into()]));
    assert_eq!(chosen(&["[build]\nrustflags = \"--cfg a\"\n", "[build]\nrustflags = \"--cfg b -C opt-level=1\"\n"], RustflagsEnv::default(), &APPLE, LIB).map(|c| (c.1, c.2)), Ok((vec!["b".into()], vec!["-C".into(), "opt-level=1".into()])));
    let mixed = chosen(&["[build]\nrustflags = \"--cfg a\"\n", more], RustflagsEnv::default(), &APPLE, LIB).expect_err("a string under an array");
    assert!(mixed.contains("build.rustflags"), "{mixed}");
    let alloc = blaze_own::testing::heap().alloc();
    let tempo = "include = [{ path = \"orb.toml\", optional = true }]\n[alias]\nx = \"run\"\n";
    let includes = RustflagsConfig::includes(".cargo/config.toml", tempo, alloc)?;
    assert_eq!(includes.iter().map(|i| (i.path.as_str(), i.optional)).collect::<Vec<_>>(), [("orb.toml", true)]);
    let file = ".cargo/config.toml";
    let paths = RustflagsConfig::includes(file, "include = './more//flags.toml'", alloc)?;
    assert_eq!(paths.iter().map(|i| i.path.as_str()).collect::<Vec<_>>(), ["more/flags.toml"]);
    for raw in ["", ".", "/root", "../flags", "a/../flags", "C:/flags", "a\\flags", "flags.toml/", "flags.toml/."] {
        let text = format!("include = '{raw}'");
        assert!(matches!(RustflagsConfig::includes(file, &text, alloc), Err(RustflagsError::Include { .. })), "{raw:?}");
    }
    Ok(())
}

#[test]
fn escaped_cfg_values_are_owned_by_the_unit() -> Result<(), RustflagsError<'static>> {
    let alloc = blaze_own::testing::heap().alloc();
    let config = RustflagsConfig::new(alloc);
    let env = RustflagsEnv { encoded: Some("--cfg\x1fkey=\"a\\\"b\\n\""), ..RustflagsEnv::default() };
    let chosen = choose(&config, env, TRIPLE, &APPLE, LIB, alloc)?;
    let [(name, value)] = chosen.cfg.as_slice() else { panic!("expected one cfg atom") };
    assert_eq!((name.as_str(), value.as_ref().map(|v| v.as_str())), ("key", Some("a\"b\n")));
    assert!(matches!(cfg_spec(r#"all(key="a\"b")"#, alloc), Err(CfgSpecError::NotOneAtom)));
    Ok(())
}

#[test]
fn escaped_cfg_values_allow_exactly_16_kib_of_decoded_text() -> Result<(), CfgSpecError> {
    use blaze_cond::ParseError;

    let alloc = blaze_own::testing::heap().alloc();
    let prefix = "x".repeat(16_383);
    let spec = format!(r#"key="{prefix}\n""#);
    let (_, value) = cfg_spec(&spec, alloc)?;
    assert_eq!(value.as_ref().map(|v| v.as_str()), Some(format!("{prefix}\n").as_str()));
    for len in [16_385, 20_000] {
        let over = format!(r#"key="{}\n""#, "x".repeat(len - 1));
        assert!(matches!(cfg_spec(&over, alloc), Err(CfgSpecError::Parse(ParseError::NeedsArena { .. }))));
    }
    Ok(())
}

/// The one `--cfg` parser reads `name` and `name="value"` by the cfg grammar; a predicate, two
/// names or a lone `--cfg` is refused naming the flags' source.
#[test]
fn a_cfg_spec_is_one_atom() -> Result<(), CfgSpecError> {
    let alloc = blaze_own::testing::heap().alloc();
    let (name, value) = cfg_spec("feature = \"x y\"", alloc)?;
    assert_eq!((name.as_str(), value.as_ref().map(|v| v.as_str())), ("feature", Some("x y")));
    assert!(matches!(cfg_spec("all(a)", alloc), Err(CfgSpecError::NotOneAtom)));
    assert!(matches!(cfg_spec("a b", alloc), Err(CfgSpecError::Parse(_))));
    let dangling = chosen(&["[build]\nrustflags = [\"--cfg\"]\n"], RustflagsEnv::default(), &APPLE, LIB).expect_err("a lone --cfg");
    assert!(dangling.contains("build.rustflags") && dangling.contains("no spec"), "{dangling}");
    let config = RustflagsConfig::new(alloc);
    let merged = RustflagsEnv { build: Some("--cfg x"), ..RustflagsEnv::default() };
    assert!(matches!(choose(&config, merged, TRIPLE, &APPLE, LIB, alloc), Err(RustflagsError::NotMerged { var: "CARGO_BUILD_RUSTFLAGS" })));
    assert_eq!(target_variable("aarch64-apple-darwin", alloc).as_str(), "CARGO_TARGET_AARCH64_APPLE_DARWIN_RUSTFLAGS");
    Ok(())
}

#[test]
fn string_sources_join_segments_and_leave_cfg_literals_for_the_cfg_parser() -> Result<(), String> {
    let plain = "'' \"\" pre'x y'\"z\"\tC:\\tools\\bin a\\ b\n--cfg key=\"one two\" --cfg=other=\"a\\\"b\" --cfg 'feature=\"x y\"'";
    let env = RustflagsEnv { plain: Some(plain), ..RustflagsEnv::default() };
    let (_, cfg, other, _) = chosen(&[], env, &APPLE, LIB)?;
    assert_eq!(cfg, ["key=\"one two\"", "other=\"a\"b\"", "feature=\"x y\""]);
    assert_eq!(other, ["", "", "prex yz", "C:\\tools\\bin", "a b"]);

    let text = "[build]\nrustflags = '--cfg=key=\"one two\" -L\"a b\"'\n";
    let (_, cfg, other, _) = chosen(&[text], RustflagsEnv::default(), &APPLE, LIB)?;
    assert_eq!(cfg, ["key=\"one two\""]);
    assert_eq!(other, ["-La b"]);
    Ok(())
}

#[test]
fn config_errors_keep_the_source_span_and_decoded_word_offset_separate() {
    let mut config = RustflagsConfig::new(blaze_own::testing::heap().alloc());
    let text = r#"[build]
rustflags = "\u0061b 'bad"
"#;
    assert!(matches!(
        config.read("config.toml", text),
        Err(RustflagsError::InvalidWord { at, offset: 3, key, .. })
            if text.find('"') == Some(at) && key.as_str() == "build.rustflags"
    ));
}

#[test]
fn malformed_string_flags_fail_but_delimited_arguments_are_literal() -> Result<(), String> {
    for plain in ["bad'", "bad\"", "bad\\", "bad\0arg", "--cfg key=\"bad\\", "--cfg ''"] {
        let env = RustflagsEnv { plain: Some(plain), ..RustflagsEnv::default() };
        assert!(chosen(&[], env, &APPLE, LIB).is_err(), "{plain:?}");
    }
    let encoded = "\x1fa b\x1f\x1f'\x1f\\\x1f";
    let env = RustflagsEnv { encoded: Some(encoded), plain: Some("bad'"), ..RustflagsEnv::default() };
    let (_, _, args, _) = chosen(&[], env, &APPLE, LIB)?;
    assert_eq!(args, ["", "a b", "", "'", "\\", ""]);
    for encoded in ["a\x1fb\0", "--cfg\x1f", "--cfg\x1f\x1fkey"] {
        let env = RustflagsEnv { encoded: Some(encoded), ..RustflagsEnv::default() };
        assert!(chosen(&[], env, &APPLE, LIB).is_err(), "{encoded:?}");
    }
    for text in ["[build]\nrustflags = '\"bad'\n", "[build]\nrustflags = [\"bad\\u0000\"]\n"] {
        assert!(chosen(&[text], RustflagsEnv::default(), &APPLE, LIB).is_err());
    }
    Ok(())
}
