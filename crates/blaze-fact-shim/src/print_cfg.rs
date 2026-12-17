//! Rustc cfg probes with or without a parent checker. Both answer
//! tables are covered by the native script key. The log must use a probe
//! subject so native_facts::reads_with_rpc witnesses the answering image.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use blaze_build_script::{
    fact_shim::{self, PROBES_FILE, REFUSED_CODE, RUSTC_PROBE_PREFIX, Reply, SHIM_NAME},
    guarded::{GuardedString, GuardedVec},
    key::{OWN_TARGET_ANSWERS, RUSTC_ANSWERS},
};
use blaze_own::Alloc;

use super::{MAX_FACT_FILE_BYTES, format_rustc_subject, read_file_capped, reply_digest};

pub(super) fn answer<'a>(
    folder: &Path, args: &[&str], requested: Option<&str>, alloc: Alloc<'a>,
) -> Reply<'a> {
    let result = (|| {
        let path = folder.join(PROBES_FILE);
        let bytes = read_file_capped(&path, MAX_FACT_FILE_BYTES, alloc)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        // Rows are opaque try-compile hashes and verdicts. Only the host is
        // attested here. Neither TARGET nor the unit's cfg can be recovered.
        let (host, rows) = (with alloc = alloc { fact_shim::decode_probes(bytes.as_slice()) })
            .map_err(|e| format!("{}: {e}", path.display()))?;
        let entries = rows.as_slice();
        for (left, right) in entries.iter().zip(entries.iter().skip(1)) {
            if left.key > right.key || (left.key == right.key && left.accepted != right.accepted) {
                return Err(format!("{}: unsorted or conflicting probe answers", path.display()));
            }
        }
        let mut env = GuardedVec::new_in(alloc);
        for (key, value) in std::env::vars_os() {
            if matches!(key.to_str(), Some("HOST" | "TARGET")) || key.as_encoded_bytes().starts_with(b"CARGO_CFG_") {
                let key = String::from_utf8(key.into_encoded_bytes())
                    .map_err(|cause| format!("non-UTF-8 cfg name: {}", cause.utf8_error()))?;
                let value = String::from_utf8(value.into_encoded_bytes())
                    .map_err(|cause| format!("{key} is not UTF-8: {}", cause.utf8_error()))?;
                env.push((key, value));
            }
        }
        project(args, requested, host, env.iter().map(|(k, v)| (k.as_str(), v.as_str())))
    })();
    reply(args, result, alloc)
}

fn reply<'a>(args: &[&str], result: Result<(String, String), String>, alloc: Alloc<'a>) -> Reply<'a> {
    match result {
        Ok((target, text)) => {
            let digest = reply_digest(0, text.as_bytes(), b"");
            let key = blaze_ids::Hasher::new("blaze static rustc cfg 1").part(target.as_bytes()).id(&digest).finish();
            let mut subject = GuardedString::new_in(alloc);
            blaze_own::format_into!(&mut subject, "{RUSTC_PROBE_PREFIX}{key:x}\n{digest:x}");
            Reply {
                answered: true, code: 0, subject, stdout: GuardedString::from_str_in(&text, alloc),
                stderr: GuardedString::new_in(alloc),
            }
        }
        Err(why) => {
            let subject = format_rustc_subject(args);
            let mut stderr = GuardedString::new_in(alloc);
            blaze_own::format_into!(&mut stderr, "{SHIM_NAME}: `{}` refused: {why}\n", subject.replace('\n', " "));
            Reply {
                answered: false, code: REFUSED_CODE, subject: GuardedString::from_str_in(&subject, alloc),
                stdout: GuardedString::new_in(alloc), stderr,
            }
        }
    }
}

// Only read the canonical, compiled-in pin format. Match whole target rows,
// require both complete arrays and panic, and reject unexpected escapes.
fn pinned(target: &str) -> Result<BTreeSet<String>, String> {
    if target.is_empty() || target.starts_with('-')
        || !target.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
    {
        return Err(format!("invalid rustc target {target:?}"));
    }
    let header = format!("\n  \"{target}\": {{\n");
    let mut rows = [RUSTC_ANSWERS, OWN_TARGET_ANSWERS].into_iter()
        .flat_map(|table| table.match_indices(header.as_str()).map(move |(pos, _)| table.get(pos..)));
    let invalid = || format!("malformed pinned cfg for {target}");
    let row = rows.next().ok_or_else(|| format!("no pinned cfg for {target}"))?.ok_or_else(invalid)?;
    if rows.next().is_some() {
        return Err(invalid());
    }
    let (row, _) = row.split_once("\n  }").ok_or_else(invalid)?;
    let (_, panic) = row.split_once("\n   \"panic\": \"").ok_or_else(invalid)?;
    let (panic, _) = panic.split_once("\",\n").ok_or_else(invalid)?;
    if !matches!(panic, "abort" | "unwind") {
        return Err(invalid());
    }
    let mut lines = BTreeSet::new();
    lines.insert(format!("panic=\"{panic}\""));
    for field in ["cfg", "nightly_cfg"] {
        let start = format!("\n   \"{field}\": [\n");
        let (_, list) = row.split_once(start.as_str()).ok_or_else(invalid)?;
        let (list, _) = list.split_once("\n   ],").ok_or_else(invalid)?;
        for line in list.split(",\n") {
            let atom = line.strip_prefix("    \"").and_then(|s| s.strip_suffix('"')).ok_or_else(invalid)?;
            let atom = atom.replace("\\\"", "\"");
            if atom.is_empty() || atom.contains(['\\', '\n']) {
                return Err(invalid());
            }
            lines.insert(atom);
        }
    }
    Ok(lines)
}

// Mirror script::answer_rustc_print and pinned_cfg_text. The shared argv
// classifier already consumes both spellings and rejects repeated targets.
fn project<'e>(
    args: &[&str], requested: Option<&str>, host: &str, env: impl Iterator<Item = (&'e str, &'e str)>,
) -> Result<(String, String), String> {
    if args.iter().filter(|arg| **arg == "--print" || arg.starts_with("--print=")).count() != 1 {
        return Err("multiple --print requests".to_owned());
    }
    if args.iter().any(|arg| {
        arg.starts_with("-C") || arg.starts_with("-Z") || arg.starts_with("--codegen")
            || matches!(*arg, "--test" | "--cfg") || arg.starts_with("--cfg=")
            || arg.strip_prefix('-').is_some_and(|flags| {
                flags.bytes().take_while(|b| matches!(*b, b'V' | b'v' | b'O' | b'g')).any(|b| b == b'O')
            })
    }) {
        return Err("unsupported cfg-changing rustc flags".to_owned());
    }
    // prepare() writes an empty host. Only an explicit --target or the
    // script's HOST can supply an identity in that case.
    let mut env_host = None;
    let mut served = None;
    let mut vars = BTreeMap::new();
    for (key, value) in env {
        if key == "HOST" {
            if value.is_empty() || env_host.replace(value).is_some() {
                return Err("empty or repeated HOST".to_owned());
            }
            if !host.is_empty() && value != host {
                return Err(format!("HOST={value:?} disagrees with probe host {host:?}"));
            }
        }
        if key == "TARGET" && (value.is_empty() || served.replace(value).is_some()) {
            return Err("empty or repeated TARGET".to_owned());
        }
        if let Some(raw) = key.strip_prefix("CARGO_CFG_") {
            if raw.is_empty() || raw == "_" || raw.as_bytes().first().is_some_and(u8::is_ascii_digit)
                || !raw.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
            {
                return Err(format!("invalid cfg name {key:?}"));
            }
            if value.chars().any(char::is_control) || (!value.is_empty() && value.split(',').any(str::is_empty)) {
                return Err(format!("invalid cfg value for {key}"));
            }
            if vars.insert(raw.to_ascii_lowercase(), value).is_some() {
                return Err(format!("repeated {key}"));
            }
        }
    }
    let native = env_host.or_else(|| (!host.is_empty()).then_some(host));
    let target = requested.or(native).ok_or_else(|| "missing rustc HOST".to_owned())?;
    if let Some(triple) = native {
        if triple != target && served != Some(triple) {
            pinned(triple)?;
        }
    }
    if served.is_none() && !vars.is_empty() {
        return Err("CARGO_CFG_* without TARGET".to_owned());
    }
    // Validate Cargo's facts even for a host or unrelated third-target query.
    // Only project overrides when rustc is printing that same unit's cfg.
    let unit = served.unwrap_or(target);
    let mut lines = pinned(unit)?;
    let mut overrides = BTreeMap::new();
    for (name, value) in vars {
        if matches!(name.as_str(), "target_arch" | "target_os" | "target_env" | "target_abi"
            | "target_pointer_width" | "target_endian" | "target_vendor" | "target_family" | "unix" | "windows")
            || name.starts_with("target_has_") || name == "target_thread_local"
        {
            let valid = if matches!(name.as_str(), "unix" | "windows") {
                value.is_empty() && lines.contains(&name)
            } else if name.starts_with("target_has_") || name == "target_thread_local" {
                (value.is_empty() && lines.contains(&name))
                    || value.split(',').all(|v| lines.contains(&format!("{name}={v:?}")))
            } else if name == "target_family" {
                value.split(',').all(|v| lines.contains(&format!("{name}={v:?}")))
            } else {
                lines.contains(&format!("{name}={value:?}"))
            };
            if !valid {
                return Err(format!("CARGO_CFG_{}={value:?} contradicts {unit}", name.to_ascii_uppercase()));
            }
        } else {
            if (name == "panic" && !matches!(value, "abort" | "unwind"))
                || (name == "target_feature" && !value.bytes().all(|b| {
                    b.is_ascii_alphanumeric() || matches!(b, b',' | b'.' | b'_' | b'-')
                }))
            {
                return Err(format!("invalid CARGO_CFG_{}={value:?}", name.to_ascii_uppercase()));
            }
            if target == unit {
                overrides.insert(name, value);
            }
        }
    }
    if target != unit {
        lines = pinned(target)?;
    }
    lines.retain(|line| !line.split_once('=').is_some_and(|(key, _)| overrides.contains_key(key)));
    for (name, values) in overrides {
        if values.is_empty() {
            if name != "target_feature" {
                lines.insert(name);
            }
        } else {
            for value in values.split(',') {
                lines.insert(format!("{name}={value:?}"));
            }
        }
    }
    let mut out = String::new();
    for line in lines {
        out.push_str(&line);
        out.push('\n');
    }
    Ok((target.to_owned(), out))
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_build_script::probe_ask::{self, Ask};
    use blaze_own::Heap;

    const HOST: &str = "aarch64-apple-darwin";
    const WASM: &str = "wasm32-wasip1";

    fn probe(args: &[&str], env: &[(&str, &str)]) -> Reply<'static> {
        let alloc = Heap::process().alloc();
        let result = match probe_ask::classify(args, alloc) {
            Ok(Ask::Print { what: "cfg", target }) => project(args, target, HOST, env.iter().copied()),
            Ok(Ask::Print { .. } | Ask::Version { .. } | Ask::Compile(_)) => panic!("expected cfg"),
            Err(_) => return fact_shim::ask("rustc", args, None, alloc),
        };
        reply(args, result, alloc)
    }

    #[test]
    fn empty_probe_host_never_defaults_to_the_cross_target() {
        let env = [("TARGET", WASM)];
        assert!(project(&["--print=cfg"], None, "", env.iter().copied()).is_err());
        let explicit = project(&["--print=cfg", "--target", WASM], Some(WASM), "", env.iter().copied());
        assert!(matches!(explicit, Ok((target, _)) if target == WASM));
        let env = [("TARGET", WASM), ("HOST", HOST)];
        let native = project(&["--print=cfg"], None, "", env.iter().copied());
        assert!(matches!(native, Ok((target, _)) if target == HOST));
    }

    #[test]
    fn crate_name_and_cross_target_use_the_same_pinned_receipt() {
        for (args, named_args) in [
            (["--print=cfg"].as_slice(), ["--print=cfg", "--crate-name", "foo"].as_slice()),
            (
                ["--target", WASM, "--print=cfg"].as_slice(),
                ["--target", WASM, "--print=cfg", "--crate-name", "foo"].as_slice(),
            ),
        ] {
            let plain = probe(args, &[]);
            let named = probe(named_args, &[]);
            assert!(plain.answered && named.answered);
            assert_eq!(plain.stdout.as_str(), named.stdout.as_str());
            assert_eq!(plain.subject.as_str(), named.subject.as_str());
        }
    }

    #[test]
    fn validate_the_unit_even_when_printing_another_target() {
        for env in [
            &[("HOST", HOST), ("HOST", HOST)][..],
            &[("TARGET", WASM), ("TARGET", HOST)],
            &[("TARGET", "../not-a-target")],
            &[("TARGET", "unsupported")],
            &[("CARGO_CFG_UNIX", "")],
            &[("TARGET", WASM), ("CARGO_CFG_TARGET_ARCH", "aarch64")],
            &[("TARGET", WASM), ("CARGO_CFG_TARGET_ARCH", "wasm32,wasm32")],
            &[("TARGET", WASM), ("CARGO_CFG_UNIX", "")],
            &[("TARGET", WASM), ("CARGO_CFG_1BAD", "")],
            &[("TARGET", WASM), ("CARGO_CFG_FEATURE", "a\nb")],
            &[("TARGET", WASM), ("CARGO_CFG_TARGET_FEATURE", "simd128,,atomics")],
            &[("TARGET", WASM), ("CARGO_CFG_PANIC", "invalid")],
            &[("TARGET", WASM), ("CARGO_CFG_TARGET_OS", "wasi"), ("CARGO_CFG_TARGET_OS", "wasi")],
        ] {
            let refused = probe(&["--print=cfg"], env);
            assert!(!refused.answered && refused.code == REFUSED_CODE, "{env:?}");
        }
        assert!(project(&["--target", WASM, "--print=cfg"], Some(WASM), "bad\nhost", [].into_iter()).is_err());
    }

    #[test]
    fn cross_cfg_defaults_to_host_and_only_overrides_the_served_target() {
        let env = [
            ("HOST", HOST), ("TARGET", WASM), ("CARGO_CFG_TARGET_ARCH", "wasm32"),
            ("CARGO_CFG_TARGET_FEATURE", "simd128,bulk-memory,simd128"), ("CARGO_CFG_CUSTOM", ""),
        ];
        let host = probe(&["--print=cfg"], &env);
        assert_eq!(host.stdout.as_str(), probe(&["--target", HOST, "--print", "cfg"], &env).stdout.as_str());
        assert!(host.stdout.as_str().contains("target_arch=\"aarch64\"\n"));
        assert!(!host.stdout.as_str().contains("simd128"));
        let wasm = probe(&["--target", WASM, "--print=cfg"], &env);
        let joined = probe(&["--print", "cfg", "--target=wasm32-wasip1"], &env);
        assert_eq!(wasm.subject.as_str(), joined.subject.as_str());
        assert_eq!(wasm.stdout.as_str(), joined.stdout.as_str());
        assert!(wasm.answered && wasm.code == 0 && wasm.stderr.as_str().is_empty());
        let text = wasm.stdout.as_str();
        let digest = reply_digest(0, text.as_bytes(), b"");
        assert!(wasm.subject.as_str().starts_with(RUSTC_PROBE_PREFIX));
        assert!(wasm.subject.as_str().ends_with(format!("\n{digest:x}").as_str()));
        assert!(text.ends_with('\n'));
        assert!(text.lines().zip(text.lines().skip(1)).all(|(a, b)| a < b));
        for atom in ["custom", "target_arch=\"wasm32\"", "target_os=\"wasi\"", "target_env=\"p1\"",
            "panic=\"abort\"", "target_feature=\"bulk-memory\"", "target_feature=\"simd128\""]
        {
            assert!(text.lines().any(|line| line == atom), "missing {atom}");
        }
        assert!(!text.contains("crt-static"));
        let other = probe(&["--target=x86_64-unknown-linux-gnu", "--print=cfg"], &env);
        assert!(other.stdout.as_str().contains("target_feature=\"sse2\"\n"));
        assert!(!other.stdout.as_str().contains("simd128"));
    }

    #[test]
    fn cfg_reads_both_pin_tables_and_empty_features_remove_defaults() {
        for table in [RUSTC_ANSWERS, OWN_TARGET_ANSWERS] {
            let mut count = 0;
            for target in table.lines().filter_map(|line| line.strip_prefix("  \"")?.strip_suffix("\": {")) {
                let lines = pinned(target).expect("complete pin row");
                assert!(lines.contains("fmt_debug=\"full\""));
                assert!(lines.iter().any(|line| line.starts_with("target_arch=")));
                count += 1;
            }
            assert!(count > 0);
        }
        let native = probe(&["--print", "cfg"], &[("TARGET", HOST), ("CARGO_CFG_TARGET_FEATURE", "")]);
        assert!(native.answered);
        assert!(!native.stdout.as_str().contains("target_feature"));
    }

    #[test]
    fn cfg_refusals_preserve_the_question_and_exit_code() {
        for args in [
            &["--target", "--print=cfg"][..], &["--print=cfg", "--target"], &["--target=", "--print=cfg"],
            &["--print=cfg", "--target=bogus"], &["--print=cfg", "--target", WASM, "--target", HOST],
            &["--print=cfg", "--print", "cfg"], &["--print=cfg", "-gO"], &["--print=cfg", "--test"],
            &["--cfg=foo", "--print=cfg"], &["--print=cfg", "-Ctarget-feature=+atomics"],
        ] {
            let refused = probe(args, &[]);
            assert!(!refused.answered && refused.code == REFUSED_CODE, "{args:?}");
            assert_eq!(refused.subject.as_str(), format_rustc_subject(args).as_str());
            assert!(refused.stdout.as_str().is_empty() && !refused.stderr.as_str().is_empty());
        }
        for pair in [("HOST", WASM), ("CARGO_CFG_TARGET_OS", "macos"), ("CARGO_CFG_BAD-NAME", "")] {
            let refused = probe(&["--target", WASM, "--print=cfg"], &[("TARGET", WASM), pair]);
            assert!(!refused.answered && refused.code == REFUSED_CODE);
        }
    }
}
