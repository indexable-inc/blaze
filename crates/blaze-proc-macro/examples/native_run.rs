//! D69: one native build script run confined, twice, from two different folders; the two
//! outputs records must be equal bytes (rule 25).
//!
//! `native_run <script binary> <package A> <out A> <package B> <out B> <shelf> <sdk> <name> <version> [links]`:
//! each package folder is a copy of the package (made by the caller), each out folder empty;
//! `<shelf>` the unpacked pin (`<home>/.blaze/toolchain/clang/<sha256>`), `<sdk>` the macOS
//! SDK folder resolved once outside. Prints the key, what the record holds, the headers read,
//! the wall time, and whether the two records are equal.

#![forbid(unsafe_code)]

use std::time::Duration;

use blaze_build_script::{
    env::{Given, PackageFacts},
    host_tools,
    key::{CMode, HostToolKey, KeyInputs, RunLimits, RunnerKey, base},
    probe::Table,
    toolchain::{CInputs, Shelf},
};
use blaze_build_script::guarded::GuardedVec;
use blaze_own::Alloc;
use blaze_proc_macro::{
    native_script::{NativeScript, run_script},
    record::subdir_for_abs,
};
use bstd::{mem::Bytes, mem::TASK_FRAME, path::Path as BPath};

const TARGET: &str = "aarch64-apple-darwin";

/// A file's bytes through the effect layer.
fn read(fs_root: &bstd::fs::Dir<bstd::fs::ReadWrite>, folder: &str, name: &str) -> Result<std::vec::Vec<u8>, String> {
    let io = fs_root.world();
    let root = subdir_for_abs(fs_root, folder).map_err(|e| format!("{folder}: {e}"))?;
    let cx = io.cx(Duration::from_secs(60), TASK_FRAME).map_err(|_| format!("{folder}: the world stopped"))?;
    let mut bytes = Bytes::new_in(cx.frame(), "native_run's input");
    let path = BPath::new(name).map_err(|_| format!("{name}: expected a relative path"))?;
    root.read_all(&cx, &path, &mut bytes).map_err(|e| format!("{folder}/{name}: {e}"))?;
    Ok(bytes.as_slice().to_vec())
}

fn main() -> bstd::entry::Exit {
    bstd::entry::run_with(bstd::entry::Os::process(), run_native)
}

fn run_native(cx: &bstd::cx::Cx, io: bstd::io::Io) -> Result<bstd::entry::Status, String> {
    let args: std::vec::Vec<std::string::String> = std::env::args().collect();
    let [_, script, pkg_a, out_a, pkg_b, out_b, shelf, sdk, name, version, rest @ ..] = args.as_slice() else {
        eprintln!("usage: native_run <script> <package A> <out A> <package B> <out B> <shelf> <sdk> <name> <version> [links]");
        return Ok(bstd::entry::Status(2));
    };
    if rest.len() > 1 || ![script, pkg_a, out_a, pkg_b, out_b, shelf, sdk].iter().all(|path| path.starts_with('/')) {
        return Err("expected absolute paths and at most one links argument".into());
    }
    let fs_root = blaze_proc_macro::record::open_fs_root_from_io(cx, &io, "/").map_err(|e| e.to_string())?;
    let frame = blaze_mem::Frame::with_reserve(1 << 36, blaze_mem::Tag::Usercode).map_err(|e| format!("entry frame: {e}"))?;
    let erased = blaze_own::Erased::new(&frame);
    let alloc: Alloc<'_> = erased.handle();
    let settings = String::from_utf8(read(&fs_root, sdk, "SDKSettings.json")?).map_err(|e| format!("SDKSettings.json: {e}"))?;
    let sdk_version = blaze_proc_macro::native_unit::sdk_version(&settings).ok_or("SDKSettings.json: missing Version")?;
    let sysroot_key = format!("macos-sdk {sdk_version}");
    let (script_dir, script_name) = script.rsplit_once('/').ok_or("expected an absolute script path")?;
    let module = blaze_sha256::digest(&read(&fs_root, if script_dir.is_empty() { "/" } else { script_dir }, script_name)?);
    let digest = shelf.trim_end_matches('/').rsplit('/').next().ok_or("missing shelf name")?;
    let compiler: [u8; 32] = blaze_hex::decode_array(digest.as_bytes()).map_err(|_| format!("{shelf}: expected a SHA-256 folder name"))?;
    let links = rest.first().map(std::string::String::as_str);
    let package = PackageFacts { name, version, links, ..PackageFacts::default() };
    // The target's cfg as the pinned nightly states it for aarch64-apple-darwin (the real path
    // takes it from the world: script_unit.rs's `serves.cfg`); `CARGO_CFG_*` comes from it.
    let pairs: [(&str, Option<&str>); 13] = [
        ("debug_assertions", None),
        ("panic", Some("unwind")),
        ("target_abi", Some("")),
        ("target_arch", Some("aarch64")),
        ("target_endian", Some("little")),
        ("target_env", Some("")),
        ("target_family", Some("unix")),
        ("target_feature", Some("neon")),
        ("target_os", Some("macos")),
        ("target_pointer_width", Some("64")),
        ("target_has_atomic", Some("64")),
        ("target_vendor", Some("apple")),
        ("unix", None),
    ];
    let cfg: std::vec::Vec<blaze_unit_graph::CfgAtom<'_>> = pairs
        .iter()
        .map(|(n, v)| match v {
            Some(v) => blaze_unit_graph::CfgAtom::pair(n, v, alloc),
            None => blaze_unit_graph::CfgAtom::flag(n, alloc),
        })
        .collect();
    // The script's features: `BLAZE_FEATURES` (comma-separated, as the unit has them: tempo's
    // zstd-sys has more than `[]`), else none. An example's input, not the real path's: there
    // the unit's own features are given (script_unit's `native_outputs`).
    let features_text = match std::env::var("BLAZE_FEATURES") {
        Ok(features) => features,
        Err(std::env::VarError::NotPresent) => String::new(),
        Err(error) => return Err(format!("BLAZE_FEATURES: {error}")),
    };
    let mut feature_list: std::vec::Vec<&str> = features_text.split(',').filter(|f| !f.is_empty()).collect();
    feature_list.sort_unstable();
    feature_list.dedup();
    let features: std::vec::Vec<blaze_unit_graph::Text<'_>> = feature_list.iter().map(|f| blaze_unit_graph::Text::from_str_in(f, alloc)).collect();
    let given = Given { package, seen: blaze_expand::seen::SeenRoot::Package, features: &features, target_cfg: &cfg, target: TARGET, host: TARGET, deps: &[] };
    let env = blaze_build_script::env(&given, alloc);
    // D71: the host tools the pin table grants this package (sha3-asm: perl), each by its
    // binary's digest in the key.
    let table_tools = host_tools::host_tools(blaze_pins::CLANG_JSON, TARGET, alloc).map_err(|e| e.to_string())?;
    let tools = host_tools::granted(&table_tools, name, alloc);
    // Each tool under its name, then each program it starts under `<tool>+<path>`, as
    // native_unit keys them.
    // nm-row: each at its real path, a shelf row's under the shelf.
    let names: std::vec::Vec<(std::string::String, std::string::String, &host_tools::HostTool<'_>)> = tools
        .iter()
        .flat_map(|tool| {
            tool.programs_in(shelf, alloc).into_iter().enumerate().map(move |(at, p)| {
                let p = p.as_str().to_owned();
                (if at == 0 { tool.name.to_owned() } else { format!("{}+{p}", tool.name) }, p, tool)
            })
        })
        .collect();
    let tool_keys: std::vec::Vec<HostToolKey<'_>> = names
        .iter()
        .map(|(name, program, tool)| {
            let (dir, file) = program.rsplit_once('/').ok_or("expected an absolute tool path")?;
            let digest = blaze_sha256::digest(&read(&fs_root, if dir.is_empty() { "/" } else { dir }, file)?);
            Ok(HostToolKey::of(tool, name.as_str(), digest))
        })
        .collect::<Result<_, String>>()?;
    let inputs = KeyInputs {
        module,
        env: &env,
        answers: Table::EMPTY.id(),
        c_mode: CMode::Built,
        limits: RunLimits::STANDARD,
        runner: RunnerKey::Native { compiler, target: TARGET, sysroot: &sysroot_key, host_tools: &tool_keys },
    };
    let mut scratch = GuardedVec::new_in(alloc);
    let key = base(&inputs, &mut scratch);
    println!("key {} (native, {TARGET}, {sysroot_key}, compiler {}, features {feature_list:?})", blaze_hex::Hex(&key.0), blaze_hex::Hex(&compiler));
    for tool in tool_keys.iter() {
        println!("host tool {} granted (D71), binary sha256 {}; the record is marked {}", tool.name, blaze_hex::Hex(&tool.digest), host_tools::MARK);
    }

    let mut records = GuardedVec::with_capacity_in(2, alloc);
    for (pass, package_dir, out_dir) in [("A", pkg_a, out_a), ("B", pkg_b, out_b)] {
        let c = CInputs {
            shelf: Shelf { dir: shelf, clang_major: blaze_build_script::toolchain::clang_major(blaze_pins::CLANG_JSON).map_err(|e| e.to_string())? },
            sysroot_kind: blaze_build_script::toolchain::Sysroot::MacosSdk,
            sysroot: sdk,
            sysroot_extra_reads: &[],
            linux_clang_cfg: None,
            out_dir,
            package: package_dir,
            seen: blaze_expand::seen::SeenRoot::Package,
            macos_min: "11.0",
        };
        // sha3-asm asks no fact (no sw_vers, no pkg-config): no fact shim (N7).
        // The file area beside the out folder (the real path's is `<store>/build-script/files`):
        // the run's files are renamed there by digest, so it is on their volume.
        let area = format!("{}/files", out_dir.trim_end_matches('/').rsplit_once('/').ok_or("expected an absolute output folder")?.0);
        std::fs::create_dir_all(&area).map_err(|e| format!("{area}: {e}"))?;
        // An example's run: no record is kept, so any key names its trees.
        let script = NativeScript { key: blaze_ids::ContentId([7; 32]), program: script, c, env: &env, reads: &[], shown: &[], host_tools: &tools, facts: None, jobs: None, confined: None, limits: RunLimits::STANDARD, deadline: Duration::from_secs(600), files: &area, fs_root: &fs_root };
        let ran = match run_script(&script, alloc) {
            Ok(ran) => ran,
            Err(error) => {
                // Standard output: the runner keeps standard error for its timing.
                println!("run {pass}: {error}");
                return Ok(bstd::entry::Status::FAILED);
            }
        };
        let o = &ran.outputs;
        println!(
            "run {pass}: ran confined in {:.2?}: link-libs {:?}, link-search {:?}, cfgs {}, env {}, rerun notes {}, warnings {:?}",
            ran.wall,
            o.link_libs.iter().map(|l| l.as_str()).collect::<std::vec::Vec<_>>(),
            o.link_search.iter().map(|(_, p)| p.as_str()).collect::<std::vec::Vec<_>>(),
            o.cfgs.len(),
            o.env.len(),
            o.notes.len(),
            o.warnings.iter().map(|w| w.as_str()).collect::<std::vec::Vec<_>>(),
        );
        for file in o.files.iter() {
            println!("run {pass}:   out file {} {} bytes", file.name.as_str(), file.bytes.len());
        }
        for file in o.stored.iter() {
            println!("run {pass}:   stored file {} {} bytes {:?} sha256 {}", file.name.as_str(), file.len, file.mode, blaze_hex::Hex(&file.sha256));
        }
        println!(
            "run {pass}: sysroot headers read {} digest {}; reads outside the grant's folders {}",
            ran.headers_read,
            blaze_hex::Hex(&ran.headers.0),
            ran.other_reads
        );
        let mut encoded = GuardedVec::new_in(alloc);
        o.encode_into(&mut encoded);
        println!("run {pass}: record {} bytes, sha256 {}", encoded.len(), blaze_hex::Hex(&blaze_sha256::digest(&encoded)));
        records.push(encoded);
    }
    let equal = records[0] == records[1];
    println!("two runs from two folders: records {}", if equal { "byte-equal" } else { "DIFFER" });
    Ok(if equal { bstd::entry::Status::OK } else { bstd::entry::Status::FAILED })
}
