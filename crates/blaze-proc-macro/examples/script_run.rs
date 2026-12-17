//! Runs one build script's module in the sandbox, twice: each run's outputs and reads (the
//! runner keeps nothing; equal lines twice show the run is a function of its inputs).
//!
//! `script_run <store> <script.bin> <package folder> <name> <version>`: the package folder is
//! served read-only at `/package` (a dependency, D96); the environment is `blaze_build_script::env`'s for a dev
//! check on aarch64-apple-darwin with no features.

#![forbid(unsafe_code)]

use std::{path::Path, sync::Arc, time::Instant};

use blaze_build_script::{
    env::{Given, PackageFacts},
    key::{CMode, RunLimits},
    probe::{Known, pinned_rows},
};
use blaze_own::Alloc;
use blaze_proc_macro::{
    script::ScriptRuntime,
    script_sandbox::{Script, dir_tree, owned_env},
};

const TARGET: &str = "aarch64-apple-darwin";

/// The toy's one try-compile: `rustc - --crate-type=lib` of `fn f() {}`.
const KNOWN: &[Known] = &[Known {
    probe: "toy: a function compiles",
    args: &["--crate-type=lib"],
    snippet: "fn f() {}",
    accepted: true,
    why: "an empty function item is Rust since 1.0",
    needs: &["core", "std"],
}];

fn main() -> bstd::entry::Exit {
    bstd::entry::run_with(bstd::entry::Os::process(), run_script_example)
}

fn run_script_example(cx: &bstd::cx::Cx, io: bstd::io::Io) -> Result<bstd::entry::Status, String> {
    let args: Vec<String> = std::env::args().collect();
    let [_, store, module, folder, name, version] = &args[..] else {
        eprintln!("usage: script_run <store> <script.bin> <package folder> <name> <version>");
        return Ok(bstd::entry::Status(2));
    };
    let frame = blaze_mem::Frame::with_reserve(1 << 36, blaze_mem::Tag::Usercode).map_err(|e| format!("entry frame: {e}"))?;
    let erased = blaze_own::Erased::new(&frame);
    let alloc: Alloc<'_> = erased.handle();
    let binary = std::fs::read(module).map_err(|e| format!("{module}: {e}"))?;
    let path = std::path::absolute(folder).map_err(|e| format!("{folder}: {e}"))?;
    let root = blaze_proc_macro::script_sandbox::RealRoot::resolve(&path).map_err(|e| format!("{folder}: {e:?}"))?;
    let package = PackageFacts { name, version, ..PackageFacts::default() };
    // The folder is a package's copy: it runs as a dependency, at `/package` (D96).
    let given = Given { package, seen: blaze_expand::seen::SeenRoot::Package, features: &[], target_cfg: &[], target: TARGET, host: TARGET, deps: &[] };
    let env = blaze_build_script::env(&given, alloc);
    let table = with alloc = alloc { Arc::new(pinned_rows(TARGET, KNOWN).to_vec()) };
    let script = Arc::new(Script {
        package: format!("{name} {version}"),
        tree: dir_tree(&root),
        root: blaze_proc_macro::script_sandbox::ScriptRoot::package(),
        env: owned_env(&env, alloc),
        target: TARGET.to_owned(),
        host: TARGET.to_owned(),
        c_mode: CMode::Deferred,
        limits: RunLimits::STANDARD,
        table,
        probes: None,
        c_probes: None,
        spawner: None,
        step: blaze_ids::ContentId::default(),
        spawn_setting: Arc::new(blaze_proc_macro::fact_pins::command_spawn_setting(TARGET, alloc).map_err(|e| e.to_string())?),
        deps: Arc::new(blaze_proc_macro::script_sandbox::dep_mount::DepViews::none()),
    });
    let fs_root = blaze_proc_macro::record::open_fs_root_from_io(cx, &io, "/").map_err(|e| e.to_string())?;
    let runtime = ScriptRuntime::new(Path::new(store), fs_root).map_err(|e| format!("the script runtime: {e}"))?;
    let started = Instant::now();
    let loaded = runtime.load(&script.package, &binary).map_err(|e| e.to_string())?;
    println!("load {:?} (staged now: {})", started.elapsed(), loaded.compiled);
    let mut status = bstd::entry::Status::OK;
    for pass in ["first", "second"] {
        let started = Instant::now();
        match runtime.run(&loaded, Arc::clone(&script), &env, alloc) {
            Ok(ran) => {
                let o = &ran.outputs;
                println!(
                    "{pass}: {:?}, fuel {}, peak memory {}, spawns {}, base {:02x?}",
                    started.elapsed(),
                    ran.fuel,
                    ran.peak_memory,
                    ran.spawns,
                    &ran.base.0[..6]
                );
                for (cfg, value) in o.cfgs.iter() {
                    println!("  cfg {}{}", cfg.as_str(), value.as_ref().map_or(String::new(), |v| format!("={v:?}")));
                }
                for (key, value) in o.env.iter() {
                    println!("  env {}={:?}", key.as_str(), value.as_str());
                }
                for file in o.files.iter() {
                    println!("  file {} ({} bytes)", file.name.as_str(), file.bytes.len());
                }
                for request in o.c_requests.iter() {
                    println!("  c request {:?} (OUT_DIR state {})", request.argv.as_str().replace('\0', " "), request.state);
                }
                for read in &ran.reads {
                    println!("  read {} {}", read.subject, if read.digest.is_some() { "found" } else { "absent" });
                }
            }
            Err(error) => {
                println!("{pass}: {error}");
                status = bstd::entry::Status::FAILED;
            }
        }
    }
    Ok(status)
}
