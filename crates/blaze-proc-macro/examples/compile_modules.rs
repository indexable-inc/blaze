//! Load a module store on N workers ([`Runtime::load_all`]), then load it again with
//! a fresh runtime. Report each pass's time, size, slowest and median load.
//!
//! usage: compile_modules <module store> <workers>

#![forbid(unsafe_code)]

use std::{num::NonZeroUsize, path::Path, time::Instant};

use blaze_proc_macro::{
    host::Runtime,
    module::{NATIVE_MODULE_FILE, read_module_by_key},
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args_os().collect();
    let [_, store, workers] = &args[..] else {
        return Err("usage: compile_modules <module store> <workers>".into());
    };
    let workers = workers.to_str().ok_or("invalid worker count")?.parse::<NonZeroUsize>()?.get();
    let store = Path::new(store);
    let root = store.join("proc-macro/modules");
    let mut dirs = std::fs::read_dir(&root)?
        .map(|entry| entry.map(|it| it.path()))
        .collect::<std::io::Result<Vec<_>>>()?;
    dirs.sort();
    let mut modules = Vec::new();
    for dir in dirs {
        if dir.is_dir() && dir.join(NATIVE_MODULE_FILE).try_exists()? {
            let key = dir.file_name().and_then(|s| s.to_str()).ok_or("invalid module key")?;
            let name: String = key.chars().take(12).collect();
            let module = read_module_by_key(store, key.to_owned(), &name, "")?;
            // Verify each library before the timed passes, as on a warm store.
            drop(module.module_bytes()?);
            modules.push(module);
        }
    }
    let all: Vec<_> = modules.iter().collect();
    for pass in ["first", "second"] {
        let runtime = Runtime::new(blaze_own::Heap::process())?;
        let started = Instant::now();
        let loaded = runtime.load_all(&all, workers)?;
        let took = started.elapsed();
        let mut loads: Vec<f64> = Vec::new();
        let mut bytes = 0_u64;
        for (module, loaded) in all.iter().zip(&loaded) {
            match loaded {
                Ok(loaded) => {
                    bytes = bytes.checked_add(loaded.code_bytes).ok_or("module size overflow")?;
                    loads.push(loaded.load_time.as_secs_f64() * 1e3);
                }
                Err(e) => println!("{pass} pass: {} does not load: {e}", module.dir.display()),
            }
        }
        loads.sort_by(f64::total_cmp);
        println!(
            "{pass} pass: {} modules on {workers} workers in {:.1} ms; compiled {}; findings {}; loaded {} bytes; one load: median {:.2} ms, slowest {:.2} ms",
            all.len(),
            took.as_secs_f64() * 1e3,
            runtime.compiles(),
            runtime.take_findings().len(),
            bytes,
            loads.get(loads.len() / 2).copied().unwrap_or(0.0),
            loads.last().copied().unwrap_or(0.0),
        );
    }
    Ok(())
}
