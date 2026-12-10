//! Rung-one executable: parse real leaf sources and run their scalar functions through AIR.
//!
//! Run with `timeout 30s blaze run -p blaze-air --bin blaze-two-ir`.
//! Parses both leaf trees and evaluates the supported scalar function.
//! Resolve the checkout from the runtime directory: Blaze remaps compile-time manifest paths
//! to `/workspace`, so `CARGO_MANIFEST_DIR` cannot locate host source files.

#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::host_glue]

use std::path::Path;

use blaze_air::{AirFunc, AirToSink, StageB, compile};
use blaze_air::opt::StageBPassToggles;
#[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
use blaze_air::native::DirectAArch64Sink;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
use blaze_air::native_host::NativeFunction;
use blaze_own::{Alloc, DropWith, Heap, LinearGuard};
use blaze_zir::{ItemKind, ZirFile, ZirInst, ZirTag};

#[path = "blaze_two_ir/corpus.rs"]
mod corpus;

use corpus::{StreamSummary, check_zir, sources, trivia_insert_at};

struct Leaf {
    name: &'static str,
    file: &'static str,
    function: &'static str,
    arguments: &'static [i64],
    reference: fn(i64) -> i64,
}

const LEAVES: &[Leaf] = &[
    Leaf {
        name: "blaze-ids",
        file: "src/bits.rs",
        function: "below",
        arguments: &[0, 1, 7, 31, 32, 62, 63, 64, 128],
        // Sum the individual bits instead of repeating the function's shift/subtract formula.
        reference: |bit| (0..bit.rem_euclid(64)).map(|position| 1_i64 << position).sum(),
    },
    Leaf {
        name: "blaze-int",
        file: "src/lib.rs",
        function: "idx",
        arguments: &[],
        reference: |id| id,
    },
];

fn check_body_edit(path: &Path, text: &str, file: &ZirFile) -> Result<(), String> using alloc: Alloc<'_> {
    let decoded = file.view();
    let mut edited = String::from(text);
    let body = (0..file.item_count())
        .filter(|&item| {
            let body = file.item_body_range[item];
            file.item_kind[item] == ItemKind::Fn as u8
                && !body.is_empty()
                && file.tags[body.start as usize] == ZirTag::Block as u8
        })
        .min_by_key(|&item| (decoded.item_exports_body(item), file.item_parent[item] != blaze_zir::NONE));
    if let Some(item) = body {
        let span = decoded.file_span(ZirInst(file.item_body_range[item].start));
        // Change exactly one function body.
        let end = (span.hi as usize).checked_sub(1)
            .ok_or_else(|| format!("{}: empty function body span", path.display()))?;
        if text.as_bytes().get(end) != Some(&b'}') {
            return Err(format!("{}: invalid function body span", path.display()));
        }
        edited.insert_str(end, "\n;\n");
    }
    edited.insert_str(trivia_insert_at(text, file), "\n// Rung 1 source shift\n\n");
    let shifted = LinearGuard::new(
        ZirFile::parse(&edited)
            .map_err(|why| format!("{}: parse edited source: {why:?}", path.display()))?,
        |file: ZirFile| file.drop_with(alloc),
    );
    if shifted.item_count() != file.item_count() {
        return Err(format!("{}: item count changed after body edit", path.display()));
    }
    let edit_token = body.map(|item| file.item_tokens[item].end - 1);
    for item in 0..file.item_count() {
        // A nested function's edit also changes its containing items' token ranges.
        let tokens = file.item_tokens[item];
        let signature = file.item_sig_tokens[item];
        let edited_sig = edit_token.is_some_and(|at| (signature.start..signature.end).contains(&at));
        let edited_body = edit_token.is_some_and(|at| (signature.end..tokens.end).contains(&at));
        let sig_changed = shifted.item_sig_hash[item] != decoded.item_sig_hash[item];
        let body_changed = shifted.item_body_hash[item] != decoded.item_body_hash[item];
        if sig_changed != (edited_sig || (edited_body && decoded.item_exports_body(item)))
            || body_changed != edited_body
        {
            return Err(format!(
                "{}: unexpected signature or body digest after editing item {}",
                path.display(),
                decoded.item_name_text(item),
            ));
        }
    }
    Ok(())
}

fn smoke(
    root: &Path, leaf: &Leaf, requested: Option<&Path>, pass_toggles: Option<StageBPassToggles>,
) -> Result<bool, String>
    using alloc: Alloc<'_>
{
    let directory = root.join("crates").join(leaf.name);
    if leaf.name == "blaze-int" && !directory.exists() {
        return Ok(false);
    }
    let target = directory.join(leaf.file);
    let mut files = Vec::new();
    sources(&directory, &mut |path| files.push(path)).map_err(|why| why.to_string())?;
    files.sort();
    if files.is_empty() {
        return Err(format!("{} has no real Rust sources", leaf.name));
    }
    let mut items = 0;
    let mut evaluated = 0;
    let mut lowered = 0;
    let mut streamed = 0usize;
    let mut found_requested = false;
    for path in &files {
        let text = std::fs::read_to_string(path)
            .map_err(|why| format!("read {}: {why}", path.display()))?;
        // A parse error in any source, including tests and nested modules, fails the smoke.
        let file = LinearGuard::new(
            ZirFile::parse(&text).map_err(|why| format!("parse {}: {why:?}", path.display()))?,
            |file: ZirFile| file.drop_with(alloc),
        );
        check_zir(path, &text, &file)?;
        check_body_edit(path, &text, &file)?;
        if requested == Some(path.as_path()) {
            println!("{}: parsed requested source ({} items)", path.display(), file.item_count());
            found_requested = true;
        }
        items += file.item_count();
        for item in 0..file.item_count() {
            if file.item_kind[item] != ItemKind::Fn as u8 {
                continue;
            }
            let name = file.item_name_text(item);
            let reference = path == &target && name == leaf.function && !leaf.arguments.is_empty();
            // The scalar subset is admitted by the same compiler used by the DST.
            let stage_a = match compile(&file, item) {
                Ok(stage) => stage,
                Err(why) if !reference => {
                    why.drop_with(alloc);
                    continue;
                }
                Err(why) => {
                    return Err(why.describe(alloc, |why| {
                        format!("{}::{name}: compile: {why}", path.display())
                    }));
                }
            };
            let identity = stage_a.buffer_identity();
            let stage_b = LinearGuard::new(
                stage_a.lower().map_err(|why| {
                    why.describe(alloc, |why| format!("{}::{name}: lower: {why}", path.display()))
                })?,
                |air: AirFunc<StageB>| air.drop_with(alloc),
            );
            if identity != stage_b.buffer_identity() {
                return Err(format!("{}::{name}: Stage A to B moved the buffer", path.display()));
            }
            let proof = stage_b.verify().map_err(|why| {
                why.describe(alloc, |why| format!("{}::{name}: verify: {why}", path.display()))
            })?;
            let bytes = proof.to_record(blaze_format::Own(alloc));
            let reopened = LinearGuard::new(
                AirFunc::<StageB>::read_record(&bytes).map_err(|why| {
                    let message = format!("{}::{name}: {why}", path.display());
                    why.drop_with(alloc);
                    message
                })?,
                |air: AirFunc<StageB>| air.drop_with(alloc),
            );
            let proof = reopened.verify().map_err(|why| {
                why.describe(alloc, |why| {
                    format!("{}::{name}: verify reopened AIR: {why}", path.display())
                })
            })?;
            let mut stream = StreamSummary::default();
            AirToSink::emit(&proof, &mut stream)
                .map_err(|why| format!("{}::{name}: stream AIR: {why}", path.display()))?;
            streamed += stream.instructions as usize;
            if proof.to_record(blaze_format::Own(alloc)).as_slice() != bytes.as_slice() {
                return Err(format!("{}::{name}: BZAIR01 changed after reopening", path.display()));
            }
            lowered += 1;
            if !reference {
                continue;
            }
            if let Some(toggles) = pass_toggles {
                let (optimized, _) = blaze_air::sink_bridge::optimize_stage_b_with_toggles(
                    &proof, blaze_tier::Arch::Arm64, toggles, alloc,
                ).map_err(|why| format!("{}::{name}: optimize Stage B: {why}", leaf.name))?;
                optimized.drop_helpers_with(alloc);
            }
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            let native = {
                let native = NativeFunction::new(&proof, alloc)
                    .map_err(|why| format!("{}::{name}: native: {why}", leaf.name))?;
                assert_eq!(native.stats().lir_op_allocs, 0);
                native
            };
            #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
            {
                let native = DirectAArch64Sink::emit(&proof, alloc)
                    .map_err(|why| format!("{}::{name}: native emission: {why}", leaf.name))?;
                assert_eq!(native.stats.lir_op_allocs, 0);
            }
            for &argument in leaf.arguments {
                let actual = LinearGuard::new(
                    proof.evaluate(&[argument]).map_err(|why| {
                        why.describe(alloc, |why| format!("{}::{name}({argument}): {why}", leaf.name))
                    })?,
                    |outcome: blaze_air::Outcome| outcome.drop_with(alloc),
                );
                let expected = (leaf.reference)(argument);
                if actual.value != expected || !actual.drops.is_empty() {
                    return Err(format!(
                        "{}::{name}({argument}): value {}, drops {:?}, expected {expected} and no drops",
                        leaf.name, actual.value, actual.drops.as_slice(),
                    ));
                }
                #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
                {
                    let value = native.call(&[argument])
                        .map_err(|why| format!("{}::{name}({argument}): native: {why}", leaf.name))?;
                    if value != actual.value || value != expected {
                        return Err(format!("{}::{name}({argument}): native {value}, AIR {}, reference {expected}",
                            leaf.name, actual.value));
                    }
                }
                evaluated += 1;
            }
        }
    }
    println!(
        "{}: checked BZZIR01 and signature invariance for {} sources; lowered {lowered} eligible functions and streamed {streamed} instructions",
        leaf.name,
        files.len(),
    );
    if evaluated != leaf.arguments.len() {
        return Err(format!(
            "{}: eligible function {} was not evaluated",
            leaf.name, leaf.function
        ));
    }
    if leaf.arguments.is_empty() {
        println!("{}: parsed {} real source files, {} items", leaf.name, files.len(), items);
        return Ok(found_requested);
    }
    println!(
        "{}: parsed {} real source files, {} items; lowered and verified {} in place; {} reference evaluations passed",
        leaf.name,
        files.len(),
        items,
        leaf.function,
        evaluated,
    );
    Ok(found_requested)
}

fn main() -> Result<(), String> {
    let heap = Heap::process();
    let alloc = heap.alloc();
    let cwd = std::env::current_dir().map_err(|why| format!("read current directory: {why}"))?;
    let root = cwd
        .ancestors()
        .find(|path| path.join("crates/blaze-air/Cargo.toml").is_file())
        .ok_or_else(|| format!("locate workspace above {}", cwd.display()))?;
    let mut args = std::env::args_os().skip(1);
    let mut requested = None;
    let mut verify_each_pass: Option<&str> = None;
    let mut opt_disable: Option<String> = None;
    while let Some(arg) = args.next() {
        if arg == "--corpus" || arg == "--rung3" {
            if requested.is_some() || verify_each_pass.is_some() || opt_disable.is_some() || args.next().is_some() {
                return Err(format!("expected no arguments alongside {}", arg.to_string_lossy()));
            }
            let names = if arg == "--rung3" {
                corpus::RUNG3_CRATES
            } else {
                &["blaze-cas", "blaze-std", "blaze-core"]
            };
            let result = corpus::verify(root, names, heap);
            let counts = match &result {
                Ok(counts) => counts,
                Err(why) => &why.counts,
            };
            for corpus::CrateCounts {
                name,
                files,
                verified_files,
                items,
                functions,
                lowered,
                native_emitted,
                rejected,
            } in counts
            {
                println!(
                    "{name} files={files} verified_files={verified_files} items={items} functions={functions} lowered={lowered} native_emitted={native_emitted} rejected={rejected}",
                );
            }
            return result.map(|_| ()).map_err(|why| why.message);
        }
        if arg == "--verify-each-pass" {
            verify_each_pass = Some("1");
            continue;
        }
        if let Some(list) = arg.to_str().and_then(|s| s.strip_prefix("--opt-disable=")) {
            opt_disable = Some(list.to_owned());
            continue;
        }
        if requested.is_some() {
            return Err("expected at most one source file".to_owned());
        }
        requested = Some(
            root.join(arg).canonicalize().map_err(|why| format!("locate requested source: {why}"))?,
        );
    }
    let pass_toggles = (verify_each_pass.is_some() || opt_disable.is_some()).then(|| {
        StageBPassToggles::from_env_values(verify_each_pass, opt_disable.as_deref())
    });
    let mut found = false;
    for leaf in LEAVES {
        found |= with alloc = alloc { smoke(root, leaf, requested.as_deref(), pass_toggles) }?;
    }
    if let Some(path) = requested {
        if !found {
            return Err(format!("{} is outside the Rung 1 leaf sources", path.display()));
        }
    }
    Ok(())
}
