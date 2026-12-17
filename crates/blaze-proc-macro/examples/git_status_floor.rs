//! The cost of recomputing a `git status` fact against its floor, on a real checkout.
//!
//! `git_status_floor <checkout> <folder>`: five rounds each, median printed, of
//! (1) the floor: one read of `.git/index` and one `lstat` per entry, in a plain loop;
//! (2) the floor with git's own leading-folder check: (1) plus one `lstat` per distinct folder;
//! (3) `answer_now` of `status --porcelain` and of `status --porcelain --untracked-files=no` in
//!     `<folder>`, as a repeat command recomputes them (D54).
//! Reads only; runs nothing.

#![forbid(unsafe_code)]

use std::{path::PathBuf, time::{Duration, Instant}};

use blaze_build_script::git;
use blaze_own::Alloc;
use blaze_proc_macro::script_sandbox::{answer_now, Tree};

const ROUNDS: usize = 5;

fn median(mut times: [Duration; ROUNDS]) -> Duration {
    times.sort();
    times[times.len() / 2]
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args_os().collect();
    let [_, checkout, folder] = &args[..] else {
        eprintln!("usage: git_status_floor <checkout> <folder>");
        std::process::exit(2);
    };
    let folder = folder.to_str().ok_or("git folder must be UTF-8")?;
    // An entry that takes no grant yet (a plain `fn main`): the run's memory is one frame
    // taken from the OS here and handed down.
    let frame = blaze_mem::Frame::with_reserve(usize::try_from(1_u64 << 34)?, blaze_mem::Tag::Other)?;
    let erased = blaze_own::Erased::new(&frame);
    let alloc: Alloc<'_> = erased.handle();
    let root = PathBuf::from(checkout);
    let mut floor = [Duration::ZERO; ROUNDS];
    let mut with_folders = [Duration::ZERO; ROUNDS];
    let mut entries = 0;
    let mut folders = 0;
    for round in 0..ROUNDS {
        let start = Instant::now();
        let bytes = std::fs::read(root.join(".git/index"))?;
        let paths = git::index_paths(&bytes, alloc).map_err(|e| format!("index: {e}"))?;
        for path in paths.iter() {
            std::hint::black_box(std::fs::symlink_metadata(root.join(path.as_str())).is_ok());
        }
        floor[round] = start.elapsed();
        entries = paths.len();

        let start = Instant::now();
        let bytes = std::fs::read(root.join(".git/index"))?;
        let paths = git::index_paths(&bytes, alloc).map_err(|e| format!("index: {e}"))?;
        let mut seen: Vec<&str> = Vec::new();
        for path in paths.iter() {
            for (end, _) in path.match_indices('/') {
                let leading = &path.as_str()[..end];
                if let Err(at) = seen.binary_search(&leading) {
                    std::hint::black_box(std::fs::symlink_metadata(root.join(leading)).is_ok());
                    seen.insert(at, leading);
                }
            }
            std::hint::black_box(std::fs::symlink_metadata(root.join(path.as_str())).is_ok());
        }
        with_folders[round] = start.elapsed();
        folders = seen.len();
    }
    println!("floor: one index read + {entries} lstat: median {:?} of {ROUNDS}", median(floor));
    println!("floor with git's leading-folder check: + {folders} folder lstat: median {:?} of {ROUNDS}", median(with_folders));
    // The served root, resolved once as the command resolves it (an example's argument may be
    // relative: made absolute here, the one place the process's folder is asked).
    let absolute = std::path::absolute(&root)?;
    let tree = Tree::Dir(blaze_proc_macro::script_sandbox::RealRoot::resolve(&absolute).map_err(|e| e.to_string())?);
    // tempo-node's questions, in the order its record lists them.
    let questions = ["--version", "rev-parse --is-inside-work-tree", "log -1 --pretty=format:%cI", "status --porcelain", "describe --always --tags --match tempo/v[0-9]*", "status --porcelain --untracked-files=no", "rev-parse HEAD"];
    for words in questions {
        let subject = format!("git:{folder}\n{words}");
        let mut times = [Duration::ZERO; ROUNDS];
        let mut answer = None;
        for round in 0..ROUNDS {
            let start = Instant::now();
            answer = answer_now(&tree, &subject).map_err(|e| format!("unknown git subject: {}", e.0))?;
            times[round] = start.elapsed();
        }
        println!("answer_now `git {words}`: median {:?} of {ROUNDS}, answered: {}", median(times), answer.is_some());
    }
    Ok(())
}
