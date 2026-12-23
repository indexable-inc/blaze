//! `cargo run --release -p syntax --example trees -- DIR...`: every `.rs` file under the
//! directories parsed in full and as an outline (its `fn` bodies lazy), on one thread: the time
//! to parse, the bytes all the trees hold at once besides the texts they share, and the time to
//! walk every node and token of each through the cursor's API, as lowering does (which parses
//! an outline's bodies), the bytes held then, then every node alone, as an ast id map does, and
//! one node in 16 found again from a pointer, as a diagnostic's span is.

#![deny(unsafe_code)]

use std::{
    collections::HashSet,
    path::{Path, PathBuf},
    sync::{Arc, atomic::Ordering},
    time::{Duration, Instant},
};

use syntax::{AstNode, Edition, SourceFile, SyntaxNodePtr, WalkEvent};

use self::counting::{Counting, HELD};

/// The bytes held, counted by an allocator over the system's: implementing `GlobalAlloc` is
/// unsafe, and only this module does.
mod counting {
    use std::{
        alloc::{GlobalAlloc, Layout, System},
        sync::atomic::{AtomicUsize, Ordering},
    };

    pub(super) struct Counting;

    pub(super) static HELD: AtomicUsize = AtomicUsize::new(0);

    #[expect(unsafe_code, reason = "GlobalAlloc requires unsafe forwarding to System for live-byte accounting")]
    // SAFETY: all requests go to System unchanged. Atomic accounting cannot allocate or unwind.
    unsafe impl GlobalAlloc for Counting {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            // SAFETY: the caller upholds `GlobalAlloc::alloc`'s contract (a non-zero-sized
            // `layout`), which is `System`'s too.
            let ptr = unsafe { System.alloc(layout) };
            if !ptr.is_null() {
                HELD.fetch_add(layout.size(), Ordering::Relaxed);
            }
            ptr
        }
        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            HELD.fetch_sub(layout.size(), Ordering::Relaxed);
            // SAFETY: `ptr` came from `alloc` above with `layout`, which is `System.alloc`'s, so
            // it is `System`'s to free with that layout.
            unsafe { System.dealloc(ptr, layout) }
        }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

fn files(dir: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    let mut dirs = blaze_mem::scratch::Scratch::new();
    let dirs = dirs.take();
    let mut visited = HashSet::from([dir.canonicalize()?]);
    dirs.push(dir.to_path_buf());
    while let Some(dir) = dirs.pop() {
        let entries = std::fs::read_dir(&dir)?;
        let start = dirs.len();
        for entry in entries {
            let entry = entry?;
            let path = entry.path();
            let metadata = std::fs::metadata(&path)?;
            if metadata.is_dir() {
                if visited.insert(path.canonicalize()?) {
                    dirs.push(path);
                }
            } else if metadata.is_file() && path.extension().is_some_and(|it| it == "rs") {
                out.push(path);
            }
        }
        if let Some(tail) = dirs.get_mut(start..) {
            tail.reverse();
        }
    }
    Ok(())
}

struct Measured {
    parsed: Duration,
    held: i128,
    walked: Duration,
    held_walked: i128,
    nodes: Duration,
    found: Duration,
    elements: usize,
}

fn measure(texts: &[Arc<str>], outline: bool) -> std::io::Result<Measured> {
    let live_bytes = || i128::try_from(HELD.load(Ordering::Relaxed)).map_err(std::io::Error::other);
    let before = live_bytes()?;
    let start = Instant::now();
    let parses: Vec<_> = texts
        .iter()
        .map(|it| match outline {
            true => SourceFile::parse_outline(it.clone(), Edition::CURRENT),
            false => SourceFile::parse_shared(it.clone(), Edition::CURRENT),
        })
        .collect();
    let parsed = start.elapsed();
    let held = live_bytes()? - before;
    let start = Instant::now();
    let mut elements = 0;
    for parse in &parses {
        for event in parse.tree().syntax().preorder_with_tokens() {
            if let WalkEvent::Enter(it) = event {
                core::hint::black_box((it.kind(), it.text_range()));
                elements += 1;
            }
        }
    }
    let walked = start.elapsed();
    let held_walked = live_bytes()? - before;
    let start = Instant::now();
    let mut ptrs = Vec::new();
    for parse in &parses {
        let mut of_file = Vec::new();
        for (i, node) in parse.tree().syntax().descendants().enumerate() {
            core::hint::black_box((node.kind(), node.text_range()));
            if i % 16 == 0 {
                of_file.push(SyntaxNodePtr::new(&node));
            }
        }
        ptrs.push(of_file);
    }
    let nodes = start.elapsed();
    let start = Instant::now();
    for (parse, of_file) in parses.iter().zip(&ptrs) {
        let root = parse.tree().syntax().clone();
        for ptr in of_file {
            core::hint::black_box(ptr.to_node(&root));
        }
    }
    let found = start.elapsed();
    // A parse's tree is freed where it is dropped, so the next count starts from here.
    drop(parses);
    Ok(Measured { parsed, held, walked, held_walked, nodes, found, elements })
}

fn main() -> std::io::Result<()> {
    let mut paths = Vec::new();
    for dir in std::env::args().skip(1) {
        files(Path::new(&dir), &mut paths)?;
    }
    let texts: Vec<Arc<str>> =
        paths.iter().map(|it| std::fs::read_to_string(it).map(Arc::from)).collect::<std::io::Result<_>>()?;
    let bytes: usize = texts.iter().map(|it| it.len()).sum();
    let full = measure(&texts, false)?;
    let outline = measure(&texts, true)?;
    assert_eq!(full.elements, outline.elements, "the trees have the same elements");
    let ms = |it: Duration| it.as_secs_f64() * 1e3;
    let mb = |bytes: i128| {
        let magnitude = bytes
            .unsigned_abs()
            .to_be_bytes()
            .into_iter()
            .fold(0.0, |acc, byte| acc * 256.0 + f64::from(byte));
        let size = magnitude / 1_048_576.0;
        if bytes < 0 { -size } else { size }
    };
    println!(
        "{} files, {:.1} MB of text, {} nodes and tokens",
        texts.len(),
        mb(i128::try_from(bytes).map_err(std::io::Error::other)?),
        full.elements
    );
    for (name, it) in [("full", &full), ("outline", &outline)] {
        println!(
            "{name:7}: parsed in {:8.1} ms, holds {:8.1} MB, walked in {:8.1} ms, \
             then holds {:8.1} MB, its nodes in {:8.1} ms, one pointer in 16 found in {:8.1} ms",
            ms(it.parsed),
            mb(it.held),
            ms(it.walked),
            mb(it.held_walked),
            ms(it.nodes),
            ms(it.found)
        );
    }
    Ok(())
}
