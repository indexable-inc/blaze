//! Runs one rung (or support program) in this process, as tests/ladder_front2.rs does, and prints its
//! status, or the first refusal of the stage that stopped it, with every finding. The quick
//! probe of a rung that is not running yet: `examplerun.sh blaze-ladder rung 7b-dyn`. A hosted
//! program needs a host table and is refused here (`RunError::NoHost`); tests/hosted.rs runs it.

#![forbid(unsafe_code)]

#[path = "../tests/rungs/mod.rs"]
pub mod rungs;

use blaze_ladder::refusal::SourceFile;

fn main() {
    let heap = blaze_own::Heap::process();
    let Some(rung) = std::env::args().nth(1) else {
        eprintln!("usage: rung <directory under crates/blaze-cli/tests/ladder>");
        std::process::exit(2);
    };
    let dir = rungs::ladder().join(&rung);
    let files = rungs::sources(&dir);
    let views: Vec<SourceFile<'_>> = files.iter().map(|(path, text)| SourceFile { path, text }).collect();
    let edition = rungs::x::edition_of(&dir);
    // A blaze edition builds against the real libraries: the toolchain's shelf.
    let shelf = rungs::x::on_shelf(&edition).then(rungs::x::shelf);
    let new = blaze_ladder::run::NewFront { package: "ladder", edition: &edition, shelf: shelf.as_deref(), overflow: rungs::x::overflow_of(&dir) };
    match blaze_ladder::run::run(&views, "src/main.rs", None, new, heap.shared()) {
        Ok(status) => println!("{rung}: status {status}"),
        Err(error) => {
            println!("{rung}: {error}");
            for refusal in error.refusals().iter() {
                println!("  {refusal:?}");
            }
        }
    }
}
