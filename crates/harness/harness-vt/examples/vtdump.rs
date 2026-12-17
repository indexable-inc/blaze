//! `vtdump COLS ROWS < bytes`: feed bytes into a fresh terminal and print its screen text, then every cell that is
//! not plain, and the cursor. For checking attach snapshots by hand. A driver: std's args, stdin and stdout.
use std::io::Read;
use blaze_own::{DropWith, LinearGuard, cap, replace_linear};

use harness_vt::{Term, TermOpts};

fn main() {
    // The program's entry: the one place that names the process heap.
    let heap = blaze_own::Heap::process();
    let alloc = heap.alloc();
    let a: Vec<u16> = std::env::args().skip(1).map(|s| s.parse().expect("COLS ROWS")).collect();
    let theme = harness_ghostty_config::builtin();
    let mut t = Term::new(TermOpts { cols: a[0], rows: a[1], scrollback: 1000, theme: &theme, dark: true }, heap.shared())
        .ok()
        .expect("alloc");
    let mut buf = Vec::new();
    std::io::stdin().read_to_end(&mut buf).expect("stdin");
    t.feed(&buf);
    let guard = |text: cap::String| LinearGuard::new(text, move |s: cap::String| s.drop_with(alloc));
    println!("{}\n----", guard(t.text_in(alloc).ok().expect("alloc")).as_str());
    let (rows, _) = t.rows_in(alloc).ok().expect("alloc");
    for (y, r) in rows.iter().enumerate() {
        for (x, c) in r.cells().iter().enumerate() {
            let mut plain = LinearGuard::new(harness_vt::Cell::blank(), |v: harness_vt::Cell| v.drop_with(alloc));
            let text = with alloc = alloc { cap::String::try_from_str(c.text.as_str()) }.ok().expect("alloc");
            replace_linear(&mut plain.text, text).drop_with(alloc);
            plain.wide = c.wide;
            plain.spacer = c.spacer;
            if *c != *plain || c.wide || c.text.chars().count() > 1 {
                println!(
                    "{y},{x} {:?} b={} i={} inv={} wide={} link={:?}",
                    &*c.text,
                    c.bold,
                    c.italic,
                    c.inverse,
                    c.wide,
                    c.link.as_deref()
                );
            }
        }
    }
    let c = t.cursor();
    println!("cursor={},{} visible={} decscusr={}\ntitle={:?}", c.x, c.y, c.visible, c.decscusr(), guard(t.title_in(alloc).ok().expect("alloc")).as_str());
}
