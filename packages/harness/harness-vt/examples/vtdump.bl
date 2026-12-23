//! `vtdump COLS ROWS < bytes`: feed bytes into a fresh terminal and print its screen text, then every cell that is
//! not plain, and the cursor. For checking attach snapshots by hand. A driver: std's args, stdin and stdout.
use std::io::{self, BufRead};
use blaze_own::{DropWith, LinearGuard, cap, replace_linear};

use harness_vt::{Term, TermError, TermOpts};

fn main() -> io::Result<()> {
    // The program's entry: the one place that names the process heap.
    let heap = blaze_own::Heap::process();
    let alloc = heap.alloc();
    let mut args = std::env::args().skip(1);
    let mut dimension = || {
        args.next().ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "usage: vtdump COLS ROWS"))?
            .parse::<u16>().map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e))
    };
    let cols = dimension()?;
    let rows = dimension()?;
    let refused = |TermError::Alloc(cause)| io::Error::other(cause);
    let theme = harness_ghostty_config::builtin();
    let mut t = Term::new(TermOpts { cols, rows, scrollback: 1000, theme: &theme, dark: true }, heap.shared())
        .map_err(refused)?;
    let mut input = io::stdin().lock();
    loop {
        let bytes = input.fill_buf()?;
        if bytes.is_empty() {
            break;
        }
        t.feed(bytes);
        let n = bytes.len();
        input.consume(n);
    }
    let guard = |text: cap::String| LinearGuard::new(text, move |s: cap::String| s.drop_with(alloc));
    println!("{}\n----", guard(t.text_in(alloc).map_err(refused)?).as_str());
    let (rows, _) = t.rows_in(alloc).map_err(refused)?;
    for (y, r) in rows.as_slice().iter().enumerate() {
        for (x, c) in r.cells().iter().enumerate() {
            let mut plain = LinearGuard::new(harness_vt::Cell::blank(), |v: harness_vt::Cell| v.drop_with(alloc));
            let text = with alloc = alloc { cap::String::try_from_str(c.text.as_str()) }.map_err(io::Error::other)?;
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
    println!("cursor={},{} visible={} decscusr={}\ntitle={:?}", c.x, c.y, c.visible, c.decscusr(), guard(t.title_in(alloc).map_err(refused)?).as_str());
    Ok(())
}
