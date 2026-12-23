//! A fresh terminal fed `vt_snapshot_in` shows what the original shows: cells, cursor and modes.
use bstd::test::expect_ok;
use blaze_own::{DropWith, LinearGuard, SharedAlloc, cap};
use harness_ghostty_config::builtin;
use harness_vt::{CursorShape, Term, TermOpts, UnderlineStyle};

fn shared() -> SharedAlloc<'static> {
    blaze_own::testing::heap().shared()
}

fn term(cols: u16, rows: u16, scrollback: usize) -> Term {
    let theme = builtin();
    expect_ok(Term::new(TermOpts { cols, rows, scrollback, theme: &theme, dark: true }, shared()))
}

fn replay(src: &Term) -> Term {
    let (c, r) = src.size();
    let mut dst = term(c, r, 100);
    let alloc = blaze_own::testing::heap().alloc();
    expect_ok(src.vt_snapshot_in(alloc, |bytes| dst.feed(bytes)));
    dst
}

#[test]
fn snapshot_rebuilds_screen_cursor_and_modes() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut a = term(20, 6, 100);
    a.feed(b"\x1b[?2027h"); // grapheme clustering (off by default, like vt100 and xterm.js)
    a.feed(b"\x1b[38;2;255;100;0mtrue\x1b[0m \x1b[4:3;58;5;196mcurly\x1b[0m\r\n");
    a.feed("世界 👨\u{200d}👩\u{200d}👧 ▀▄█\r\n".as_bytes());
    a.feed(b"\x1b]8;;https://x.dev\x1b\\link\x1b]8;;\x1b\\ \x1b[7minv\x1b[0m\r\n");
    a.feed(b"\x1b[?2004h\x1b[?1006h\x1b[?1002h\x1b[?1h\x1b[5 q\x1b]2;hello\x07\x1b[3;7H");
    let b = replay(&a);
    let (ra, ca) = expect_ok(a.rows_in(alloc));
    let (rb, cb) = expect_ok(b.rows_in(alloc));
    let (ra, rb) = (ra.as_slice(), rb.as_slice());
    assert_eq!(ra.len(), rb.len());
    for (y, (x, z)) in ra.iter().zip(rb.iter()).enumerate() {
        for (i, (p, q)) in x.cells().iter().zip(z.cells().iter()).enumerate() {
            assert!(p == q, "row {y} col {i}");
        }
    }
    assert!(ca == cb);
    assert!(a.modes() == b.modes());
    assert!(b.title_bytes() == b"hello");
    let c = b.cursor();
    assert!((c.x, c.y, c.shape, c.blinking, c.explicit) == (6, 2, CursorShape::Bar, true, true));
    assert!(ra[0].cells()[5].underline == UnderlineStyle::Curly);
    assert!(ra[1].cells()[0].text == "世");
    assert!(ra[1].cells()[0].wide && ra[1].cells()[1].spacer);
    assert!(ra[1].cells()[5].text == "👨\u{200d}👩\u{200d}👧");
    assert!(ra[2].cells()[0].link.as_deref() == Some("https://x.dev"));
}

#[test]
fn viewport_and_selection_keep_spaces_across_soft_wraps() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut t = term(4, 2, 100);
    t.feed(b"abc d");
    let guard = |text: cap::String| LinearGuard::new(text, move |s: cap::String| s.drop_with(alloc));
    assert_eq!(guard(expect_ok(t.text_in(alloc))).as_str(), "abc\nd");
    assert_eq!(guard(expect_ok(t.contents_between_in((0, 1), (1, 1), alloc))).as_str(), "bc d");
    t.feed(b"\r\nend");
    assert!(matches!(t.selection_text(((-1, 1), (1, 2))), Ok(s) if s.as_str() == "bc d\nend"));
    t.set_scrollback(1);
    assert_eq!(guard(expect_ok(t.contents_between_in((0, 1), (1, 1), alloc))).as_str(), "bc d");
}

#[test]
fn default_cursor_is_not_explicit_and_alt_screen_survives() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut a = term(10, 4, 10);
    assert!(!a.cursor().explicit);
    a.feed(b"\x1b[0 q\x1b[?1049hALT\x1b[?25l");
    assert!(!a.cursor().explicit);
    let b = replay(&a);
    assert!(b.alternate_screen());
    assert!(!b.cursor().visible);
    let text = expect_ok(b.text_in(alloc));
    let text = LinearGuard::new(text, |s: cap::String| s.drop_with(alloc));
    assert_eq!(text.as_str(), "ALT");
}

#[test]
#[ignore = "blaze-vt gap: DECSCUSR 0 and 2 both set a steady block, so `CSI 2 q` cannot read as explicit"]
fn a_steady_block_is_explicit() {
    let mut a = term(10, 4, 10);
    a.feed(b"\x1b[2 q");
    assert!(a.cursor().explicit && !a.cursor().blinking);
}

#[test]
fn queries_answer_like_the_daemon_did() {
    let mut t = term(80, 24, 10);
    t.feed(b"ab");
    t.query(b"\x1b[6n", |reply| assert_eq!(reply, b"\x1b[1;3R"));
    t.query(b"\x1b[c", |reply| assert_eq!(reply, b"\x1b[?62;22c"));
    t.query(b"\x1b[>c", |reply| assert_eq!(reply, b"\x1b[>0;10;1c"));
    t.query(b"\x1b[>q", |reply| assert_eq!(reply, b"\x1bP>|ghostty 1.3.2\x1b\\"));
    t.query(b"\x1b[18t", |reply| assert_eq!(reply, b"\x1b[8;24;80t"));
    t.query(b"\x1b[14t", |reply| assert_eq!(reply, b"\x1b[4;384;640t"));
    t.query(b"\x1b]11;?\x1b\\", |reply| assert_eq!(reply, b"\x1b]11;rgb:1c1c/1c1c/1c1c\x1b\\"));
}
