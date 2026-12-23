//! `broke!`: a broken case's text from parts through blaze-text, with no `format!`, byte-equal
//! to the `format!` it replaces; and `Broke`'s `Show`, which its `Display` now bridges.

use blaze_text::{Dbg, Show};

use crate::search::Broke;

/// A person's form of a `Broke`, through `Show` into a plain `String`.
fn shown(broke: &Broke) -> String {
    struct Into<'s>(&'s mut String);
    impl blaze_text::Put for Into<'_> {
        fn put_str(&mut self, text: &str) {
            self.0.push_str(text);
        }
    }
    let mut text = String::new();
    broke.show(&mut Into(&mut text));
    text
}

/// Each form against the `format!` it replaces. The control is the last pair: a part left out
/// of the macro gives other bytes, so the comparison sees the parts.
#[test]
fn broke_writes_its_parts_as_format_did() {
    let (len, model) = (3usize, 4usize);
    let pair = (1u8, "a");
    assert_eq!(broke!(oracle: "len ", len, " against ", model), Broke::Oracle(format!("len {len} against {model}")));
    assert_eq!(broke!(harness: "the pair ", Dbg(&pair), " named two"), Broke::Harness(format!("the pair {pair:?} named two")));
    assert_eq!(broke!(oracle: "plain words"), Broke::Oracle(String::from("plain words")));
    assert_eq!(
        Broke::oracle_parts(&[&|out| out.put_str("len "), &|out| len.show(out)]),
        Broke::oracle("len 3")
    );
    assert_eq!(
        Broke::harness_parts(&[&|out| out.put_str("bad model")]),
        Broke::Harness(String::from("bad model"))
    );
    assert_ne!(broke!(oracle: "len ", len, " against "), Broke::Oracle(format!("len {len} against {model}")));
}

/// `Show` and the `Display` bridge say the same, each variant named; `Display` before this
/// change wrote `the oracle: {why}`, which the first line pins.
#[test]
fn broke_shows_and_displays_alike() {
    let oracle = Broke::Oracle(String::from("x"));
    let harness = Broke::Harness(String::from("y"));
    assert_eq!(shown(&oracle), "the oracle: x");
    assert_eq!(shown(&harness), "the harness: y");
    assert_eq!(format!("{oracle}"), shown(&oracle));
    assert_eq!(format!("{harness}"), shown(&harness));
}

/// The parts are written in order and each once: a part with an effect runs once.
#[test]
fn broke_evaluates_each_part_once_in_order() {
    let calls = core::cell::Cell::new(0u32);
    let next = || {
        calls.set(calls.get() + 1);
        calls.get()
    };
    assert_eq!(broke!(oracle: next(), ",", next()), Broke::Oracle(String::from("1,2")));
    assert_eq!(calls.get(), 2);
}
