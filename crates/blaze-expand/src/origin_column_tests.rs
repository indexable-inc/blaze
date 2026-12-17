//! The four tests of drive.md's "A finding inside an expansion is reported where its tokens
//! came from" (ruled 20:57), on the column's core: a finding's range in an expansion's text,
//! mapped through the column read back from its bytes, lands on the user's text as written.
//! The calling texts are real Rust and are lexed by the expander's own lexer (`lex_placed`);
//! only the expansions' texts are written by hand, token by token, as a renderer writes them.
//!
//! Expected lines (each test prints one):
//! - `origin io: "io: Io"`
//! - `origin sol: "uint256" inside the braces`
//! - `origin def: at the call (Def)`
//! - `origin control: three at the call`

extern crate std;

use blaze_own::Alloc;
use blaze_own::cap::Vec;
use crate::atoms::wide;
use crate::guarded::{Guarded, guard};

use crate::literal::Buf;
use crate::origin_column::{InputShape, Mapped, NotInput, OriginColumn, OriginsRef, TextOrigin, input_places, map_range};
use crate::Edition;

fn encode<'a>(column: &OriginColumn<'_>, alloc: Alloc<'a>) -> Guarded<'a, Vec<u8>> {
    let mut bytes = guard(Vec::<u8>::new(), alloc);
    with alloc = alloc {
        column.write_in(|part| {
            with alloc = alloc { bytes.0.extend_from_slice(part) }
        }).expect("a small column");
    }
    bytes
}

/// An expansion's text from `tokens`, one space between two, and its column's bytes.
fn render<'a>(tokens: &[(&str, TextOrigin)], alloc: Alloc<'a>) -> (Buf<'a>, Guarded<'a, Vec<u8>>) {
    let mut text = Buf::new_in(alloc);
    let mut column = OriginColumn::new_in(alloc);
    for (i, (token, origin)) in tokens.iter().enumerate() {
        if i > 0 {
            text.push_char(' ');
        }
        let start = text.as_str().len();
        text.push_str(token);
        column.push(start, text.as_str().len(), *origin, None).expect("rows in order");
    }
    let bytes = encode(&column, alloc);
    (text, bytes)
}

/// The byte range of the first `needle` in `text`, as u32s.
fn range_of(text: &str, needle: &str) -> (u32, u32) {
    let start = text.find(needle).expect("the needle is in the text");
    (u32::try_from(start).expect("range start"), u32::try_from(start + needle.len()).expect("range end"))
}

/// The input tokens' bytes in `input` for a mapped range.
fn input_bytes(input: &str, shape: InputShape, mapped: Mapped, alloc: Alloc<'_>) -> (usize, usize) {
    let Mapped::Input { first, last } = mapped else { panic!("mapped to the call: {mapped:?}") };
    let places = input_places(input, shape, Edition::E2021, alloc).expect("the input lexes");
    (wide(places[wide(first)].0), wide(places[wide(last)].1))
}

/// The index of the token `token` in `input` lexed as `shape`.
fn index_of(input: &str, shape: InputShape, token: &str, alloc: Alloc<'_>) -> u32 {
    let places = input_places(input, shape, Edition::E2021, alloc).expect("the input lexes");
    let position = places.iter().position(|&(s, e)| &input[wide(s)..wide(e)] == token).expect("the token is lexed");
    u32::try_from(position).expect("token index")
}

const MAIN: &str = "fn main(cx: &Cx, io: Io) {}";

/// D104's refusal of `fn main(cx: &Cx, io: Io)`: the launcher's expansion copies the parameter
/// `io: Io` from its input (the implicit `#[std::main]`'s input is the whole item); a finding on
/// those tokens is filed at `io: Io` in the user's file, not at bytes of the launcher's text.
fn launcher<'a>(alloc: Alloc<'a>) -> (Buf<'a>, Guarded<'a, Vec<u8>>) {
    let at = |t| TextOrigin::Input(index_of(MAIN, InputShape::Whole, t, alloc));
    let made = TextOrigin::Made;
    render(
        &[
            ("fn", made),
            ("bstd_hosted_start", made),
            ("(", made),
            (")", made),
            ("{", made),
            ("let", made),
            ("io", at("io")),
            (":", TextOrigin::Input(index_of(MAIN, InputShape::Whole, "io", alloc) + 1)),
            ("Io", at("Io")),
            ("=", made),
            ("grant", made),
            ("(", made),
            (")", made),
            (";", made),
            ("}", made),
        ],
        alloc,
    )
}

#[test]
fn io_parameter_is_reported_at_io_io() {
    let alloc = blaze_own::testing::heap().alloc();
    let (text, bytes) = launcher(alloc);
    let (column, rest) = OriginsRef::open(&bytes.0).expect("the column reads back");
    assert!(rest.is_empty());
    let (start, end) = range_of(text.as_str(), "io : Io");
    let mapped = map_range(column, start, end);
    let (s, e) = input_bytes(MAIN, InputShape::Whole, mapped, alloc);
    std::println!("origin io: {:?}", &MAIN[s..e]);
    assert_eq!(&MAIN[s..e], "io: Io");
}

const SOL: &str = "sol! { function transfer(address to, uint256 amount) returns (bool); }";

/// The text between `SOL`'s braces, and where it starts in `SOL`.
fn sol_input() -> (&'static str, usize) {
    let open = SOL.find('{').expect("a brace") + 1;
    let close = SOL.rfind('}').expect("a brace");
    (&SOL[open..close], open)
}

/// A `sol!`-like expansion: the call's types and names copied into a struct the macro makes.
fn sol_expansion<'a>(alloc: Alloc<'a>) -> (Buf<'a>, Guarded<'a, Vec<u8>>) {
    let (input, _) = sol_input();
    let at = |t| TextOrigin::Input(index_of(input, InputShape::Inside, t, alloc));
    let made = TextOrigin::Made;
    render(
        &[
            ("pub", made),
            ("struct", made),
            ("transferCall", made),
            ("{", made),
            ("pub", made),
            ("to", at("to")),
            (":", made),
            ("Address", made),
            (",", made),
            ("pub", made),
            ("amount", at("amount")),
            (":", made),
            ("uint256", at("uint256")),
            (",", made),
            ("}", made),
        ],
        alloc,
    )
}

#[test]
fn sol_input_error_is_reported_inside_the_braces() {
    let alloc = blaze_own::testing::heap().alloc();
    let (text, bytes) = sol_expansion(alloc);
    let (column, _) = OriginsRef::open(&bytes.0).expect("the column reads back");
    let (start, end) = range_of(text.as_str(), "uint256");
    let mapped = map_range(column, start, end);
    let (input, input_at) = sol_input();
    let (s, e) = input_bytes(input, InputShape::Inside, mapped, alloc);
    let (s, e) = (input_at + s, input_at + e);
    let inside = SOL.find('{').expect("a brace") < s && e < SOL.rfind('}').expect("a brace");
    std::println!("origin sol: {:?}{}", &SOL[s..e], if inside { " inside the braces" } else { " OUTSIDE the braces" });
    assert_eq!(&SOL[s..e], "uint256");
    assert!(inside);
}

/// A macro whose finding is wholly in its own tokens: `-> u8` from the definition.
fn def_expansion<'a>(alloc: Alloc<'a>) -> (Buf<'a>, Guarded<'a, Vec<u8>>) {
    let made = TextOrigin::Made;
    render(&[("fn", TextOrigin::Def(0)), ("helper", made), ("(", made), (")", made), ("->", TextOrigin::Def(3)), ("u8", TextOrigin::Def(4)), ("{", made), ("0", made), ("}", made)], alloc)
}

#[test]
fn own_tokens_are_reported_at_the_call() {
    let alloc = blaze_own::testing::heap().alloc();
    let (text, bytes) = def_expansion(alloc);
    let (column, _) = OriginsRef::open(&bytes.0).expect("the column reads back");
    let (start, end) = range_of(text.as_str(), "u8");
    let mapped = map_range(column, start, end);
    std::println!("origin def: at the call ({:?})", match mapped {
        Mapped::Call(NotInput::Def) => "Def",
        _ => "NOT Def",
    });
    assert_eq!(mapped, Mapped::Call(NotInput::Def));
    // A range of input and made tokens together is not wholly the user's: the call.
    let (text, bytes) = launcher(alloc);
    let (column, _) = OriginsRef::open(&bytes.0).expect("the column reads back");
    let (start, end) = range_of(text.as_str(), "let io : Io =");
    assert_eq!(map_range(column, start, end), Mapped::Call(NotInput::Made));
}

/// Control: with the origin column dropped, all three findings are filed at the call.
#[test]
fn control_without_the_column_all_three_are_at_the_call() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut at_call = 0;
    for (text, needle) in [(launcher(alloc).0, "io : Io"), (sol_expansion(alloc).0, "uint256"), (def_expansion(alloc).0, "u8")] {
        let (start, end) = range_of(text.as_str(), needle);
        if map_range(OriginsRef::EMPTY, start, end) == Mapped::Call(NotInput::NoToken) {
            at_call += 1;
        }
    }
    std::println!("origin control: {} at the call", if at_call == 3 { "three" } else { "NOT three" });
    assert_eq!(at_call, 3);
}

/// The identity column of a text the lexer gives tokens SHARING a place (tempo census g051231:
/// "origin row 1 (0..39) is out of order after one ending at 39", a kept `/// doc` +
/// `#[derive(..)]` item): a doc comment's `# [ doc = ".." ]`, a lifetime's `'` and name. One row a
/// place, its first token's; it opens and maps each shape back to its bytes. Control: one row a
/// token, as `kept` wrote it, is refused AT THE WRITE naming both rows.
#[test]
fn shared_places_are_one_row_each() {
    use crate::origin_column::ColumnError;
    let alloc = blaze_own::testing::heap().alloc();
    let text = "/// Doc.\n#[derive(Show)]\npub struct N<'a> { n: &'a u8 }";
    let places = input_places(text, InputShape::Whole, Edition::E2021, alloc).expect("the text lexes");
    let column = OriginColumn::input_identity(&places, |_| None, alloc).expect("one row a place is sorted");
    let bytes = encode(&column, alloc);
    let (read, _) = OriginsRef::open(&bytes.0).expect("the column reads back");
    assert!(read.len() < places.len(), "tokens share places: {} rows for {} tokens", read.len(), places.len());
    for (needle, from) in [("/// Doc.", 0), ("'a", text.find("n:").expect("the field")), ("#[derive(Show)]", 0)] {
        let at = from + text[from..].find(needle).expect("the needle");
        let start = u32::try_from(at).expect("range start");
        let end = u32::try_from(at + needle.len()).expect("range end");
        let (s, e) = input_bytes(text, InputShape::Whole, map_range(read, start, end), alloc);
        assert_eq!(&text[s..e], needle, "`{needle}` maps to its own bytes");
    }
    // Control: a row a token.
    let mut per_token = OriginColumn::new_in(alloc);
    let refused = places.iter().enumerate().try_for_each(|(i, &(s, e))| {
        per_token.push(wide(s), wide(e), TextOrigin::Input(u32::try_from(i).expect("token index")), None)
    });
    assert_eq!(refused, Err(ColumnError::Unsorted { row: 1, start: 0, end: 8, previous_start: 0, previous_end: 8 }));
    std::println!("origin shared: {} rows for {} tokens; a row a token refused", read.len(), places.len());
}

/// The same column keeps each token's mark (drive.md, "A token keeps its mark", ruled 21:27): two
/// definition tokens of one `macro` share one table entry, a written token has none, and the
/// table's bytes do not depend on the order the marks were met in. Prints
/// `origin marks: 1 kept, read back equal`.
#[test]
fn marks_ride_in_the_same_column() {
    use crate::origin_column::TextMark;
    use crate::{DefSite, Transparency};
    use blaze_id::{ContentId, CrateItemKey, ItemKey};
    let alloc = blaze_own::testing::heap().alloc();
    let site = DefSite { krate: CrateItemKey(ContentId([7; 32])), module: Some(ItemKey(ContentId([9; 32]))) };
    let opaque = TextMark { site, transparency: Transparency::Opaque, edition: Edition::E2021, local_inner: false, hygiene: 0x1111_2222_3333_4445 };
    let other = TextMark { site: DefSite { krate: CrateItemKey(ContentId([3; 32])), module: None }, transparency: Transparency::SemiOpaque, edition: Edition::E2024, local_inner: true, hygiene: 0x5555_6666_7777_8889 };
    let bytes_of = |marks: [Option<TextMark>; 3]| {
        let mut column = OriginColumn::new_in(alloc);
        column.push(0, 2, TextOrigin::Def(0), marks[0]).expect("in order");
        column.push(3, 9, TextOrigin::Input(4), marks[1]).expect("in order");
        column.push(10, 12, TextOrigin::Def(1), marks[2]).expect("in order");
        encode(&column, alloc)
    };
    let bytes = bytes_of([Some(opaque), None, Some(opaque)]);
    let (column, _) = OriginsRef::open(&bytes.0).expect("the column reads back");
    assert_eq!((column.mark(0), column.mark(1), column.mark(2)), (Some(opaque), None, Some(opaque)));
    assert_eq!(bytes.0.len(), 8 + crate::origin_column::MARK + 3 * crate::origin_column::ROW, "one mark kept once");
    // Two marks met in either order: equal bytes.
    let (a, b) = (bytes_of([Some(opaque), None, Some(other)]), bytes_of([Some(other), None, Some(opaque)]));
    let (ra, _) = OriginsRef::open(&a.0).expect("reads");
    assert_eq!((ra.mark(0), ra.mark(2)), (Some(opaque), Some(other)));
    assert_eq!(a.0[..8 + 2 * crate::origin_column::MARK], b.0[..8 + 2 * crate::origin_column::MARK]);
    assert_eq!(crate::origin_column::MARK, 84, "TextMark is 76 bytes plus 8-byte little-endian hygiene");
    assert!(other.as_outer_mark().local_inner, "as_outer_mark preserves local_inner");
    assert!(!opaque.as_outer_mark().local_inner, "as_outer_mark preserves local_inner = false");
    // Same `(site, transparency, edition, local_inner)` with distinct `hygiene` produces distinct
    // `as_outer_mark().of` and `local_hygiene()`, and occupies distinct entries in the column.
    let other_arm2 = TextMark { hygiene: 0x9999_AAAA_BBBB_CCCD, ..other };
    assert_ne!(other.as_outer_mark().of, other_arm2.as_outer_mark().of);
    assert_ne!(other.local_hygiene(), other_arm2.local_hygiene());
    let rec_bytes = bytes_of([Some(other), None, Some(other_arm2)]);
    let (rec_col, _) = OriginsRef::open(&rec_bytes.0).expect("recursive marks open");
    assert_eq!((rec_col.mark(0), rec_col.mark(2)), (Some(other), Some(other_arm2)));
    assert_eq!(rec_bytes.0.len(), 8 + 2 * crate::origin_column::MARK + 3 * crate::origin_column::ROW);
    // Negative controls: corrupt flag bits, even non-zero hygiene, or non-zero hygiene on Transparent.
    let mut bad_flags = other.to_bytes();
    bad_flags[69] |= 0x02; // unknown flag bit above LOCAL_INNER_BIT
    assert_eq!(TextMark::from_bytes(&bad_flags), None, "unknown flag bits are refused");
    let mut even_hygiene = other.to_bytes();
    even_hygiene[76..84].copy_from_slice(&0x1234_5678u64.to_le_bytes());
    assert_eq!(TextMark::from_bytes(&even_hygiene), None, "non-zero even hygiene is refused");
    let trans_zero = TextMark { site, transparency: Transparency::Transparent, edition: Edition::E2021, local_inner: false, hygiene: 0 };
    assert_eq!(TextMark::from_bytes(&trans_zero.to_bytes()), Some(trans_zero));
    assert_eq!(trans_zero.local_hygiene(), 0);
    let mut trans_nonzero = trans_zero.to_bytes();
    trans_nonzero[76..84].copy_from_slice(&0x1234_5679u64.to_le_bytes());
    assert_eq!(TextMark::from_bytes(&trans_nonzero), None, "Transparent mark with non-zero hygiene is refused");
    // Synthetic non-transparent marks with `hygiene == 0` (e.g. `root_mark`) round-trip cleanly.
    let zero_opaque = TextMark { hygiene: 0, ..opaque };
    assert_eq!(TextMark::from_bytes(&zero_opaque.to_bytes()), Some(zero_opaque));
    std::println!("origin marks: 1 kept, read back equal");
}
