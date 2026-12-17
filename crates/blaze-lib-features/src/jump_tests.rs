//! Compare scalar and vector searches on drawn texts and crates.
use core::{fmt, marker::PhantomData};

use blaze_own::{Alloc, testing::heap};
use blaze_sim::{Broken, Config, Tape, check, controls};

use super::{FeatureCfg, FeatureSources, GuardedString, Jump, Lex, LibFeatures, LibFeaturesOpts, Listed, ScanError, Scalar, Vector};

/// The bytes that start, end or escape a comment, a string, a char or a lifetime, and the
/// forms they make together; between them a drawn run of filler, so a search crosses a
/// long stretch (blaze-memchr's vector loop runs on 16 bytes and more) as well as a short.
const MARKS: &[&str] = &[
    "/", "*", "\"", "\\", "'", "#", "r", "b", "c", "\n", " ", "{", "}", "é", "//", "/*", "*/", "r#\"", "\"#", "br\"", "b'", "'a", "'\\''", "\\\"",
];

/// A text of drawn marks and filler runs, up to about 2,500 bytes.
fn drawn_text<'a>(tape: &Tape, alloc: Alloc<'a>) -> GuardedString<'a> {
    let mut text = GuardedString::new_in(alloc);
    let pieces = tape.int_in(0..=24usize, "pieces");
    for _ in 0..pieces {
        if tape.weighted(&[1, 2], "filler or mark") == 0 {
            let run = tape.int_in(0..=100usize, "filler bytes");
            for _ in 0..run {
                text.push('x');
            }
        } else {
            text.push_str(tape.one_of(MARKS, "mark"));
        }
    }
    text
}

/// blaze-memchr's search blind to the hay's last byte: a vector tail that is not read.
#[derive(Clone, Copy)]
struct MissesLast;

impl Jump for MissesLast {
    fn byte(needle: u8, hay: &[u8]) -> Option<usize> {
        Vector::byte(needle, &hay[..hay.len().saturating_sub(1)])
    }

    fn either(a: u8, b: u8, hay: &[u8]) -> Option<usize> {
        Vector::either(a, b, &hay[..hay.len().saturating_sub(1)])
    }
}

/// A two-needle search that looks for its second needle only.
#[derive(Clone, Copy)]
struct SecondOnly;

impl Jump for SecondOnly {
    fn byte(needle: u8, hay: &[u8]) -> Option<usize> {
        Vector::byte(needle, hay)
    }

    fn either(_a: u8, b: u8, hay: &[u8]) -> Option<usize> {
        Vector::byte(b, hay)
    }
}

#[derive(Debug)]
enum LexBroken {
    /// The two lexings part at step `step` (or one ends there).
    Parts { step: usize, len: usize },
}

impl fmt::Display for LexBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LexBroken::Parts { step, len } => write!(f, "a {len}-byte text lexes otherwise by the vector search at step {step}"),
        }
    }
}

blaze_sim::plants! {
    /// Searches that do not find what a byte-at-a-time look finds.
    enum JumpPlant breaks LexBroken {
        /// blaze-memchr, the walk's.
        None,
        /// The hay's last byte is not searched.
        MissesLast => LexBroken::Parts { .. },
        /// `either` finds its second needle only.
        SecondOnly => LexBroken::Parts { .. },
    }
}

fn compare<J: Jump>(text: &str) -> Result<(), Broken<LexBroken>> {
    let mut want = Lex::<Scalar> { text, at: 0, jump: PhantomData };
    let mut got = Lex::<J> { text, at: 0, jump: PhantomData };
    // Each token consumes at least one byte, followed by one end or error step.
    for step in 0..=text.len() {
        let expected = want.next();
        if expected != got.next() {
            return Err(Broken::Oracle(LexBroken::Parts { step, len: text.len() }));
        }
        if !matches!(expected, Ok(Some(_))) {
            return Ok(());
        }
    }
    Err(Broken::Oracle(LexBroken::Parts { step: text.len(), len: text.len() }))
}

fn same_tokens(tape: &Tape, plant: JumpPlant) -> Result<(), Broken<LexBroken>> {
    let text = drawn_text(tape, heap().alloc());
    match plant {
        JumpPlant::None => compare::<Vector>(&text),
        JumpPlant::MissesLast => compare::<MissesLast>(&text),
        JumpPlant::SecondOnly => compare::<SecondOnly>(&text),
    }
}

/// Every step of a drawn text lexes the same by the vector search as byte by byte (tokens,
/// their bytes, the end, the byte of an error), and each planted search is caught.
#[test]
fn vector_lexes_as_scalar() {
    controls(Config::cases(1024), same_tokens);
}

/// Items with stability attributes in places that declare, mention or hide them, each with
/// the bytes that start comments and strings around it, and two that do not close.
const ITEMS: &[&str] = &[
    "#[stable(feature = \"a\", since = \"1\")]\npub fn a() {}\n",
    "#[unstable(feature = \"b\", issue = \"none\")]\npub struct B {\n    #[stable(feature = \"field\", since = \"1\")]\n    pub f: u8,\n}\n",
    "/// a doc with #[unstable(feature = \"in_doc\")] and a \" and a '\n",
    "/* a block /* nested */ #[stable(feature = \"in_block\")] */\n",
    "// a line #[stable(feature = \"in_line\")]\n",
    "const S: &str = \"an escape \\\" #[stable(feature = \\\"in_string\\\")]\";\n",
    "const R: &str = r#\"raw \" #[unstable(feature = \"in_raw\")]\"#;\n",
    "const C: char = '\\'';\nconst D: u8 = b'\"';\n",
    "fn l<'a>(x: &'a u8) -> u8 { *x }\n",
    "macro_rules! m { () => { #[unstable(feature = \"mentioned\")] fn y() {} }; }\n",
    "mod inner {\n    #[stable(feature = \"inner\", since = \"1\")]\n    pub fn i() {}\n}\n",
    "impl S {\n    #[rustc_const_unstable(feature = \"const_s\", issue = \"none\")]\n    pub const fn s() {}\n}\n",
    "\"an unclosed string\n",
    "/* an unclosed comment\n",
];

/// One file, the crate's root.
struct One<'t>(&'t str);

const ROOT: &str = "/0/c/src/lib.rs";

impl<'t> FeatureSources<'t> for One<'t> {
    fn read(&self, path: &str) -> Option<&'t str> {
        (path == ROOT).then_some(self.0)
    }
}

impl FeatureCfg for One<'_> {
    fn eval(&self, _predicate: &str) -> Option<bool> {
        // The generated items contain no cfg predicates.
        None
    }
}

fn scan_one<'t, 'a, J: Jump>(text: &'t str, alloc: Alloc<'a>) -> Result<Listed<'t, 'a>, ScanError<'a>> {
    let input = One(text);
    let mut features = LibFeatures::new(LibFeaturesOpts { alloc });
    features.scan_with::<J, _, _>(&input, ROOT, &input)?;
    Ok(features.listed(alloc))
}

/// A drawn crate of those items, with doc comments of drawn length between them, lists the
/// same features (or is refused at the same byte for the same reason) by both searches.
#[test]
fn vector_scans_as_scalar() {
    check(Config::cases(512), |tape: &Tape| {
        let alloc = heap().alloc();
        let mut text = GuardedString::new_in(alloc);
        let items = tape.int_in(0..=12usize, "items");
        for _ in 0..items {
            let doc = tape.int_in(0..=200usize, "doc bytes");
            if doc > 0 {
                text.push_str("/// ");
                for _ in 0..doc {
                    text.push('x');
                }
                text.push('\n');
            }
            text.push_str(tape.one_of(ITEMS, "item"));
        }
        let want = scan_one::<Scalar>(text.as_str(), alloc);
        let got = scan_one::<Vector>(text.as_str(), alloc);
        assert_eq!(got, want, "the crate:\n{}", text.as_str());
    });
}
