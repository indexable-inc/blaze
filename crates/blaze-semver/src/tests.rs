//! The SemVer 2.0.0 spec's order, Cargo's requirement examples (the Cargo book, "Specifying
//! dependencies"), every refusal by its offset, precedence against a model with its
//! planted-bug control, and the parse's caps, each drawn and reached.

use core::{cmp::Ordering, fmt};

use blaze_own::{Alloc, String, format_in, format_into};
use blaze_sim::{Broken, Config, NoPlant, Planted, Point, Tape, check, controls};

use crate::{BuildMetadata, Error, INLINE, Limits, Op, Part, Prerelease, SemverPlant, Version, VersionReq, What};

/// The test's allocator (D102): the process heap's handle, never `Global`.
fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// Versions, requirements and their text in the test's allocator.
type V = Version<Alloc<'static>>;
type Req = VersionReq<Alloc<'static>>;
type Text = String<Alloc<'static>>;

fn joined(values: &[impl fmt::Display], separator: &str) -> Text {
    let mut out = Text::new_in(heap());
    for (i, value) in values.iter().enumerate() {
        if i != 0 {
            out.push_str(separator);
        }
        format_into!(&mut out, "{value}");
    }
    out
}

fn v(text: &str) -> V {
    match Version::parse_in(text, Limits::SHIPPED, heap()) {
        Ok(version) => version,
        Err(error) => panic!("{text:?}: {error}"),
    }
}

fn req(text: &str) -> Req {
    match VersionReq::parse_in(text, Limits::SHIPPED, heap()) {
        Ok(req) => req,
        Err(error) => panic!("{text:?}: {error}"),
    }
}

fn version_err(text: &str) -> Error {
    match V::parse_in(text, Limits::SHIPPED, heap()) {
        Ok(version) => panic!("{text:?} parsed as {version}"),
        Err(error) => error,
    }
}

fn req_err(text: &str) -> Error {
    match Req::parse_in(text, Limits::SHIPPED, heap()) {
        Ok(req) => panic!("{text:?} parsed as {req}"),
        Err(error) => error,
    }
}

#[test]
fn dotted_lists_bound_each_suffix_even_when_build_is_discarded() {
    let list = joined(&["a"; Limits::LIST_SEGMENTS], ".");
    let extra = format_in!(heap(), "{list}.b");
    let both = format_in!(heap(), "1.2.3-{list}+{list}");
    assert_eq!(v(&both).build.as_str(), list.as_str());
    assert!(req(&both).matches(&v(&both)));
    for (delimiter, part) in [('-', Part::Pre), ('+', Part::Build)] {
        let text = format_in!(heap(), "1.2.3{delimiter}{extra}");
        let error = Error { at: 6 + list.len(), part, what: What::Unexpected('.') };
        assert_eq!(version_err(&text), error);
        assert_eq!(req_err(&text), error);
    }
    assert_eq!(Prerelease::new_in(&extra, heap()).unwrap_err().at, list.len());
    assert_eq!(BuildMetadata::new_in(&extra, heap()).unwrap_err().at, list.len());
}

#[test]
fn expanded_text_budget_still_bounds_each_identifier_list() {
    let limits = Limits { most_len: usize::MAX, ..Limits::SHIPPED };
    let most = Limits::LIST_BYTES;
    let list = format_in!(heap(), "{:a>most$}", "");
    for (delimiter, part) in [('-', Part::Pre), ('+', Part::Build)] {
        let text = format_in!(heap(), "1.2.3{delimiter}{list}");
        assert!(V::parse_in(&text, limits, heap()).is_ok());
        assert!(Req::parse_in(&text, limits, heap()).is_ok());
        for tail in ["b", ".b"] {
            let over = format_in!(heap(), "{text}{tail}");
            let error = Error { at: 6 + most, part, what: What::TooLong { len: most + 1, most } };
            assert_eq!(V::parse_in(&over, limits, heap()).unwrap_err(), error);
            assert_eq!(Req::parse_in(&over, limits, heap()).unwrap_err(), error);
        }
    }
    let over = format_in!(heap(), "{list}b");
    assert_eq!(Prerelease::new_in(&over, heap()).unwrap_err().part, Part::Pre);
    assert_eq!(BuildMetadata::new_in(&over, heap()).unwrap_err().part, Part::Build);
}

#[test]
fn comparator_allocation_has_a_ceiling_even_for_unbounded_callers() {
    let limits = Limits { most_len: usize::MAX, most_comparators: usize::MAX };
    let mut text = joined(&["1"; Limits::COMPARATORS], ",");
    let most = Limits::COMPARATORS;
    assert_eq!(Req::parse_in(&text, limits, heap()).unwrap().comparators.len(), most);
    text.push_str(",1");
    assert_eq!(
        Req::parse_in(&text, limits, heap()).unwrap_err(),
        Error { at: 2 * most, part: Part::Requirement, what: What::TooManyComparators { most } }
    );
}

#[test]
fn strict_numbers_and_text_in_versions_and_comparators() {
    for (text, part, what) in [
        ("01.2.3", Part::Major, What::LeadingZero),
        ("1.02.3", Part::Minor, What::LeadingZero),
        ("1.2.03", Part::Patch, What::LeadingZero),
        ("1.2.3-rc.00", Part::Pre, What::LeadingZero),
        ("18446744073709551616.2.3", Part::Major, What::Overflow),
        ("1.18446744073709551616.3", Part::Minor, What::Overflow),
        ("1.2.18446744073709551616", Part::Patch, What::Overflow),
    ] {
        let error = version_err(text);
        assert_eq!((error.part, error.what), (part, what));
        assert_eq!(req_err(text), error);
    }
    assert!(req(">1.2.3-18446744073709551615").matches(&v("1.2.3-18446744073709551616+00")));
    for ch in ['\0', '\r', '\n', '\t', '\u{7f}', '\u{85}', 'é', '\u{fffd}'] {
        for prefix in ["1.2.3", "1.2.3-rc", "1.2.3+b"] {
            let text = format_in!(heap(), "{prefix}{ch}");
            assert_eq!(version_err(&text).at, prefix.len());
            assert_eq!(req_err(&text).at, prefix.len());
        }
    }
}

#[test]
fn repeated_bounds_on_long_prerelease_components() {
    let digits = format_in!(heap(), "{:9>256}", "");
    let version = v(&format_in!(heap(), "1.2.3-a.12.x.{digits}.rc"));
    for (bound, expected) in [
        (">1.2.3-a.12.x.99", true),
        ("<1.2.3-a.12.x.99", false),
        ("<1.2.3-a.12.x.beta", true),
        (">1.2.3-a.12.x", true),
    ] {
        let text = joined(&[bound; 64], ", ");
        let limits = Limits { most_len: text.len(), most_comparators: 64 };
        let range = Req::parse_in(&text, limits, heap()).expect("valid repeated bound");
        assert_eq!(range.matches(&version), expected, "{bound}");
        assert_eq!(range.matches(&version), req(bound).matches(&version));
    }
    let bound = format_in!(heap(), "1.2.3-a.12.x.{digits}");
    assert!(req(&format_in!(heap(), ">{bound}, <{bound}.z")).matches(&version));
    assert!(!req(&format_in!(heap(), ">{bound}, <{bound}.rc")).matches(&version));
}

#[test]
fn the_specs_order() {
    // SemVer 2.0.0, section 11.
    let chain = [
        "1.0.0-alpha",
        "1.0.0-alpha.1",
        "1.0.0-alpha.beta",
        "1.0.0-beta",
        "1.0.0-beta.2",
        "1.0.0-beta.11",
        "1.0.0-rc.1",
        "1.0.0",
        "2.0.0",
        "2.1.0",
        "2.1.1",
    ];
    for pair in chain.windows(2) {
        let (a, b) = (v(pair[0]), v(pair[1]));
        assert_eq!(a.cmp_precedence(&b), Ordering::Less, "{a} < {b}");
        assert_eq!(a.cmp(&b), Ordering::Less, "{a} < {b}");
        assert_eq!(b.cmp(&a), Ordering::Greater, "{b} > {a}");
    }
    // Build metadata: no precedence, but `Ord` still tells distinct versions apart.
    let (a, b) = (v("1.0.0+20130313144700"), v("1.0.0+exp.sha.5114f85"));
    assert_eq!(a.cmp_precedence(&b), Ordering::Equal);
    assert_eq!(a.cmp(&b), Ordering::Less, "numeric before alphanumeric");
    assert_eq!(v("1.0.0").cmp(&v("1.0.0+1")), Ordering::Less, "no metadata first");
    assert_eq!(v("1.0.0+1").cmp(&v("1.0.0+01")), Ordering::Less, "equal values, shorter first");
    assert_ne!(a, b);
    // Numeric identifiers of any length.
    assert_eq!(
        v("1.0.0-99999999999999999999").cmp(&v("1.0.0-100000000000000000000")),
        Ordering::Less
    );
}

#[cfg(feature = "data")]
#[test]
fn versions_and_requirements_are_their_text_as_values() {
    use blaze_data::{Cursor, FromValue, Shape, ToValue, Value};

    let read = |value: &Value<Alloc<'static>>| V::from_value(&Cursor::root(value, heap()));
    let read_req = |value: &Value<Alloc<'static>>| Req::from_value(&Cursor::root(value, heap()));
    for text in ["1.2.3", "1.0.0-rc.1+x.7"] {
        let value = v(text).to_value(heap());
        assert_eq!(value.as_str(), Some(text));
        assert_eq!(read(&value).unwrap(), v(text));
    }
    let value = req(">=1.2, <2").to_value(heap());
    assert_eq!(value.as_str(), Some(">=1.2, <2"));
    assert_eq!(read_req(&value).unwrap(), req(">=1.2, <2"));

    // Strict: only text, and only text that parses.
    let number = Value::Int(blaze_data::Int::from_i64(1));
    assert!(matches!(read(&number).unwrap_err().shape, Shape::Expected { .. }));
    // The parser takes &str. Invalid UTF-8 can arrive only as bytes at this boundary.
    let mut bytes = blaze_own::Vec::new_in(heap());
    bytes.extend_from_slice(b"1.2.3-\xff");
    let invalid = Value::Bytes(bytes);
    assert!(matches!(read(&invalid).unwrap_err().shape, Shape::Expected { .. }));
    assert!(matches!(read_req(&invalid).unwrap_err().shape, Shape::Expected { .. }));
    let bad = "1.x.3".to_value(heap());
    let error = read(&bad).unwrap_err();
    assert_eq!(error.shape, Shape::Invalid { ty: "version" });
    assert_eq!(
        format_in!(heap(), "{error}"),
        format_in!(heap(), "the value: not a version: {}", version_err("1.x.3"))
    );
    let error = read_req(&"*, ^1".to_value(heap())).unwrap_err();
    assert_eq!(error.shape, Shape::Invalid { ty: "version requirement" });
    // `Version::parse` and `VersionReq::parse` are `parse_in` under `Limits::SHIPPED` in
    // `A::default()`, which no allocator but `Global` has: what they parse is tested above.
}

#[test]
fn versions_print_as_parsed() {
    for text in ["0.0.0", "1.2.3", "1.2.3-alpha.1", "1.2.3+build.5", "1.0.0-rc.1+x.7.z.92"] {
        assert_eq!(format_in!(heap(), "{}", v(text)), text);
    }
    let long = "1.0.0-aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    assert!(v(long).pre.0.is_heap(), "past {INLINE} bytes the text is in the allocator");
    assert_eq!(format_in!(heap(), "{}", v(long)), long);
    let both = format_in!(heap(), "{long}+{:b>width$}", "", width = INLINE + 1);
    let cloned = v(&both).clone();
    let copied = cloned.clone_in(heap());
    drop(cloned);
    assert_eq!(format_in!(heap(), "{copied}"), both);
    assert_eq!(version_err(&format_in!(heap(), "{long}+")).part, Part::Build);
    let fits = format_in!(heap(), "1.0.0-{:a>INLINE$}", "");
    assert!(!v(&fits).pre.0.is_heap(), "{INLINE} bytes stay in place");
    assert_eq!(v("1.2.3"), V::new(1, 2, 3));
}

#[test]
fn version_refusals_name_the_offset_and_part() {
    let at = |text, at, part, what| {
        assert_eq!(version_err(text), Error { at, part, what }, "{text:?}");
    };
    at("", 0, Part::Major, What::End);
    at("1.0", 3, Part::Minor, What::End);
    at("01.0.0", 0, Part::Major, What::LeadingZero);
    at("1.00.0", 2, Part::Minor, What::LeadingZero);
    at("1.0.0-01", 6, Part::Pre, What::LeadingZero);
    at("1.0.0-rc.01+001", 9, Part::Pre, What::LeadingZero);
    at("1.0.0-", 6, Part::Pre, What::EmptyIdentifier);
    at("1.0.0-a..b", 8, Part::Pre, What::EmptyIdentifier);
    at("1.0.0+", 6, Part::Build, What::EmptyIdentifier);
    at("v1.0.0", 0, Part::Major, What::Unexpected('v'));
    at(" 1.0.0", 0, Part::Major, What::Unexpected(' '));
    at("1.0.0 ", 5, Part::Patch, What::Unexpected(' '));
    at("1.0.0-alpha_beta", 11, Part::Pre, What::Unexpected('_'));
    at("1.0.0+a+b", 7, Part::Build, What::Unexpected('+'));
    at("18446744073709551616.0.0", 0, Part::Major, What::Overflow);
    assert_eq!(v("18446744073709551615.0.0").major, u64::MAX);
    assert_eq!(v("1.0.0+001").build.as_str(), "001", "leading zeros are allowed in build metadata");
    let long = format_in!(heap(), "1.0.0-{:a>2000}", "");
    assert_eq!(
        version_err(&long).what,
        What::TooLong { len: long.len(), most: Limits::SHIPPED.most_len }
    );
    assert!(Prerelease::new_in("alpha.01", heap()).is_err());
    assert_eq!(Prerelease::new_in("alpha.1", heap()).unwrap().as_str(), "alpha.1");
}

/// Each requirement with versions it admits and versions it does not.
const CARGO_BOOK: &[(&str, &[&str], &[&str])] = &[
    ("^1.2.3", &["1.2.3", "1.9.9"], &["1.2.2", "1.3.0-alpha", "2.0.0"]),
    ("^1.2.3, >=1.3.0-alpha", &["1.3.0-beta"], &["1.3.1-alpha"]),
    ("=1.2.3+build", &["1.2.3", "1.2.3+other"], &["1.2.4+build"]),
    ("1.2.3", &["1.2.3", "1.9.9"], &["1.2.2", "2.0.0"]),
    ("^1.2", &["1.2.0", "1.99.0"], &["1.1.9", "2.0.0"]),
    ("^1", &["1.0.0", "1.99.99"], &["0.9.0", "2.0.0"]),
    ("^0.2.3", &["0.2.3", "0.2.99"], &["0.2.2", "0.3.0"]),
    ("^0.2", &["0.2.0", "0.2.9"], &["0.1.9", "0.3.0"]),
    ("^0.0.3", &["0.0.3"], &["0.0.2", "0.0.4"]),
    ("^0.0", &["0.0.0", "0.0.9"], &["0.1.0"]),
    ("^0", &["0.0.0", "0.99.0"], &["1.0.0"]),
    ("~1.2.3", &["1.2.3", "1.2.9"], &["1.2.2", "1.3.0"]),
    ("~1.2", &["1.2.0", "1.2.9"], &["1.1.0", "1.3.0"]),
    ("~1", &["1.0.0", "1.9.9"], &["0.9.9", "2.0.0"]),
    ("*", &["0.0.0", "99.0.0"], &["1.0.0-alpha"]),
    ("1.*", &["1.0.0", "1.9.0"], &["0.9.0", "2.0.0"]),
    ("1.2.*", &["1.2.0", "1.2.9"], &["1.1.0", "1.3.0"]),
    (">= 1.2.0", &["1.2.0", "5.0.0"], &["1.1.9"]),
    ("> 1", &["2.0.0"], &["1.9.9"]),
    ("< 2", &["1.9.9", "0.0.1"], &["2.0.0"]),
    ("= 1.2.3", &["1.2.3"], &["1.2.4", "1.2.3-rc.1"]),
    ("=1", &["1.0.0", "1.9.9+001"], &["2.0.0", "1.9.9-rc"]),
    ("=1.2.3-01a+001", &["1.2.3-01a+002"], &["1.2.3-01A", "1.2.3", "1.2.4-01a"]),
    ("=1.2", &["1.2.0", "1.2.7"], &["1.3.0"]),
    ("<= 1.2", &["1.2.9", "1.0.0"], &["1.3.0"]),
    (">= 1.2, < 1.5", &["1.2.0", "1.4.9"], &["1.1.0", "1.5.0"]),
    // The pre-release rule.
    ("^1.2.3-alpha.2", &["1.2.3-alpha.2", "1.2.3-alpha.10", "1.2.3", "1.3.0"], &["1.2.3-alpha.1", "1.2.4-alpha"]),
    (">=1.2.0-alpha, <2", &["1.2.0-beta", "1.5.0"], &["1.3.0-beta", "1.2.0-0"]),
    ("^1.2.0", &["1.3.0"], &["1.3.0-alpha", "1.2.0-alpha"]),
    ("~1.2.3-beta", &["1.2.3-beta", "1.2.3-rc", "1.2.5"], &["1.2.3-alpha", "1.2.4-rc"]),
];

#[test]
fn cargos_requirement_examples() {
    for (text, yes, no) in CARGO_BOOK {
        let r = req(text);
        for version in *yes {
            assert!(r.matches(&v(version)), "{text} admits {version}");
        }
        for version in *no {
            assert!(!r.matches(&v(version)), "{text} refuses {version}");
        }
    }
}

#[test]
fn requirements_print_as_cargo_writes_them() {
    let shown = [
        ("  >= 1.2 , <1.5.0-rc.1 ", ">=1.2, <1.5.0-rc.1"),
        ("1.2.3", "^1.2.3"),
        ("1.*", "1.*"),
        ("1.2.x", "1.2.*"),
        ("1.*.*", "1.*"),
        ("*", "*"),
        ("X", "*"),
        ("=1.2.3+build", "=1.2.3"),
        ("~0", "~0"),
    ];
    for (text, printed) in shown {
        let r = req(text);
        assert_eq!(format_in!(heap(), "{r}"), printed, "{text:?}");
        assert_eq!(req(printed), r, "{printed:?} parses back");
    }
    let r = req("1.*");
    assert_eq!((r.comparators[0].op, r.comparators[0].minor), (Op::Wildcard, None));
    assert_eq!(req(">=1.*").comparators[0].op, Op::GreaterEq, "an explicit operator stays");
    assert!(req("*").is_star());
}

#[test]
fn requirement_refusals_name_the_offset() {
    assert_eq!(req_err("").what, What::End);
    assert_eq!(req_err("*, <2"), Error { at: 1, part: Part::Requirement, what: What::WildcardNotAlone });
    assert_eq!(req_err("* 1").what, What::AfterWildcard);
    assert_eq!(req_err("1.*.3"), Error { at: 4, part: Part::Patch, what: What::AfterWildcard });
    assert_eq!(
        req_err(">=1 <2"),
        Error { at: 4, part: Part::Requirement, what: What::ExpectedComma('<') }
    );
    assert_eq!(req_err("1.0,"), Error { at: 4, part: Part::Major, what: What::End });
    assert_eq!(req_err("^01").what, What::LeadingZero);
    assert_eq!(req_err("1.2.3 - 2.0").what, What::ExpectedComma('-'));
    let many = joined(&["1"; 33], ",");
    assert_eq!(req_err(&many).what, What::TooManyComparators { most: 32 });
    assert_eq!(req(&joined(&["1"; 32], ",")).comparators.len(), 32);
    let text = format_in!(heap(), "{}", req_err(">=1 <2"));
    assert!(text.contains("byte 4"), "{text}");
}

/// A pre-release identifier of the model: numeric before alphanumeric, each by its own order.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Id {
    Num(u64),
    Alnum(Text),
}

impl fmt::Display for Id {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Id::Num(n) => write!(f, "{n}"),
            Id::Alnum(word) => f.write_str(word),
        }
    }
}

/// Precedence against a model built from tuples and derived orders, and display parsing back.
fn precedence(tape: &Tape, plant: impl Planted<SemverPlant>) -> Result<(), Broken<PrecedenceBroken>> {
    let draw = |tape: &Tape| {
        let nums = [0u64; 3].map(|_| tape.int_in(0u64..=2, "number"));
        let pre = tape.vec(0..=3, "pre", |t| match t.coin("numeric") {
            true => Id::Num(t.int_in(0u64..=20, "number")),
            false => Id::Alnum(Text::from_str_in(&t.text_from("ab-", 1..=3, "word"), heap())),
        });
        let mut text = format_in!(heap(), "{}.{}.{}", nums[0], nums[1], nums[2]);
        if !pre.is_empty() {
            format_into!(&mut text, "-{}", joined(&pre, "."));
        }
        (nums, pre, text)
    };
    let (an, ap, at) = draw(tape);
    let (bn, bp, bt) = draw(tape);
    let (a, b) = (v(&at), v(&bt));
    let model = (an, ap.is_empty(), &ap).cmp(&(bn, bp.is_empty(), &bp));
    let got = a.cmp_precedence_planted(&b, plant);
    if got != model {
        return Err(Broken::Oracle(PrecedenceBroken::Differs { a: at, b: bt, got, model }));
    }
    let printed = format_in!(heap(), "{a}");
    if v(&printed) != a {
        return Err(Broken::Oracle(PrecedenceBroken::Reprinted { text: at, printed }));
    }
    Ok(())
}

/// The precedence oracle's invariants, each its own value (D165: a control names one by
/// pattern).
#[derive(Clone, PartialEq, Eq, Debug)]
enum PrecedenceBroken {
    /// The order of two versions is not the model's.
    Differs { a: Text, b: Text, got: Ordering, model: Ordering },
    /// A version printed and parsed again is another version.
    Reprinted { text: Text, printed: Text },
}

impl fmt::Display for PrecedenceBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PrecedenceBroken::Differs { a, b, got, model } => {
                write!(f, "precedence of {a} and {b} differs from the model: {got:?}, not {model:?}")
            }
            PrecedenceBroken::Reprinted { text, printed } => write!(f, "{text} printed as {printed}, another version"),
        }
    }
}

blaze_sim::plants! {
    /// The bugs planted in precedence, each with the invariant that must catch it.
    enum PrecedencePlant breaks PrecedenceBroken {
        /// Precedence as it is.
        None,
        /// Numeric identifiers compared as text: `11 < 2`, against the model's numbers.
        NumbersAsText => PrecedenceBroken::Differs { .. },
    }
}

impl PrecedencePlant {
    /// The production plant this control plants.
    fn planted(self) -> SemverPlant {
        match self {
            PrecedencePlant::None => SemverPlant::None,
            PrecedencePlant::NumbersAsText => SemverPlant::NumbersAsText,
        }
    }
}

#[test]
fn precedence_matches_the_model() {
    check(Config::cases(600), |tape| precedence(tape, NoPlant));
}

#[test]
fn every_precedence_plant_is_caught_by_its_invariant() {
    controls(Config::cases(600), |tape, plant: PrecedencePlant| precedence(tape, plant.planted()));
}

// The parse's caps (D165): drawn down to their least legal values, each reached.

impl blaze_sim::Limits for Limits {
    const SHIPPED: Limits = Limits::SHIPPED;

    fn draw(tape: &Tape) -> Limits {
        Limits {
            most_len: tape.limit(Limits::SHIPPED.most_len, Limits::SMALLEST.most_len, "most length"),
            most_comparators: tape.limit(
                Limits::SHIPPED.most_comparators,
                Limits::SMALLEST.most_comparators,
                "most comparators",
            ),
        }
    }
}

blaze_sim::points! {
    /// Where the parse's limits simulation has to get.
    enum CapPoint {
        /// A text was refused for passing `most_len`.
        TooLong,
        /// A requirement was refused for passing `most_comparators`.
        TooManyComparators,
    }
}

/// A parse held to its drawn limits: refused for a cap only past that cap, and otherwise read.
#[derive(Clone, PartialEq, Eq, Debug)]
enum CapBroken {
    /// Refused as too long at or under `most_len`.
    LongUnder { len: usize, most: usize },
    /// Refused for its comparators at or under `most_comparators`.
    ManyUnder { count: usize, most: usize },
    /// Read although past a cap, or refused for another reason within both.
    Wrong { text: Text, count: usize, limits: Limits, got: Text },
}

impl fmt::Display for CapBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CapBroken::LongUnder { len, most } => write!(f, "{len} bytes refused as past a cap of {most}"),
            CapBroken::ManyUnder { count, most } => write!(f, "{count} comparators refused as past a cap of {most}"),
            CapBroken::Wrong { text, count, limits, got } => {
                write!(f, "{text:?} ({count} comparators) under {limits:?}: {got}")
            }
        }
    }
}

/// A requirement of one to four comparators, each an operator and a whole version.
fn draw_requirement(tape: &Tape) -> (Text, usize) {
    const OPS: [&str; 8] = ["", "=", ">", ">=", "<", "<=", "~", "^"];
    let comparators = tape.vec(1..=4, "comparators", |t| {
        let op = OPS[t.int_in(0usize..=OPS.len() - 1, "op")];
        let [a, b, c] = [0u8; 3].map(|_| t.int_in(0u64..=12, "number"));
        format_in!(heap(), "{op}{a}.{b}.{c}")
    });
    (joined(&comparators, ", "), comparators.len())
}

fn caps(tape: &Tape) -> Result<(), Broken<CapBroken>> {
    let limits: Limits = tape.limits();
    let (text, count) = draw_requirement(tape);
    let len = text.len();
    let wrong = |got: Text| Broken::Oracle(CapBroken::Wrong { text: text.clone(), count, limits, got });
    match Req::parse_in(&text, limits, heap()) {
        Err(Error { what: What::TooLong { .. }, .. }) => {
            tape.reach(CapPoint::TooLong);
            match len > limits.most_len {
                true => Ok(()),
                false => Err(Broken::Oracle(CapBroken::LongUnder { len, most: limits.most_len })),
            }
        }
        Err(Error { what: What::TooManyComparators { .. }, .. }) => {
            tape.reach(CapPoint::TooManyComparators);
            match count > limits.most_comparators {
                true => Ok(()),
                false => Err(Broken::Oracle(CapBroken::ManyUnder { count, most: limits.most_comparators })),
            }
        }
        Err(error) => Err(wrong(format_in!(heap(), "{error}"))),
        Ok(_) if len > limits.most_len || count > limits.most_comparators => Err(wrong(Text::from_str_in("read", heap()))),
        Ok(_) => Ok(()),
    }
}

#[test]
fn the_parse_holds_each_drawn_cap_and_reaches_it() {
    check(Config::cases(400).must_reach_points(<CapPoint as Point>::IDS), caps);
}
