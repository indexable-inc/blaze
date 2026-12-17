//! Reverse completion order exercises the public split/outline path. Output parity alone
//! cannot detect a lost fan-out: the one-chunk plant below must fail the same phase oracle.

use core::cell::Cell;

use blaze_own::{Alloc, SharedAlloc, cap::String, testing::heap};
use crate::scratch::{Guarded, guard};
use blaze_surface::{Edition, ItemIndex, Range};

use crate::{Bodies, Extensions, OutlinePar, file_items};

#[derive(Clone, Copy, Debug, Default)]
struct Phase {
    jobs: usize,
    callbacks: usize,
}

/// No OS scheduling or timing assumptions: every batch completes from last job to first.
/// A fresh driver is used for each public call so splitting and outlining have separate counts.
struct Reverse {
    entered: Cell<usize>,
    phases: [Cell<Phase>; 2],
}

impl Reverse {
    fn new() -> Self {
        Self {
            entered: Cell::new(0),
            phases: [Cell::new(Phase::default()), Cell::new(Phase::default())],
        }
    }

    fn fans_out_both_phases(&self) -> bool {
        self.entered.get() == 2 && self.phases.iter().all(|phase| {
            let phase = phase.get();
            phase.jobs > 1 && phase.callbacks == phase.jobs
        })
    }
}

impl OutlinePar for Reverse {
    fn shared_alloc(&self) -> SharedAlloc<'_> {
        heap().shared()
    }

    fn for_each_mut<T: Send>(
        &self,
        jobs: &mut [T],
        work: impl Fn(&mut T, Alloc<'_>) + Sync,
    ) {
        let phase = self.entered.get();
        assert!(phase < self.phases.len(), "unexpected third scheduling phase");
        self.entered.set(phase + 1);
        let mut observed = Phase { jobs: jobs.len(), callbacks: 0 };
        for job in jobs.iter_mut().rev() {
            work(job, heap().alloc());
            observed.callbacks += 1;
        }
        self.phases[phase].set(observed);
    }
}

fn assert_ranges(text: &str, ranges: &[Range]) -> Result<(), std::string::String> {
    let mut end = 0;
    for range in ranges {
        assert_eq!(range.start, end, "ranges must cover the source without gaps");
        assert!(range.start <= range.end);
        assert!(text.is_char_boundary(usize::try_from(range.start).map_err(|err| std::format!("{err}"))?));
        assert!(text.is_char_boundary(usize::try_from(range.end).map_err(|err| std::format!("{err}"))?));
        end = range.end;
    }
    assert_eq!(usize::try_from(end), Ok(text.len()));
    Ok(())
}

fn assert_parity(
    text: &str,
    serial: &file_items::Outline<'_>,
    parallel: &file_items::Outline<'_>,
    alloc: Alloc<'_>,
) -> Result<(), std::string::String> {
    assert_eq!(parallel, serial, "all outline columns, including errors and messages");
    assert_eq!(parallel.surface(), serial.surface());
    // Outline::eq deliberately excludes topology; compare its encoding and navigation too.
    assert_eq!(parallel.topology(), serial.topology());
    assert_eq!(usize::try_from(parallel.topology().len()), Ok(parallel.len()));
    for (at, item) in (0..parallel.topology().len()).zip(parallel.items()) {
        let at = ItemIndex(at);
        assert_eq!(parallel.parent(at), item.parent);
        assert_eq!(parallel.parent(at), serial.parent(at));
        assert_eq!(parallel.first_child(at), serial.first_child(at));
        assert_eq!(parallel.next_sibling(at), serial.next_sibling(at));
        assert_eq!(parallel.subtree_size(at), item.end.0 - at.0);
        assert_eq!(parallel.depth(at), serial.depth(at));
        assert_eq!(parallel.names_digest(at), serial.names_digest(at));
        assert!(parallel.children(Some(at)).eq(serial.children(Some(at))));
    }
    assert!(parallel.children(None).eq(serial.children(None)));
    let file = crate::part_digest(text.as_bytes());
    let expected = serial.to_file_items(text, file, alloc)
        .map_err(|err| std::format!("serial FileItems: {err:?}"))?;
    let actual = parallel.to_file_items(text, file, alloc)
        .map_err(|err| std::format!("parallel FileItems: {err:?}"))?;
    assert_eq!(&actual[..], &expected[..], "serialized FileItems must be byte-identical");
    Ok(())
}

fn check_case(text: &str, edition: Edition, bodies: Bodies, extensions: Extensions, chunks: &[usize]) -> Result<(), std::string::String> {
    let alloc = heap().alloc();
    let serial = file_items::outline_with_extensions(text, edition, bodies, extensions, alloc);
    let serial_ranges = with alloc = alloc { crate::split_top_level(text) };
    assert_ranges(text, &serial_ranges)?;
    for &chunks in chunks {
        let split_driver = Reverse::new();
        let split = with alloc = alloc { crate::split_top_level_par(text, chunks, &split_driver) };
        assert_eq!(&split[..], &serial_ranges[..], "split parity with {chunks} chunks");
        assert_ranges(text, &split)?;

        let driver = Reverse::new();
        let (parallel, ranges) = with alloc = alloc {
            super::outline_parallel_with_ranges(text, edition, bodies, extensions, chunks, &driver)
        };
        assert_eq!(&ranges[..], &serial_ranges[..], "outline returned the serial ranges");
        assert_ranges(text, &ranges)?;
        assert_parity(text, &serial, &parallel, alloc)?;
    }
    let driver = Reverse::new();
    let parallel = with alloc = alloc { super::outline_parallel(text, edition, bodies, extensions, 7, &driver) };
    assert_parity(text, &serial, &parallel, alloc)?;
    Ok(())
}

#[test]
fn trailing_trivia_at_a_part_boundary_allows_assembly() -> Result<(), std::string::String> {
    let first = "fn first() {} /* trailing { } */ // comment\n  ";
    let text = concat!("fn first() {} /* trailing { } */ // comment\n  ", "fn second() {}");
    let split = u32::try_from(first.len()).map_err(|err| std::format!("{err}"))?;
    let end = u32::try_from(text.len()).map_err(|err| std::format!("{err}"))?;
    let ranges = [Range::new(0, split), Range::new(split, end)];
    let alloc = heap().alloc();
    let serial = file_items::outline(text, Edition::E2024, alloc);
    let parallel = with alloc = alloc {
        super::try_outline_parts(
            text, Edition::E2024, Bodies::Skipped, Extensions::NONE, 2, &Reverse::new(), &ranges,
        )
    }
    .ok_or("trivia after a complete item is safe at a cut")?;
    assert_parity(text, &serial, &parallel, alloc)?;
    Ok(())
}

fn huge_function<'a>() -> Guarded<'a, String> using alloc: Alloc<'a> {
    let mut text = guard(String::from_str("fn huge() {\n"), alloc);
    // Unindented lines deliberately attract speculative starts inside the body.
    for _ in 0..10_000 {
        text.push_str("let café = r##\"} ; fn decoy() {} 🦀\"##;\n");
    }
    text.push_str("}\n");
    text
}

fn large_file<'a>() -> Guarded<'a, String> using alloc: Alloc<'a> {
    let mut text = guard(String::from_str(concat!(
        "//! Unicode crate docs: λ 🦀\n#![no_std]\n#![allow(dead_code)]\n",
        "use core::{fmt, mem as memory};\n",
        "macro_rules! make { ($name:ident) => { fn $name() {} }; }\n",
        "make!(generated);\n",
        "pub struct Packet { pub value: u8 }\n",
        "impl Packet { pub fn new() -> Self { Self { value: 0 } } }\n",
        "mod outer { #![allow(unused)] mod inner { pub fn 同名() {} }\n",
        "fn duplicate() {} fn duplicate() {} }\n",
    )), alloc);
    for _ in 0..600 {
        // Same sibling key on both sides of every possible assembly boundary.
        text.push_str(concat!(
            "/// Item docs with braces { } and Unicode é\n",
            "#[cfg_attr(any(), inline)]\n#[doc(alias = \"λ\")]\n",
            "pub fn duplicate() { let s = r###\"\n",
            "fn fake() {} /* not a comment */ ; 🦀\n",
            "\"###; let _ = s; }\n",
        ));
    }
    let huge = huge_function();
    text.push_str(huge.as_str());

    text.push_str("mod tail { pub use super::Packet; fn duplicate() {} }\n");
    text
}

#[test]
fn large_file_is_identical_in_reverse_completion_order_and_really_fans_out() -> Result<(), std::string::String> {
    let alloc = heap().alloc();
    let text = with alloc = alloc { large_file() };
    let serial = file_items::outline(&text, Edition::E2024, alloc);
    assert!(serial.errors().is_empty(), "{:?}", serial.errors());
    assert!(serial.children(None).count() > 600);
    assert!(serial.items().iter().any(|item| item.disambiguator >= 599));
    for bodies in [Bodies::Skipped, Bodies::Parsed] {
        check_case(&text, Edition::E2024, bodies, Extensions::NONE, &[1, 2, 7, 32])?;
        let driver = Reverse::new();
        let parallel = with alloc = alloc {
            super::outline_parallel(
                &text, Edition::E2024, bodies, Extensions::NONE, 32, &driver,
            )
        };
        assert!(driver.fans_out_both_phases(), "both scanning and outlining must fan out: {:?}",
            [driver.phases[0].get(), driver.phases[1].get()]);
        let expected = file_items::outline_with(&text, Edition::E2024, bodies, alloc);
        assert_parity(&text, &expected, &parallel, alloc)?;
    }
    Ok(())
}

#[test]
fn serial_scheduling_plant_keeps_bytes_but_is_rejected_by_the_fan_out_oracle() -> Result<(), std::string::String> {
    let alloc = heap().alloc();
    let text = with alloc = alloc { large_file() };
    let expected = file_items::outline(&text, Edition::E2024, alloc);
    let healthy = Reverse::new();
    let good = with alloc = alloc {
        super::outline_parallel(
            &text, Edition::E2024, Bodies::Skipped, Extensions::NONE, 32, &healthy,
        )
    };
    assert_parity(&text, &expected, &good, alloc)?;
    assert!(healthy.fans_out_both_phases());

    // Plant the scheduling regression at the real entry point, preserving all parse work.
    let planted = Reverse::new();
    let bad = with alloc = alloc {
        super::outline_parallel(
            &text, Edition::E2024, Bodies::Skipped, Extensions::NONE, 1, &planted,
        )
    };
    assert_parity(&text, &expected, &bad, alloc)?;
    assert!(!planted.fans_out_both_phases(), "byte parity must not mask serial scheduling");
    Ok(())
}

#[test]
fn speculative_starts_inside_tokens_preserve_utf8_and_real_cuts() -> Result<(), std::string::String> {
    let alloc = heap().alloc();
    for (open, line, close) in [
        ("const RAW: &str = r###\"\n", "fn decoy_λ() { } ; 🦀\n", "\"###;\n"),
        ("/* outer block comment\n", "fn decoy_λ() { /* nested */ } ; 🦀\n", "*/\n"),
        ("const COOKED: &str = \"\n", "fn decoy_λ() {} ; 🦀\n", "\";\n"),
    ] {
        let mut text = with alloc = alloc { guard(String::from_str(open), alloc) };
        with alloc = alloc {
            for _ in 0..128 { text.push_str(line); }
        }
        let token_end = text.len();
        with alloc = alloc { text.push_str(close); text.push_str("fn real_é() {}\n"); }
        let starts = with alloc = alloc { crate::chunk_starts(&text, 16) };
        let mut inside = false;
        for &start in starts.iter() {
            let start = usize::try_from(start).map_err(|err| std::format!("{err}"))?;
            inside |= (open.len()..token_end).contains(&start);
            assert!(text.is_char_boundary(start));
        }
        assert!(inside, "fixture must actually start a speculative scan inside a token");
        for bodies in [Bodies::Skipped, Bodies::Parsed] {
            check_case(&text, Edition::E2024, bodies, Extensions::NONE, &[0, 1, 2, 16, 257])?;
        }

    }
    Ok(())
}

#[test]
fn inner_attributes_errors_empty_and_single_huge_items_keep_serial_semantics() -> Result<(), std::string::String> {
    let cases = [
        "",
        " \n// only trivia é 🦀\n/* nested /* comment */ */\n",
        "//! Only documentation\n#![no_std]\n#![allow(unused)]\n",
        "//! leading docs\n#![no_std]\n#![cfg(all())]\n#[inline]\nfn é() {}\nfn λ() {}\n",
        "fn before() {}\n#![no_std]\n//! misplaced inner docs\nfn after() {}\n",
        "const BEFORE: u8 = 0;\n#![allow(unused)]\nfn after() {}\n",
        "mod m { #![allow(unused)] fn f() {} #![no_std] fn g() {} }\nfn tail() {}\n",
        "const BAD: u8 = ;\nfn recovered() {}\nstruct Broken { field: }\nfn tail() {}\n",
        "fn broken( {\nfn swallowed() {}\n",
        "fn body() { let x = ; }\nfn sibling() {}\n",
        "const RAW: &str = r###\"unterminated 🦀\nfn fake() {}\n",
        "fn good() {}\n/* unclosed /* nested */\n",
        "#[cfg(\nfn incomplete() {}\n",
        "fn r#type() { let café = '🦀'; let text = \"é\\nλ\"; }\nfn 同名() {}\n",
    ];
    for edition in [Edition::E2015, Edition::E2021, Edition::E2024] {
        for bodies in [Bodies::Skipped, Bodies::Parsed] {
            for text in cases {
                check_case(text, edition, bodies, Extensions::NONE, &[0, 1, 2, 9])?;
            }
        }
    }
    let alloc = heap().alloc();
    let malformed = file_items::outline("const BAD: u8 = ;\n", Edition::E2024, alloc);
    assert!(!malformed.errors().is_empty(), "the malformed fixture must reach error recovery");
    let bad_body = "fn body() { let x = ; }\nfn sibling() {}\n";
    let skipped = file_items::outline_with(bad_body, Edition::E2024, Bodies::Skipped, alloc);
    let parsed = file_items::outline_with(bad_body, Edition::E2024, Bodies::Parsed, alloc);
    assert!(skipped.errors().is_empty(), "plain skipped body stays unread");
    assert!(!parsed.errors().is_empty(), "parsed mode must inspect the malformed body");
    let huge = with alloc = alloc { huge_function() };
    for bodies in [Bodies::Skipped, Bodies::Parsed] {
        check_case(&huge, Edition::E2024, bodies, Extensions::NONE, &[0, 1, 2, 32])?;
    }
    Ok(())
}

#[test]
fn explicit_extensions_and_leading_extension_attributes_survive_assembly() -> Result<(), std::string::String> {
    let extensions = Extensions::UNIQ.with(Extensions::RECORDS);
    let extended = concat!(
        "//! Extension crate\n#![blaze::uniq]\n#![blaze::records]\n",
        "fn first(ui: &uniq Ui, p: { name: &str, depth: u32 = 0 }) {}\n",
        "mod nested { fn second(ui: &uniq Ui) {} }\n",
        "fn last(p: { open: bool = false }) {}\n",
    );
    let alloc = heap().alloc();
    let serial = file_items::outline_with_extensions(
        extended, Edition::E2024, Bodies::Skipped, extensions, alloc,
    );
    assert!(serial.errors().is_empty(), "{:?}", serial.errors());
    assert_eq!(serial.extensions(), extensions);
    for bodies in [Bodies::Skipped, Bodies::Parsed] {
        check_case(extended, Edition::E2024, bodies, extensions, &[0, 1, 2, 7])?;
        check_case(
            "#![feature(blaze_verify)]\nfn first() {}\nfn last() { ghost { 1 } proof {} }",
            Edition::E2024, bodies, Extensions::NONE, &[1, 2, 7],
        )?;
        // Explicit NONE must match the serial parser even when attributes name extensions.
        check_case(extended, Edition::E2024, bodies, Extensions::NONE, &[1, 7])?;
        for extensions in [Extensions::UNIQ, Extensions::RECORDS, Extensions::BLAZE_2027] {
            check_case("fn a() {}\nfn b() {}\n", Edition::E2024, bodies, extensions, &[1, 7])?;
        }
    }
    Ok(())
}
