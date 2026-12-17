//! Keep each loan live across the same unannotated public method call in both editions.

use super::check::check_borrows;
use edition::BlazeEdition;

const SOURCE: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
impl Copy for i32 {}
pub struct State { pub a: i32, pub b: i32 }
impl State {
    pub fn bump_a(&mut self) { self.a = 1; }
    pub(crate) fn relay(&mut self) { self.bump_a(); }
}
fn mutable_b(mut s: State) {
    let held = &mut s.b;
    s.bump_a();
    *held = 42;
}
fn shared_b(mut s: State) -> i32 {
    let held = &s.b;
    s.bump_a();
    *held
}
fn mutable_a(mut s: State) {
    let held = &mut s.a;
    s.bump_a();
    *held = 42;
}
fn transitive(mut s: State) {
    let held = &mut s.b;
    s.relay();
    *held = 42;
}
"#;

#[test]
fn public_receiver_borrows_only_the_written_field() {
    for edition in [BlazeEdition::Blaze2026_11, BlazeEdition::Blaze2027] {
        check_borrows(edition.manifest(), SOURCE, &[
            ("mutable_b", None),
            ("shared_b", None),
            ("mutable_a", Some("E0499")),
            ("transitive", None),
        ]);
    }
}

#[test]
fn legacy_public_receiver_borrows_all_of_self() {
    check_borrows("2024", SOURCE, &[
        ("mutable_b", Some("E0499")),
        ("shared_b", Some("E0502")),
        ("transitive", Some("E0499")),
    ]);
}

#[test]
fn legacy_receiver_inference_uses_parsed_visibility() {
    for (header, expected) in [
        ("#[inline /* ] */] pub fn", Some("E0499")),
        ("pub\u{2028}fn", Some("E0499")),
        ("pub(self) fn", None),
    ] {
        let source = SOURCE.replacen("pub fn", header, 1);
        check_borrows("2024", &source, &[("mutable_b", expected)]);
    }
}
