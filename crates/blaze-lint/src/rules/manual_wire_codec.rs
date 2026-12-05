#![blaze::spelling_table = "integer endianness decoder spellings checked by manual-wire-codec"]
//! `manual-wire-codec` (`blaze::manual_wire_codec`, deny-by-default): denies hand-rolled
//! `u16/u32/u64/u128::from_le_bytes` and `from_be_bytes` wire-header parsers outside
//! `blaze-format-core` (`#![blaze::wire_codec_impl]`), pointing to `#[repr(wire(v1))]` +
//! `Verified<T>`.
//!
//! Strictly item-local (`whole == split`), `#![no_std]`, `#![forbid(unsafe_code)]`, zero `as` casts.

use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{HOST_GLUE, Kind, Module, Sink, View, WIRE_CODEC_IMPL};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::ManualWireCodec,
    template: Template::ManualWireCodec,
    name: "manual-wire-codec",
    lint: "manual_wire_codec",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "manual-wire-codec",
        message: "hand-rolled integer byte decoding (`from_le_bytes`/`from_be_bytes`) outside \
                  `blaze-format-core`: declare a `#[repr(wire(v1))]` wire struct and verify it \
                  once into `Verified<T>` instead (`#[allow(blaze::manual_wire_codec)]` for \
                  audited crypto/hash cores)",
    }],
    check,
};

const MANUAL_WIRE_CODEC: u8 = 0;

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    if view.marked(WIRE_CODEC_IMPL) || view.marked(HOST_GLUE) {
        return;
    }
    let len = view.len();
    let mut i = 0usize;
    // Bounded: advances `i` strictly up to `len`.
    while i + 3 < len {
        if let Some(tok) = view.tok(i)
            && !tok.in_attr()
            && !tok.after_dot()
            && let Some(ty_name) = view.ident(i)
            && is_wire_int_type(ty_name)
            && view.colons(i + 1)
            && let Some(method) = view.ident(i + 3)
            && matches!(method, "from_le_bytes" | "from_be_bytes")
            && !is_locally_allowed(view, i, "manual_wire_codec")
        {
            sink.report(view.span(i, i + 3), MANUAL_WIRE_CODEC);
            i += 4;
            continue;
        }
        i += 1;
    }
}

#[inline]
fn is_wire_int_type(name: &str) -> bool {
    matches!(name, "u16" | "u32" | "u64" | "u128" | "i16" | "i32" | "i64" | "i128")
}

#[cfg(test)]
mod tests {
    use blaze_own::String as OwnString;

    use crate::rules::tests::{FILE, found, none};
    use crate::{
        Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint,
        show_message,
    };

    const R: Rule = Rule::ManualWireCodec;

    #[test]
    fn registration_is_deny_by_default() {
        assert!(R.name() == "manual-wire-codec");
        assert!(Rule::from_name("manual-wire-codec") == Some(R));
        assert!(R.lint() == Some("manual_wire_codec"));
        assert!(Rule::from_lint("manual_wire_codec") == Some(R));
        assert!(Template::ManualWireCodec.rule() == R);
        for step in [Step::Rust, Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.levels().of(R) == Level::Error);
        }
    }

    #[test]
    fn denies_manual_from_le_and_be_bytes_and_names_repr_wire() {
        assert!(
            found(
                R,
                "fn parse_hdr(b: [u8; 4]) -> u32 { u32::from_le_bytes(b) }",
                FILE,
            ) == [("manual-wire-codec", "u32::from_le_bytes")]
        );
        assert!(
            found(
                R,
                "fn parse_be(b: [u8; 8]) -> u64 { u64::from_be_bytes(b) }",
                FILE,
            ) == [("manual-wire-codec", "u64::from_be_bytes")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn p(b: [u8; 2]) -> u16 { u16::from_be_bytes(b) }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let mut msg = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[0], &mut msg);
        assert!(msg.as_str().contains("#[repr(wire(v1))]"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("Verified<T>"), "msg: {}", msg.as_str());

        none(
            R,
            &[
                "#[allow(blaze::manual_wire_codec)]\nfn p(b: [u8; 4]) -> u32 { u32::from_le_bytes(b) }",
                "#[test]\nfn t() { let _ = u32::from_le_bytes([0, 0, 0, 1]); }",
                "fn ok(x: u32) -> [u8; 4] { x.to_le_bytes() }",
            ],
        );

        // Exempt inside `#![blaze::wire_codec_impl]` (`blaze-format-core`).
        let marks = RootMarks::read("#![blaze::wire_codec_impl]\n");
        let codec_scope = marks.scope(Scope::file(TestBits::NONE, false, false));
        assert!(found(R, "fn p(b: [u8; 4]) -> u32 { u32::from_le_bytes(b) }", codec_scope).is_empty());
    }
}
