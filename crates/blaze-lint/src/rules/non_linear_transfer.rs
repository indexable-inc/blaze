#![blaze::spelling_table = "transfer and handle struct name suffixes checked by non-linear-transfer"]
//! `non-linear-transfer` (`blaze::non_linear_transfer`, deny-by-default): denies raw transfer /
//! streaming / connection handle `struct` types declared without `#[blaze::linear]`, ensuring
//! in-flight network/DMA transfers can never be silently dropped instead of committed or cancelled.
//!
//! Strictly item-local (`whole == split`), `#![no_std]`, `#![forbid(unsafe_code)]`, zero `as` casts.

use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::NonLinearTransfer,
    template: Template::NonLinearTransfer,
    name: "non-linear-transfer",
    lint: "non_linear_transfer",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "non-linear-transfer",
        message: "raw transfer/stream handle struct lacks `#[blaze::linear]`: annotate it with \
                  `#[blaze::linear]` (or wrap `blaze_machine::TransferHandle`) and provide \
                  `#[blaze::consumes]` commit/cancel methods so losing race branches cannot drop \
                  in-flight transfers silently",
    }],
    check,
};

const NON_LINEAR_TRANSFER: u8 = 0;

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let len = view.len();
    let mut i = 0usize;
    // Bounded: advances `i` strictly up to `len`.
    while i < len {
        if let Some(tok) = view.tok(i)
            && !tok.in_attr()
            && !tok.after_dot()
            && !tok.after_colons()
            && view.is_ident(i, "struct")
            && let Some(name) = view.ident(i + 1)
            && is_transfer_handle_name(name)
            && !struct_has_linear_attr(view, i)
            && !is_locally_allowed(view, i, "non_linear_transfer")
        {
            sink.report(view.span(i, i + 1), NON_LINEAR_TRANSFER);
        }
        i += 1;
    }
}

#[inline]
fn is_transfer_handle_name(name: &str) -> bool {
    matches!(
        name,
        "TransferHandle"
            | "StreamHandle"
            | "ConnHandle"
            | "TxHandle"
            | "RxHandle"
            | "SocketHandle"
            | "LeaseHandle"
    ) || name.ends_with("Transfer")
        || name.ends_with("TransferHandle")
        || name.ends_with("StreamHandle")
        || name.ends_with("ConnHandle")
        || name.ends_with("TxHandle")
        || name.ends_with("RxHandle")
        || name.ends_with("SocketHandle")
        || name.ends_with("LeaseHandle")
}

/// Returns `true` if the `struct` at `struct_idx` carries `#[blaze::linear]` or `#[linear]`
/// among its contiguous outer attributes.
fn struct_has_linear_attr(view: &View<'_>, struct_idx: usize) -> bool {
    let mut p = struct_idx;
    // Walk back past visibility (`pub`, `pub(...)`).
    if p > 0 {
        if view.punct(p - 1, b')')
            && let Some(open) = view.opening(p - 1)
            && open > 0
            && view.is_ident(open - 1, "pub")
        {
            p = open - 1;
        } else if view.is_ident(p - 1, "pub") {
            p -= 1;
        }
    }

    // Walk back across contiguous outer `#[...]` attributes.
    while p > 0 {
        let close = p - 1;
        if !view.punct(close, b']') {
            break;
        }
        let Some(open) = view.opening(close) else { break };
        if open == 0 || !view.punct(open - 1, b'#') {
            break;
        }
        let k = open + 1;
        let is_linear = (k + 3 < close
            && view.is_ident(k, "blaze")
            && view.colons(k + 1)
            && view.is_ident(k + 3, "linear")
            && k + 4 == close)
            || (k + 1 == close && view.is_ident(k, "linear"));
        if is_linear {
            return true;
        }
        p = open - 1;
    }
    false
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, none};
    use crate::{Level, Rule, Step, Template};

    const R: Rule = Rule::NonLinearTransfer;

    #[test]
    fn registration_is_deny_by_default() {
        assert!(R.name() == "non-linear-transfer");
        assert!(R.lint() == Some("non_linear_transfer"));
        assert!(Template::NonLinearTransfer.rule() == R);
        for step in [Step::Rust, Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.levels().of(R) == Level::Error);
        }
    }

    #[test]
    fn denies_unmarked_transfer_handles_and_accepts_linear() {
        assert!(
            found(R, "pub struct QuicTransfer { id: u32 }", FILE)
                == [("non-linear-transfer", "struct QuicTransfer")]
        );
        assert!(
            found(R, "struct StreamHandle { fd: u32 }", FILE)
                == [("non-linear-transfer", "struct StreamHandle")]
        );
        assert!(
            found(R, "pub(crate) struct ConnHandle(u64);", FILE)
                == [("non-linear-transfer", "struct ConnHandle")]
        );

        none(
            R,
            &[
                "#[blaze::linear]\npub struct QuicTransfer { id: u32 }",
                "#[blaze::handle]\n#[blaze::linear]\n#[derive(Debug)]\npub struct StreamHandle { fd: u32 }",
                "#[allow(blaze::non_linear_transfer)]\nstruct LegacyTransfer { id: u32 }",
                "struct PacketHeader { len: u16 }",
                "#[test]\nfn t() { struct DummyTransfer; }",
            ],
        );
    }
}
