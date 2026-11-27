//! The class a code-emission refusal is counted under in a survey (run.rs, `RunError::Emit`).
//!
//! A class is one cause: the refusal's variant, and for `Unsupported` the op's name, then the
//! reason the emitter gave. The instruction number, the data row and the function reference's
//! number are left out, so the same cause in two functions (or at two instructions of one) is one
//! class, and two causes behind one variant are two classes. Before this, the class was the
//! `Debug` text cut at its first `{`, which made every `Unsupported` one class whatever its op
//! and reason ("emit: Unsupported"), and every `Signature` one class ("emit: Signature").

use blaze_emit::EmitError;

/// `emit: <variant>[: <op name>][: <reason>]` for one emission refusal; never an instruction,
/// row or place number.
pub(crate) fn emit_class(error: &EmitError) -> Box<str> {
    match *error {
        EmitError::Unsupported { inst: _, op, why } => format!("emit: Unsupported: `{}`: {why}", op.name()),
        EmitError::Signature { why } => format!("emit: Signature: {why}"),
        EmitError::Data { row: _, why } => format!("emit: Data: {why}"),
        EmitError::Record { why } => format!("emit: Record: {why}"),
        EmitError::TooLarge { what } => format!("emit: TooLarge: {what}"),
        EmitError::NoVia { place: _ } => "emit: NoVia".to_owned(),
        // By the reason and the token (a mnemonic, a directive): never the instruction or line.
        EmitError::Asm { inst: _, line: _, why, token } => format!("emit: Asm: {why}: {token}"),
        // By the op and the form legalize names, or the routine: never the instruction number.
        EmitError::Legalize(why) => match why {
            blaze_lir::legalize::LegalizeError::Refused { inst: _, op, what } => format!("emit: Legalize: `{}`: {what}", op.name()),
            blaze_lir::legalize::LegalizeError::NoRoutine(r) => format!("emit: Legalize: the routine `{}` is not bound", r.symbol()),
            blaze_lir::legalize::LegalizeError::Scalable => "emit: Legalize: a scalable vector".to_owned(),
            blaze_lir::legalize::LegalizeError::Full { table } => format!("emit: Legalize: the output's {table} is full"),
            blaze_lir::legalize::LegalizeError::Verify(_) => "emit: Legalize: its output is not LIR".to_owned(),
        },
        // A mid-end pass that fails or breaks verify is a bug in blaze, not a form the emitter
        // does not take: its own class, by the pass and the cause, never counted as unsupported.
        EmitError::Pass { pass, error } => format!("{BUG}: pass `{}` failed: {}", pass.as_str(), simplify_class(error)),
        EmitError::PassBrokeVerify { pass, why } => {
            format!("{BUG}: pass `{}` made a function that is not LIR: {}", pass.as_str(), why.rule)
        }
        // The selector's code not converting into a code record is a bug of that selector.
        EmitError::SelectorRecord { selector, why } => {
            format!("{BUG}: selector `{}` made code that is not a code record: {}", selector.as_str(), record_fault_class(why))
        }
        // The chosen selector refused the function: by the selector, the op where known, and the
        // selector's own reason (a pass inside it failing is still a bug, [`tier_class`]).
        EmitError::Selector { selector, inst: _, op, error } => match op {
            Some(op) => format!("emit: Selector `{}`: `{}`: {}", selector.as_str(), op.name(), tier_class(error)),
            None => format!("emit: Selector `{}`: {}", selector.as_str(), tier_class(error)),
        },
    }
    .into_boxed_str()
}

/// The head of a class for a failure that is a bug in blaze, not a refusal of a form.
const BUG: &str = "emit: BUG";

/// A simplify pass's failure as a class: the cause, without the instruction number.
fn simplify_class(error: blaze_lir::simplify::SimplifyError) -> String {
    match error {
        blaze_lir::simplify::SimplifyError::Build(build) => format!("its builder refused: {}", variant(&build)),
        blaze_lir::simplify::SimplifyError::Verify(why) => format!("its output is not LIR: {}", why.rule),
        blaze_lir::simplify::SimplifyError::Refused { inst: _, what } => what.to_owned(),
    }
}

/// A selector's refusal as a class: the reason, without the instruction, row or place number.
fn tier_class(error: blaze_tier::TierError) -> String {
    match error {
        blaze_tier::TierError::Refused { tier: _, inst: _, what } => what.to_owned(),
        blaze_tier::TierError::NoName { tier: _, of } => format!("no name for a reference of kind {}", variant(&of)),
        blaze_tier::TierError::Machine { tier: _, machine } => {
            format!("does not compile for {:?} on {:?}", machine.arch, machine.os)
        }
        blaze_tier::TierError::Table { tier: _, error } => format!("its table: {}", variant(&error)),
        blaze_tier::TierError::TooLarge { tier: _, what } => format!("too large: {what}"),
        blaze_tier::TierError::Record { tier: _, error } => format!("its record: {}", variant(&error)),
        blaze_tier::TierError::Pass { tier: _, pass, error } => format!("BUG: pass `{pass}` failed: {}", simplify_class(error)),
        blaze_tier::TierError::PassBrokeVerify { tier: _, pass, why } => {
            format!("BUG: pass `{pass}` made a function that is not LIR: {}", why.rule)
        }
    }
}

/// A code-record fault as a class: the part, without the offset or target number.
fn record_fault_class(why: blaze_emit::RecordFault) -> String {
    match why {
        blaze_emit::RecordFault::Frame => "its frame word does not decode".to_owned(),
        blaze_emit::RecordFault::Length { what } => format!("its {what} column is past a record's u32 count"),
        blaze_emit::RecordFault::OutsideName { target: _ } => "an outside target has no name".to_owned(),
        blaze_emit::RecordFault::WordTarget { at: _, target: _ } => "a word names a target past the targets".to_owned(),
        blaze_emit::RecordFault::Reloc { at: _ } => "a relocation is not a pair a record site takes".to_owned(),
    }
}

/// The variant's name of `value` (its `Debug` text up to its first field), so a class holds no
/// block, row or offset number.
fn variant(value: &dyn core::fmt::Debug) -> String {
    let shown = format!("{value:?}");
    shown[..shown.find(['(', ' ', '{']).unwrap_or(shown.len())].to_owned()
}

#[cfg(test)]
mod tests {
    use blaze_emit::EmitError;
    use blaze_lir::Op;

    use super::emit_class;

    /// A survey class is one cause: the variant, the op's name (`Op::name`, blaze-lir op.rs: the
    /// row `Frem = "frem"`) and the emitter's reason, with no instruction or row number. So two
    /// refusals that differ only in where they happened are one class, two that differ in op or
    /// reason are two, and the label never stops at the variant's name (the old `class_of` cut
    /// the `Debug` text at `{` and printed only "Unsupported").
    ///
    /// Expected: `test emit_class::tests::emit_class_names_op_and_reason ... ok`.
    #[test]
    fn emit_class_names_op_and_reason() {
        let at_7 = emit_class(&EmitError::Unsupported { inst: 7, op: Op::Frem, why: "x" });
        assert_eq!(&*at_7, "emit: Unsupported: `frem`: x");
        // The instruction number is not part of the class.
        let at_9 = emit_class(&EmitError::Unsupported { inst: 9, op: Op::Frem, why: "x" });
        assert_eq!(at_7, at_9);
        // Another op is another class.
        let fadd = emit_class(&EmitError::Unsupported { inst: 7, op: Op::Fadd, why: "x" });
        assert_ne!(at_7, fadd);
        assert_eq!(&*emit_class(&EmitError::Signature { why: "a `f128` parameter" }), "emit: Signature: a `f128` parameter");
        assert_eq!(&*emit_class(&EmitError::Data { row: 3, why: "y" }), "emit: Data: y");
        assert_eq!(&*emit_class(&EmitError::Data { row: 4, why: "y" }), "emit: Data: y");
        assert_eq!(&*emit_class(&EmitError::Record { why: "z" }), "emit: Record: z");
        assert_eq!(&*emit_class(&EmitError::TooLarge { what: "the frame" }), "emit: TooLarge: the frame");
        assert_eq!(&*emit_class(&EmitError::NoVia { place: 5 }), "emit: NoVia");
    }

    /// A mid-end pass failing is a bug in blaze: its class starts `emit: BUG`, names the pass and
    /// the cause, and holds no instruction number, so it is never read as an unsupported form.
    ///
    /// Expected: `test emit_class::tests::pass_failure_is_a_bug_class ... ok`.
    #[test]
    fn pass_failure_is_a_bug_class() {
        let at = |inst| {
            emit_class(&EmitError::Pass {
                pass: blaze_emit::MidendPass::ScalarReplace,
                error: blaze_lir::simplify::SimplifyError::Refused { inst, what: "an unmapped operand" },
            })
        };
        assert_eq!(&*at(3), "emit: BUG: pass `scalar_replace` failed: an unmapped operand");
        assert_eq!(at(3), at(8));
    }
}
