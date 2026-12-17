//! Edition policy from the manifest spelling through scope, front2 and native execution.
//! Keep the no-core inputs identical across editions, including the exported C entry.

#[path = "support/assertions.rs"]
pub mod assertions;
#[path = "edition_2026_11/nominal.rs"]
mod nominal;
#[path = "edition_2026_11/check.rs"]
mod check;
#[path = "edition_2026_11/const_purity_async_proof.rs"]
mod const_purity_async_proof;
#[path = "edition_2026_11/drop_with.rs"]
mod drop_with;
#[path = "edition_2026_11/effects.rs"]
mod effects;
#[path = "edition_2026_11/imports.rs"]
mod imports;
#[path = "edition_2026_11/named_args.rs"]
mod named_args;
#[path = "edition_2026_11/native.rs"]
mod native;
#[path = "edition_2026_11/syntax.rs"]
mod syntax;
#[path = "edition_2026_11/unified_pl_2040.rs"]
mod unified_pl_2040;
#[path = "edition_2026_11/views.rs"]
mod views;

#[cfg(all(target_arch = "aarch64", target_pointer_width = "64", any(target_os = "macos", target_os = "linux")))]
mod jit {
    use blaze_expand::{ExpandError, ForbiddenMacroKind};
    use blaze_ladder::front2::{body::BodyError, program::Front2Refusal};
    use blaze_ladder::refusal::SourceFile;
    use blaze_ladder::run::{NewFront, OverflowChecks, RunError, run};
    use edition::BlazeEdition;

    const BLAZE: &str = BlazeEdition::Blaze2026_11.manifest();

    pub(super) fn execute(edition: &str, items: &str, body: &str) -> Result<u8, RunError> {
        let text = format!(r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {{}}
#[lang = "copy"] trait Copy {{}}
impl Copy for i32 {{}}
impl Copy for bool {{}}
{items}
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {{ {body} }}
"#);
        let files = [SourceFile { path: "src/main.rs", text: &text }];
        let front = NewFront { package: "edition_test", edition, shelf: None, overflow: OverflowChecks::Off };
        run(&files, "src/main.rs", None, front, blaze_own::testing::heap().shared())
    }

    const CLEAR_BITS: &str = "fn clear_bits(value: i32, mask: i32) -> i32 { value & !mask }";

    #[test]
    fn pipe_insertion_placeholder_and_match() -> Result<(), RunError> {
        // Clear bits 0 and 1 from 15, then clear the resulting mask (12) from 46.
        let body = "15 |> clear_bits(mask: 3) |> clear_bits(value: 46, mask: _) |> match { 34 => 42, _ => 1 }";
        assert_eq!(execute(BLAZE, CLEAR_BITS, body)?, 42);
        Ok(())
    }

    #[test]
    fn pipe_hoists_input_once_before_earlier_argument_without_capture() -> Result<(), RunError> {
        // The generated temporary is named pipe. The written pipe must still read 3.
        let body = r#"
            let pipe: i32 = 3;
            let mut trace: i32 = 0;
            let result = { trace = if trace == 0 { 1 } else { 3 }; 4 }
                |> clear_bits(value: {
                    trace = if trace == 1 { 2 } else { 3 };
                    if pipe == 3 { 46 } else { 0 }
                }, mask: _);
            if trace == 2 { result } else { 1 }
        "#;
        assert_eq!(execute(BLAZE, CLEAR_BITS, body)?, 42);
        Ok(())
    }

    #[test]
    fn chained_postfix_match_uses_previous_result() -> Result<(), RunError> {
        let body = r#"
            let x: i32 = 7;
            x.match { 7 => 40, _ => 0 }.match { 40 => 42, _ => 1 }
        "#;
        assert_eq!(execute(BLAZE, "", body)?, 42);
        Ok(())
    }

    #[test]
    fn forbidden_item_expansion_cannot_disappear_before_main() -> Result<(), RunError> {
        let items = "macro_rules! emit { () => { fn extra() {} } } emit!();";
        assert_eq!(execute("2024", items, "42")?, 42);
        let result = execute(BLAZE, items, "42");
        assert!(matches!(&result, Err(RunError::Front2(Front2Refusal::ItemMacro {
            error: ExpandError::MacrosForbiddenInBlazeEdition {
                edition: BlazeEdition::Blaze2026_11, kind: ForbiddenMacroKind::MacroRules,
            }, ..
        }))), "{result:?}");
        Ok(())
    }

    #[test]
    fn named_and_body_local_macros_follow_calling_edition() -> Result<(), RunError> {
        let definition = "macro_rules! answer { () => { 42 } }";
        let call = "let n = answer!(); n";
        let local = format!("{definition} {call}");
        for (items, body) in [(definition, call), ("", local.as_str())] {
            assert_eq!(execute("2024", items, body)?, 42);
            let result = execute(BLAZE, items, body);
            let Err(RunError::Front2(Front2Refusal::Lower(BodyError::Calls { errors, .. }))) = &result else {
                panic!("expected a refusal at answer!() in {body}, got {result:?}");
            };
            assert!(errors.iter().any(|e| e.path.as_ref() == "answer"
                && e.why.contains("MacrosForbiddenInBlazeEdition")), "{errors:?}");
        }
        Ok(())
    }
}
