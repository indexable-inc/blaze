//! Edition policy from the manifest spelling through scope, front2 and native execution.
//! Keep the no-core inputs identical across editions, including the exported C entry.

#[path = "support/assertions.rs"]
pub mod assertions;
#[path = "edition_2026_11/nominal.rs"]
mod nominal;

#[cfg(all(target_arch = "aarch64", target_pointer_width = "64", any(target_os = "macos", target_os = "linux")))]
mod jit {
    use blaze_expand::{ExpandError, ForbiddenMacroKind};
    use blaze_ladder::front2::{body::BodyError, program::Front2Refusal};
    use blaze_ladder::refusal::SourceFile;
    use blaze_ladder::run::{NewFront, OverflowChecks, RunError, run};
    use edition::BlazeEdition;

    const BLAZE: &str = BlazeEdition::Blaze2026_11.manifest();

    fn execute(edition: &str, items: &str, body: &str) -> Result<u8, RunError> {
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

    const DIGITS: &str = "fn digits(a: i32, b: i32) -> i32 { a * 10 + b }";

    #[test]
    fn pipe_insertion_placeholder_and_match() -> Result<(), RunError> {
        let body = "2 |> digits(3) |> digits(4, _) |> match { 63 => 42, _ => 1 }";
        assert_eq!(execute(BLAZE, DIGITS, body)?, 42);
        Ok(())
    }

    #[test]
    fn pipe_hoists_input_once_before_earlier_argument_without_capture() -> Result<(), RunError> {
        // The generated temporary is named pipe. The written pipe must still read 3.
        let body = r#"
            let pipe: i32 = 3;
            let mut trace: i32 = 0;
            let result = { trace = trace * 10 + 1; 2 }
                |> digits({ trace = trace * 10 + 2; pipe + 1 }, _);
            if trace == 12 { result } else { 1 }
        "#;
        assert_eq!(execute(BLAZE, DIGITS, body)?, 42);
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
