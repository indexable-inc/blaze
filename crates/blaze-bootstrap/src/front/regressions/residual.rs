//! Exercise both arms of a source-level `?` through bootstrap's own checker and evaluator.

use blaze_consteval::{Codes, ConstWorld, Layouts, Limits, value_of};
use blaze_typeck::const_try::is_const_try_discharged;
use blaze_typeck::typed_body::const_eval_seam::{ConstTryKind, ConstTryPayload};
use blaze_typeck::{List, PortableTys};

use super::super::WorldLayoutFacts;
use super::{item, with_world};
use crate::{must_ok, must_some};

fn check_try(source: &'static str, expected: u128, kind: ConstTryKind, payload: ConstTryPayload) {
    with_world(source, true, |world| {
        let good = item(world, "GOOD");
        let bad = item(world, "BAD");
        let mut ground = PortableTys::new_in(world.alloc);
        let mut layouts = Layouts::new_in(world.alloc);
        let mut codes = Codes::new_in(world.alloc);
        must_ok(
            world.eval_const_settled(good, List::EMPTY, &mut ground, &mut layouts, &mut codes),
            "evaluate GOOD",
        );
        assert_eq!(world.const_store.scalar_bits.get(&good).copied(), Some(expected));

        // GOOD settled the shared branch body. Ask the evaluator directly for BAD
        // so we can inspect the typed failure before the driver formats it.
        must_ok(world.ensure_body_checked(bad, &mut ground, &mut layouts, &mut codes), "check BAD");
        let facts = WorldLayoutFacts::new(world, world.alloc);
        let bad_expr = match kind {
            ConstTryKind::OptionNone => {
                assert_eq!(facts.option_adt(), Some(item(world, "Option")));
                "Option::None?"
            }
            ConstTryKind::ResultErr => {
                assert_eq!(facts.result_adt(), Some(item(world, "Result")));
                "result::Result::Err(42)?"
            }
        };
        let Err(err) = value_of(
            &facts, &mut layouts, &mut codes, bad, List::EMPTY, &mut ground, Limits::DEFAULT, world.alloc,
        ) else {
            panic!("expected a discharged residual");
        };
        let Some(failure) = err.as_const_try_failure() else { panic!("unexpected refusal: {err}") };
        assert_eq!((failure.kind, failure.payload), (kind, payload));
        let entry = must_some(world.checked_bodies.get(&bad), "checked initializer");
        let body = entry.body_view();
        assert!(is_const_try_discharged(&body, &entry.checked, body.root));
        assert_eq!(failure.expr_index, body.root.0);
        let at = must_some(err.at, "residual location");
        assert_eq!(at.body, bad);
        assert_eq!((failure.span_start, failure.span_end), (at.range.start, at.range.end));
        assert_eq!(entry.text.get(crate::index(at.range.start)..crate::index(at.range.end)), Some(bad_expr));
    });
}

#[test]
fn const_option_question_mark() {
    check_try(r#"
        #![no_core]
        enum Option { #[lang = "Some"] Some(u32), #[lang = "None"] None }
        enum Flow { #[lang = "Continue"] Continue(u32), #[lang = "Break"] Break(Option) }
        #[lang = "branch"]
        fn branch(value: Option) -> Flow {
            match value {
                Option::Some(n) => Flow::Continue(n),
                Option::None => Flow::Break(Option::None),
            }
        }
        const GOOD: u32 = Option::Some(19)?;
        const BAD: u32 = Option::None?;
    "#, 19, ConstTryKind::OptionNone, ConstTryPayload::None);
}

#[test]
fn const_result_question_mark() {
    check_try(r#"
        #![no_core]
        pub mod result { pub enum Result { Ok(u32), Err(i32) } }
        enum Flow { #[lang = "Continue"] Continue(u32), #[lang = "Break"] Break(result::Result) }
        #[lang = "branch"]
        fn branch(value: result::Result) -> Flow {
            match value {
                result::Result::Ok(n) => Flow::Continue(n),
                result::Result::Err(e) => Flow::Break(result::Result::Err(e)),
            }
        }
        const GOOD: u32 = result::Result::Ok(73)?;
        const BAD: u32 = result::Result::Err(42)?;
    "#, 73, ConstTryKind::ResultErr, ConstTryPayload::Int(42));
}
