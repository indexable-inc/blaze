//! Failures that were read as another answer (the 2026-11-27 sweep of silent fallbacks): each
//! now surfaces as the typed failure it is.
//!
//! - A `macro_rules!` that does not compile is kept with its error once, by its defining item's
//!   key ([`Prepares::keep`]), never kept "as written" and compiled again at every call.
//! - An expansion whose origin column could not be made is refused by the call when its
//!   records are written (`stored_parts`), never stored with no column, which reads back as a
//!   text that keeps none.

use std::format;

use blaze_expand::{DefAt, DefSite, Edition, ExpandError, Export, LocalInner, MacroDefinition, RulesLimit, lex};
use blaze_id::{ContentId, CrateItemKey, ItemKey};

use crate::prepares::{Kept, Prepares};

/// A definition past the rules engine's nesting bound does not compile ([`RulesLimit::Depth`]).
/// It fails with `Kept::Written(def)` back in `Prepares::keep`'s `Err` arm.
#[test]
fn a_definition_that_does_not_compile_is_kept_with_its_error() {
    let bump = blaze_own::testing::bump();
    let alloc = bump.alloc();
    let depth = 1100;
    let text = format!("() => {{ {}{} }}", "(".repeat(depth), ")".repeat(depth));
    let body = lex(&text, Edition::E2021, alloc).expect("the body lexes");
    let at = DefAt {
        site: DefSite { krate: CrateItemKey(ContentId([3; 32])), module: None },
        edition: Edition::E2021,
        export: Export::Exported,
        local_inner: LocalInner::No,
        transparency: None,
    };
    let prepares = Prepares::new_in(bump);
    let item = ItemKey(ContentId([5; 32]));
    let error = match prepares.keep(item, MacroDefinition::rules(body, at)) {
        Kept::Failed { error, .. } => error,
        Kept::Prepared(_) => panic!("a template nested {depth} deep compiled"),
        Kept::Written(_) => panic!("a definition that does not compile was kept as written: every call compiles it again"),
    };
    assert!(matches!(error, ExpandError::RulesBound { bound: RulesLimit::Depth, call: None, .. }), "the depth bound by name: {error:?}");
    match prepares.get(item) {
        Some(Kept::Failed { error: again, .. }) => assert_eq!(again, error, "the one error kept is the one every call answers"),
        _ => panic!("the failed definition is held under its item's key"),
    }
}

/// A column error refuses the write; the two kinds of text that keep no origins store none.
/// It fails with `prepare`'s old `Err(_) => (&[][..], &[][..])` arm back in `stored_parts`.
#[cfg(feature = "records")]
#[test]
fn a_column_that_could_not_be_made_is_refused_not_stored_empty() {
    use blaze_expand::origin_column::ColumnError;
    use crate::expansion_origins::OriginsError;
    use crate::expansion_records::{ExpansionRecordsError, stored_parts};

    let call = ItemKey(ContentId([7; 32]));
    let error = OriginsError::Column { call: Some(call), error: ColumnError::TooLarge { at: 1 } };
    match stored_parts(call, Err(error)) {
        Err(ExpansionRecordsError::Origins { call: refused, error: why }) => {
            assert_eq!(refused, call, "the refusal names the call");
            assert_eq!(why, error, "and the origins error");
        }
        other => panic!("a column that could not be made was stored: {other:?}"),
    }
    for none in [OriginsError::Rewritten { what: "a block's module text" }, OriginsError::Unplaced { call }] {
        assert!(matches!(stored_parts(call, Err(none)), Ok(([], []))), "{none:?} keeps no origins, stored empty");
    }
}
