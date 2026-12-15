use blaze_lint_defs::LintSet;
use blaze_own::{DropWith, LinearGuard, cap::Vec};

use crate::{
    ActiveLintMask, Findings, RuleSet, Scope, TestBits, Unit, Wave1Options, lint_with_wave1,
};

#[path = "wave2_correctness_tests.rs"]
mod correctness;
#[path = "wave2_attr_tests.rs"]
mod attr;
#[path = "wave2_expr_tests.rs"]
mod expr;
#[path = "wave2_rustc_tests.rs"]
mod rustc;

fn check(name: &str, positive: &str, negative: &[&str]) {
    let id = blaze_lint_defs::lint(name).expect("canonical lint").id();
    assert!(crate::wave2::IDS.contains(&id), "{name}");
    let mut selected = LintSet::of(&[id]);
    let active = ActiveLintMask::from_set(&selected);
    assert!(selected.remove(id));
    let disabled = ActiveLintMask::from_set(&selected);
    assert!(disabled.is_empty());

    let alloc = blaze_own::testing::heap().alloc();
    let mut syntax = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
    let mut findings = Findings::new_in(alloc);
    for (text, active, expected) in [(positive, active, 1), (positive, disabled, 0)]
        .into_iter()
        .chain(negative.iter().map(|&text| (text, active, 0)))
    {
        syntax.clear();
        let unit = Unit { text, holes: &[], scope: Scope::file(TestBits::NONE, false, false) };
        lint_with_wave1(
            &RuleSet::only(&[]), &unit, Wave1Options { active }, alloc, &mut findings, &mut syntax,
        ).unwrap();
        assert_eq!(syntax.len(), expected, "{name} on {text:?}: {:?}", syntax.as_slice());
        for finding in &syntax[..] {
            assert_eq!(finding.lint, id);
            assert!(!finding.range.of(text).is_empty());
        }
    }

    // Keep Wave 2 active so this also exercises dispatch with just this lint disabled.
    let other = crate::wave2::IDS.iter().copied().find(|&other| other != id).unwrap();
    assert!(selected.insert(other));
    syntax.clear();
    let unit = Unit { text: positive, holes: &[], scope: Scope::file(TestBits::NONE, false, false) };
    let active = ActiveLintMask::from_set(&selected);
    lint_with_wave1(
        &RuleSet::only(&[]), &unit, Wave1Options { active }, alloc, &mut findings, &mut syntax,
    ).unwrap();
    assert!(syntax.iter().all(|finding| finding.lint != id), "disabled {name}: {:?}", syntax.as_slice());
}

#[test]
fn all_wave2_lints_are_active_when_selected() {
    let covered = [correctness::COVERED, attr::COVERED, expr::COVERED, rustc::COVERED];
    for (index, &id) in crate::wave2::IDS.iter().enumerate() {
        assert!(!crate::wave2::IDS[..index].contains(&id), "duplicate Wave 2 lint {id:?}");
        assert!(!crate::wave1::IDS.contains(&id), "Wave 1 also emits {id:?}");
        assert_eq!(
            covered.iter().flat_map(|group| group.iter()).filter(|&&test| test == id).count(),
            1,
            "expected one test fixture registration for {:?}",
            id.lint().name,
        );
        assert!(ActiveLintMask::LINTS.contains(id));
        assert_eq!(ActiveLintMask::from_set(&LintSet::of(&[id])).waves(), (false, true));
    }
    assert_eq!(covered.iter().map(|group| group.len()).sum::<usize>(), crate::wave2::IDS.len());
}
