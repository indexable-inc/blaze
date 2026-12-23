pub(crate) use blaze_cli_cmd::test_args::{
    OutputMode, TestArgs, TestSelectionMode, TestTargetFilter, apply_env, parse, parse_pre_dash_selection,
};
use blaze_cli_cmd::test_args::TestArgsError;

impl From<TestArgsError> for crate::CliError {
    fn from(error: TestArgsError) -> Self {
        match error {
            TestArgsError::Usage(message) => Self::Usage(message),
            TestArgsError::UsageText(message) => Self::UsageText(message),
            TestArgsError::Text { what } => Self::Text { what },
        }
    }
}

#[test]
fn test_target_filter_parses_cli_flags_and_matches_targets() {
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::test::expect_ok;

    let words = ["blaze", "test", "--inventory", "-p", "blaze-ladder", "--lib", "--test", "it_a", "--test", "it_b", "--bin", "tool", "--", "poly_canon"];
    let mut world = SimWorld::new(1, Limits::USUAL);
    world.args = words.iter().map(|&s| s.into()).collect();
    let args = expect_ok(Io::simulated(world).need_args());
    let frame = expect_ok(bstd::mem::Frame::with_reserve(1 << 16, bstd::mem::Tag::Other));
    let mut pkgs = blaze_run::guarded::GuardedVec::new_in(frame.arena().alloc());
    let parsed = expect_ok(crate::parse_flags_in(&args, &frame, |p| pkgs.push(p)));
    assert_eq!(pkgs.as_slice(), &["blaze-ladder"]);
    assert_eq!(parsed.select.bin, Some("tool"));
    assert!(parsed.test_inventory);
    assert_eq!(parsed.program.as_slice(), &["poly_canon"]);
    let filter = TestTargetFilter {
        lib: parsed.test_lib,
        doc: parsed.test_doc,
        tests: parsed.test_targets.as_slice(),
        bins: parsed.test_bins.as_slice(),
    };
    assert_eq!(filter, TestTargetFilter { lib: true, doc: false, tests: &["it_a", "it_b"], bins: &["tool"] });
}
