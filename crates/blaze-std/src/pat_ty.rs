//! Exact semantic version patterns compared with finite sets.

use crate::pattern_domain::{PatternDomain, Semver, SemverDomain};

const VERSIONS: [Semver; 3] = [
    Semver::new(1, 1, 1),
    Semver::new(1, 2, 2),
    Semver::new(3, 4, 5),
];
const LEGACY_VERSIONS: [Semver; 2] = [Semver::new(1, 1, 1), Semver::new(1, 2, 2)];

#[test]
fn exact_version_unions_preserve_gaps_and_subset_membership() {
    let all = SemverDomain::parse("=1.1.1 || =1.2.2 || =3.4.5").unwrap();
    let legacy = SemverDomain::parse("=1.1.1 || =1.2.2").unwrap();
    assert!(SemverDomain::is_subset(&legacy, &all));
    assert!(!SemverDomain::is_subset(&all, &legacy));

    for version in VERSIONS.into_iter().chain([Semver::new(1, 1, 2), Semver::new(2, 0, 0)]) {
        assert_eq!(SemverDomain::matches(&all, &version), VERSIONS.contains(&version));
        assert_eq!(SemverDomain::matches(&legacy, &version), LEGACY_VERSIONS.contains(&version));
    }
}
