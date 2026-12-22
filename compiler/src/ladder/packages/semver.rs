//! semver = "=1.0.27"
use semver::{BuildMetadata, Prerelease, Version, VersionReq};
fn main() {
    let mut all: Vec<Version> = ["1.0.0", "1.0.0-alpha.1", "0.9.12", "1.0.0-alpha.beta", "2.1.0+build.7", "1.0.0-rc.1", "1.0.0-alpha"].iter().map(|v| v.parse().unwrap()).collect();
    all.sort();
    println!("{}", all.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(" < "));
    for req in ["^1.0", ">=0.9, <1.0.0", "~1.0.0-alpha", "*", "=2.1.0", "1.*"] {
        let r = VersionReq::parse(req).unwrap();
        println!("{r}: {:?}", all.iter().filter(|v| r.matches(v)).map(|v| v.to_string()).collect::<Vec<_>>());
    }
    for bad in ["1.0", "01.0.0", "1.0.0-", "a.b.c", "1.0.99999999999999999999"] { println!("{}", Version::parse(bad).unwrap_err()); }
    let v = Version { major: 3, minor: 1, patch: 4, pre: Prerelease::new("a-longer-prerelease.15").unwrap(), build: BuildMetadata::EMPTY };
    println!("{v} {v:?} {}", v.pre.clone() == v.pre);
}
