//! version_check = "=0.9.5"
use version_check::{Channel, Date, Version};
fn main() { for s in ["1.68.2", "1.71.0-nightly", "1.2.3-beta.4", "x", "1", "1.99999.0", "0.0.0"] { println!("{s} {:?} {:?}", Version::parse(s).map(|v| (v.to_string(), v.to_mmp(), v.at_least("1.3.0"), v.exactly("1.68.2"))), Channel::parse(s).map(|c| (c.to_string(), c.supports_features()))) } println!("{:?} {:?}", Date::parse("2023-02-09").map(|d| (d.to_string(), d.at_least("2022-12-31"))), Date::parse("2023")); }
