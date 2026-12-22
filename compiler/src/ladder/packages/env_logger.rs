//! env_logger = { version = "=0.11.13", default-features = false }
//! log = "=0.4.35"
use log::{Level, Log, Record}; use std::io::Write;
fn main() { let l = env_logger::Builder::new().parse_filters("warn,a::b=debug,c=off").format(|b, r| writeln!(b, "{}:{}", r.level(), r.args())).target(env_logger::Target::Stdout).build(); for (t, v) in [("x", Level::Info), ("x", Level::Error), ("a::b::c", Level::Debug), ("c", Level::Error), ("a", Level::Debug)] { let r = Record::builder().target(t).level(v).args(format_args!("m")).build(); println!("{t} {v} {}", l.matches(&r)); } l.log(&Record::builder().target("x").level(Level::Error).args(format_args!("boom")).build()); println!("{:?}", l.filter()); }
