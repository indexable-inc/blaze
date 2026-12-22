//! log = "=0.4.35"
use log::{Level, LevelFilter, Log, Metadata, Record, debug, error, info, log_enabled, warn};
struct L; impl Log for L { fn enabled(&self, m: &Metadata) -> bool { m.level() <= Level::Info } fn log(&self, r: &Record) { if self.enabled(r.metadata()) { println!("{} [{}] {} {:?}", r.level(), r.target(), r.args(), r.line().is_some()); } } fn flush(&self) {} }
fn main() { println!("{}", log::set_logger(&L).is_ok()); log::set_max_level(LevelFilter::Debug); error!("e {}", 1); warn!(target: "t", "w"); info!("i {x}", x = 2); debug!("no"); println!("{} {} {:?}", log_enabled!(Level::Info), log_enabled!(Level::Trace), log::max_level()); println!("{:?} {:?} {}", "WARN".parse::<Level>(), "x".parse::<LevelFilter>().is_err(), Level::Error < Level::Trace); }
