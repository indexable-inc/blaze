//! dunce = "=1.0.5"
fn main() { println!("{:?} {:?}", dunce::simplified(std::path::Path::new(r"\\?\C:\x")), dunce::canonicalize("/dev/../dev/null").unwrap()); }
