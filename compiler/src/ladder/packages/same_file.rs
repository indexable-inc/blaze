//! same-file = "=1.0.6"
fn main() { println!("{:?} {:?}", same_file::is_same_file("/", "/usr/..").ok(), same_file::is_same_file("/", "/usr").ok()); println!("{:?}", same_file::Handle::from_path("/none/here").map(|_| ()).map_err(|e| e.kind())); }
