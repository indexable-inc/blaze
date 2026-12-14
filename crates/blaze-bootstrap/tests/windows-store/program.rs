//! Use a normal Rust entry point and the OS facilities needed by a cold store.
use std::os::windows::fs::OpenOptionsExt as _;

#[link(name = "user32", kind = "dylib")]
unsafe extern "system" {}

unsafe extern "system" {
    fn GetSystemMetrics(index: i32) -> i32;
}

fn main() {
    // SAFETY: SM_CXSCREEN takes no pointers and may return zero without a display.
    assert!(unsafe { GetSystemMetrics(0) } >= 0);
    const GENERIC_WRITE: u32 = 0x4000_0000;
    const FILE_READ_ATTRIBUTES: u32 = 0x80;
    const FILE_FLAG_BACKUP_SEMANTICS: u32 = 0x0200_0000;
    let path = std::env::current_dir().unwrap();
    let dir = std::fs::OpenOptions::new()
        .access_mode(GENERIC_WRITE | FILE_READ_ATTRIBUTES)
        .custom_flags(FILE_FLAG_BACKUP_SEMANTICS)
        .open(&path).unwrap();
    assert!(dir.metadata().unwrap().is_dir());
    dir.sync_all().unwrap();

    // HashMap seeds itself via ProcessPrng. Move it to a new Windows thread
    // and return a value through the join handle, including TLS teardown.
    let mut map = std::collections::HashMap::new();
    map.insert(String::from("blaze"), 42);
    let worker = std::thread::spawn(move || map["blaze"]);
    println!("synced {}", worker.join().unwrap());
}
