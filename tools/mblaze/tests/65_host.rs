use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use core::sync::atomic::{AtomicUsize, Ordering};

#[path = "../../../crates/blaze-bootstrap/src/output.rs"]
mod output;

unsafe extern "C" {
    fn mb_std_run_workers(base: *mut u8, count: usize, stride: usize, run: extern "C" fn(*mut u8));
}

static VISITS: AtomicUsize = AtomicUsize::new(0);

thread_local! {
    static LOCAL_VISITS: AtomicUsize = const { AtomicUsize::new(0) };
}

extern "C" fn visit(slot: *mut u8) {
    // One callback per thread. Atomics keep even a shared-storage regression race-free.
    LOCAL_VISITS.with(|n| assert_eq!(n.fetch_add(1, Ordering::Relaxed), 0));
    LOCAL_VISITS.with(|n| assert_eq!(n.load(Ordering::Relaxed), 1));
    // SAFETY: the caller supplies a distinct aligned usize per callback.
    unsafe { *(slot as *mut usize) += 1; }
    for _ in 0..4096 {
        VISITS.fetch_add(1, Ordering::Relaxed);
    }
}

fn check_enumerate_skip() {
    // LexBFS reserves slot zero and links the remaining slots by original index.
    let mut links = [0usize, 0, 0, 0];
    for (i, link) in links.iter_mut().enumerate().skip(1) {
        *link = i + 1;
    }
    assert_eq!(links[0], 0);
    assert_eq!(links[1], 2);
    let mut count = 0usize;
    for (i, link) in links.iter().enumerate().skip(1).skip(1) {
        assert_eq!(i, count + 2);
        assert_eq!(*link, i + 1);
        count += 1;
    }
    assert_eq!(count, 2);
    count = 0;
    for (i, link) in links.iter().skip(1).enumerate() {
        assert_eq!(i, count);
        assert_eq!(*link, i + 2);
        count += 1;
    }
    assert_eq!(count, 3);
}

struct NarrowError {
    cause: core::num::TryFromIntError,
}

fn narrow(value: i32) -> Result<u8, NarrowError> {
    u8::try_from(value).map_err(|cause| NarrowError { cause })
}

fn render_error(error: &dyn core::fmt::Display) -> String {
    format!("{}", error)
}

trait Encode {
    fn encode(self) -> [u8; 4];
}

impl Encode for [u8; 4] {
    fn encode(mut self) -> [u8; 4] {
        self[1] = 42;
        self
    }
}

fn check_narrow() {
    assert_eq!(narrow(255).ok(), Some(255));
    let high = narrow(256).err().unwrap();
    let low = narrow(-1).err().unwrap();
    assert_eq!(format!("{}", high.cause), "number too large to fit in target type");
    assert_eq!(format!("{}", low.cause), "number too small to fit in target type");
    assert_eq!(render_error(&low.cause), "number too small to fit in target type");
    assert_eq!(format!("{:?}", low.cause), "TryFromIntError(NegOverflow)");
}

fn check_utf8_error(bytes: &[u8], expected: &str) {
    let cause = core::str::from_utf8(bytes).err().unwrap();
    assert_eq!(format!("{}", cause), expected);
    assert_eq!(render_error(&cause), expected);
}

struct SharedFields {
    result: Result<u32, u32>,
    option: Option<u32>,
}

fn check_shared_views(fields: &SharedFields) {
    assert_eq!(*fields.result.as_ref().unwrap(), 42);
    assert_eq!(fields.option.as_slice()[0], 42);
}

fn main() -> ExitCode {
    check_shared_views(&SharedFields { result: Ok(42), option: Some(42) });
    let bytes = [1u8, 2, 3, 4];
    let encoded = bytes.encode();
    assert_eq!(encoded[1], 42);
    assert_eq!(bytes[1], 2);
    check_narrow();
    check_utf8_error(&[97, 255], "invalid utf-8 sequence of 1 bytes from index 1");
    check_utf8_error(&[97, 226], "incomplete utf-8 byte sequence from index 1");
    check_enumerate_skip();
    // Bounds checks and element access must share one evaluation of the index.
    let next = AtomicUsize::new(0);
    let mut data = [11usize, 22, 33];
    let first = data.get(next.fetch_add(1, Ordering::Relaxed)).unwrap();
    assert_eq!(*first, 11);
    assert_eq!(next.load(Ordering::Relaxed), 1);
    let slice = &mut data[..];
    let second = slice.get_mut(next.fetch_add(1, Ordering::Relaxed)).unwrap();
    *second = 44;
    assert_eq!(data[1], 44);
    assert_eq!(next.load(Ordering::Relaxed), 2);

    let mut slots = [1usize, 2, 3, 4];
    // SAFETY: the shim joins all callbacks before returning the slice.
    unsafe {
        mb_std_run_workers(slots.as_mut_ptr() as *mut u8, slots.len(), core::mem::size_of::<usize>(), visit);
    }
    for i in 0..slots.len() {
        assert_eq!(slots[i], i + 2);
    }
    assert_eq!(VISITS.load(Ordering::Relaxed), 4 * 4096);
    let cwd = std::env::current_dir().unwrap();
    let name = String::from("tools");
    let tools = cwd.join(&name);
    let base = PathBuf::from(name);
    let dir = base.join("mblaze");
    let file = cwd.join(dir).join("README.md");
    let bytes = fs::read(&file).unwrap();
    let text = fs::read_to_string(file).unwrap();
    let mut paths: BTreeMap<u32, PathBuf> = BTreeMap::new();
    paths.insert(42, PathBuf::from("tools"));
    if !paths.contains_key(&42) { return ExitCode::FAILURE; }
    let root = paths.get(&42).unwrap();
    let p = Path::new("tools");
    if !fs::metadata(p).is_ok() || !fs::read_dir(root).is_ok() { return ExitCode::FAILURE; }
    if !tools.is_absolute() || bytes.len() != text.len() { return ExitCode::FAILURE; }
    let dir = PathBuf::from(std::env::var("MB_HOST_TEST_DIR").unwrap());
    // Replace a hard link to this running executable. The harness executes
    // the new image and checks that the old inode is still intact.
    let replacement = fs::read(dir.join("replacement")).unwrap();
    output::write_executable(&dir.join("app"), &replacement).unwrap();
    output::write_executable(&dir.join("fresh"), &replacement).unwrap();
    if output::write_executable(&dir.join("empty"), b"invalid").is_ok() { return ExitCode::FAILURE; }
    ExitCode::SUCCESS
}
