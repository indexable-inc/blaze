// The cached key must be borrowed from the caller's tuple.
fn cached<'a>(entry: &'a (&'static str, [u8; 4])) -> &'a [u8; 4] {
    let (name, key) = entry;
    assert!(*name == "domain");
    key
}

fn main() {
    let entry = ("domain", [1u8, 2u8, 3u8, 4u8]);
    let key = cached(&entry);
    assert!(core::ptr::eq(key, &entry.1));
}
