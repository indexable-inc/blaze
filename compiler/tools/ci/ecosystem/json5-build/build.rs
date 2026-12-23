use std::collections::BTreeMap;

fn main() {
    let keys: BTreeMap<String, u32> = json5::from_str("{ a: 1, b: 2 }").unwrap();
    assert_eq!(keys.len(), 2);
    println!("cargo:rustc-env=JSON5_KEYS={}", keys.len());
}
