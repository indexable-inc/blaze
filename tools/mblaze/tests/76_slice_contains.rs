// Reference equality examines the pointees even for nested array elements.
fn has(keys: &[&str], key: &str) -> bool {
    keys.contains(&key)
}

fn main() {
    let numbers = [1u32, 2u32];
    let needle = &2u32;
    assert!(numbers.contains(&needle));
    search(&[(1u32, 0u32), (256u32, 0u32), (257u32, 0u32)]);
    let key = &"abc!"[..3];
    let keys = ["one", "abc"];
    assert!(has(&keys, key));
    assert!(!has(&keys, "ab"));
    assert!(keys.contains(&key));
    let matrix = [[1i32, 2i32], [3i32, 4i32]];
    assert!((&matrix).contains(&[3i32, 4i32]));
    assert!(!matrix.contains(&[3i32, 2i32]));
}

// Little-endian byte order reverses the comparison of 1 and 256.
fn search(rows: &[(u32, u32)]) {
    assert_eq!(rows.binary_search(&(1u32, 0u32)).unwrap(), 0);
    assert_eq!(rows.binary_search_by_key(&(1u32, 0u32), |row| *row).unwrap(), 0);
}
