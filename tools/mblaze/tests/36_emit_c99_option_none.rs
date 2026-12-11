fn none(explicit: bool) -> Option<(u32, u64)> {
    if explicit {
        return None;
    }
    None
}

fn main() {
    let mut found = None;
    assert!(!found.is_some());

    found = Some((11u32, 13u64));
    if let Some((first, second)) = found {
        assert_eq!(first, 11u32);
        assert_eq!(second, 13u64);
    } else {
        panic!("assigned value must be Some");
    }

    found = Option::None;
    assert!(!found.is_some());
    found = Some((11u32, 13u64));
    found = None;
    assert!(!found.is_some());
    assert!(!none(true).is_some());
    assert!(!none(false).is_some());
}
