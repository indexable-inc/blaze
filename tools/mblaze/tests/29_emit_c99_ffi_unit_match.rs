// Emit with mblaze, then compile and run the resulting C99 program with Clang.
#[cfg(not(windows))]
unsafe extern "C" {
    fn getentropy(buf: *mut u8, len: usize) -> i32;
}

#[cfg(windows)]
unsafe extern "C" {
    fn rand_s(value: *mut u32) -> i32;
}

enum Leaf {
    Empty,
    Value(u32),
}

enum Tree {
    Leaf(Leaf),
    Empty,
}

fn read(tree: &Tree) -> u32 {
    match tree {
        Tree::Leaf(Leaf::Value(n)) => *n,
        _ => 0,
    }
}

fn count(effects: &mut u32) -> u32 {
    *effects += 1;
    *effects
}

fn fail() -> ! {
    panic!("unexpected failure");
}

fn maybe_fail(ok: bool) -> u32 {
    if ok {
        return 19;
    }
    fail()
}

fn row(ok: bool, key: &str) -> Option<(&str, Option<&str>)> {
    return ok.then_some((key, None));
}

fn main() {
    let mut effects = 0u32;
    let none = false.then_some({ effects += 1; });
    let some = true.then_some(());
    assert!(none.is_none());
    assert!(some.is_some());
    assert!(effects == 1);
    assert!(false.then_some(count(&mut effects)).is_none());
    assert!(effects == 2);
    assert!(true.then(|| {}).is_some());
    assert!(Some(4u32).map(|_: u32| {}).is_some());
    let error: Result<u32, u32> = Err(4);
    assert!(error.map_err(|_: u32| {}).is_err());
    assert!(maybe_fail(true) == 19);
    #[cfg(not(windows))]
    {
        let mut byte = 0u8;
        assert!(unsafe { getentropy(&mut byte as *mut u8, 1) } == 0);
    }
    #[cfg(windows)]
    {
        let mut word = 0u32;
        assert!(unsafe { rand_s(&mut word as *mut u32) } == 0);
    }
    assert!(read(&Tree::Leaf(Leaf::Value(11))) == 11);

    let entry = row(true, "key").unwrap();
    assert!(entry.0 == "key");
    assert!(entry.1.is_none());

    let mut found = [None; 5];
    let mut inserts = 0u32;
    for slot in 0usize..5usize {
        found[slot].get_or_insert(count(&mut inserts));
    }
    found[3].get_or_insert(count(&mut inserts));
    assert!(inserts == 6u32);
    assert!(found[3].unwrap() == 4u32);
}
