fn check_windows(bytes: &[u8]) {
    let mut pairs = bytes.windows(2);
    assert_eq!(pairs.next().unwrap()[0], 1u8);
    let mut calls = 0usize;
    let found = pairs.rposition(|pair| {
        calls += 1;
        pair[0] == 2
    });
    assert_eq!(found.unwrap(), 2usize);
    assert_eq!(calls, 2usize);
    assert_eq!(pairs.next_back().unwrap()[0], 3u8);
    assert_eq!(pairs.next().unwrap()[0], 2u8);
    assert!(pairs.rposition(|_| true).is_none());
}

fn main() {
    check_windows(&[1u8, 2, 3, 2, 4, 5]);
    let mut range = 4usize..9usize;
    assert_eq!(range.rposition(|x| x == 6).unwrap(), 2usize);
    assert_eq!(range.position(|x| x == 5).unwrap(), 1usize);
    assert!(range.next().is_none());
}
