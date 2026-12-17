fn capitalize(bytes: &mut [u8]) -> Option<()> {
    bytes.first_mut()?.make_ascii_uppercase();
    Some(())
}

fn main() {
    let mut bytes = [b'a', b'B', 255u8];
    assert!(capitalize(&mut bytes).is_some());
    assert_eq!(bytes[0], b'A');
    assert!(capitalize(&mut bytes[3..]).is_none());
    bytes[0].make_ascii_lowercase();
    assert_eq!(bytes[0], b'a');
    bytes.make_ascii_uppercase();
    assert_eq!(bytes[0], b'A');
    bytes.make_ascii_lowercase();
    assert_eq!(bytes[1], b'b');
    assert_eq!(bytes[2], 255u8);
    let p = &mut bytes[0] as *mut u8;
    unsafe { (*p).make_ascii_uppercase(); }
    let prefix = ..=1usize;
    bytes.copy_within(prefix, 1);
    assert_eq!(bytes[1], b'A');
    assert_eq!(bytes[2], b'b');
    let mut exhausted = 0usize..=0usize;
    assert!(exhausted.next() == Some(0usize));
    bytes.copy_within(exhausted, 2);
    assert_eq!(bytes[2], b'b');

    let mut c = 'z';
    c.make_ascii_uppercase();
    assert_eq!(c, 'Z');
    c.make_ascii_lowercase();
    assert_eq!(c, 'z');
    let mut text = String::from("éaZ");
    text.as_mut_str().make_ascii_uppercase();
    assert_eq!(text.as_str(), "éAZ");
    text.as_mut_str().make_ascii_lowercase();
    assert_eq!(text.as_str(), "éaz");
}
