use core::mem;

#[repr(C)]
struct Header {
    tag: u32,
    len: u32,
}

#[repr(C)]
struct Packet {
    header: Header,
}

const OFFSET: usize = mem::offset_of!(Packet, header.len,);
const FLOOR: usize = "a€z".floor_char_boundary(2);
const CEIL: usize = "a€z".ceil_char_boundary(3);

fn check_text(text: &str) {
    let authority = "host/path?query".split(['/', '?', '#']).next().unwrap();
    assert_eq!(authority, "host");
    assert!(!authority.chars().any(char::is_whitespace));
    assert!("name;".split_once(';').is_some_and(|(name, _)| {
        !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric())
    }));
    assert!(text.contains('€'));
    assert!(!"\u{ac}".contains('€'));
    assert!(text.contains(['#', '€']));
    assert!(!text.contains(['/', '?', '#']));
    assert!("page#section".contains(['/', '?', '#']));
    assert!("bad\nurl".chars().any(char::is_control));
    assert!(!text.chars().any(char::is_control));
    let spaced = "\u{a0}x\u{a0}";
    assert_eq!(spaced.trim().len(), 1usize);
    assert_eq!(spaced.trim_ascii().len(), 5usize);
    assert_eq!("\x0cx\x0c".trim_ascii().len(), 1usize);
    assert_eq!(b"  x ".trim_ascii().len(), 1usize);
    assert_eq!(FLOOR, 1usize);
    assert_eq!(CEIL, 4usize);
    assert_eq!(text.floor_char_boundary(3), FLOOR);
    assert_eq!(text.ceil_char_boundary(2), CEIL);
    assert_eq!(text.floor_char_boundary(usize::MAX), text.len());
    assert_eq!(text.ceil_char_boundary(usize::MAX), text.len());
    let raw: &[u8] = b" \t\x0b\n";
    assert_eq!(raw.trim_ascii_start().len(), 2usize);
    assert_eq!(raw.trim_ascii_end().len(), 3usize);
    assert_eq!(raw.trim_ascii().len(), 1usize);
    assert_eq!(raw.trim_ascii()[0], 11u8);
}

fn check_chunks(data: &mut [u32]) {
    let (_, empty) = data.split_at_checked(data.len()).unwrap();
    assert!(empty.first_chunk::<0>().is_some());
    assert!(empty.last_chunk::<0>().is_some());
    assert!(empty.last_chunk::<1>().is_none());
    let (_, full_tail) = data.split_first_chunk::<0>().unwrap();
    assert_eq!(full_tail.len(), data.len());
    let (full_head, _) = data.split_last_chunk::<0>().unwrap();
    assert_eq!(full_head.len(), data.len());
    let (prefix, pairs) = data.as_rchunks::<2>();
    assert_eq!(prefix.len(), 1usize);
    assert_eq!(prefix[0], 1u32);
    assert_eq!(pairs.len(), 2usize);
    assert_eq!(pairs[0][0], 2u32);
    assert_eq!(pairs[1][1], 5u32);
    let (all, none) = data.as_rchunks::<6>();
    assert_eq!(all.len(), 5usize);
    assert_eq!(none.len(), 0usize);
    assert!(data.split_first_chunk::<6>().is_none());
    assert!(data.split_last_chunk::<6>().is_none());
    let (front, tail) = data.split_first_chunk::<2>().unwrap();
    assert_eq!(front[1], 2u32);
    assert_eq!(tail[0], 3u32);
    let (head, back) = data.split_last_chunk::<2>().unwrap();
    assert_eq!(head.len(), 3usize);
    assert_eq!(back[0], 4u32);
    let (left, right) = data.as_rchunks_mut::<2>();
    left[0] = 10;
    right[0][0] = 20;
    right[1][1] = 50;
    let (first, rest) = data.split_first_chunk_mut::<2>().unwrap();
    first[1] += 1;
    rest[0] = 30;
    let (rest, last) = data.split_last_chunk_mut::<2>().unwrap();
    rest[0] += 1;
    last[0] = 40;
    let end = data.last_chunk_mut::<1>().unwrap();
    end[0] += 1;
    assert_eq!(data.last_chunk::<2>().unwrap()[1], 51u32);
}

fn check_runs(data: &mut [u32]) {
    let mut shared = data.chunk_by(|a, b| *a == *b);
    assert_eq!(shared.next().unwrap().len(), 2usize);
    assert_eq!(shared.next_back().unwrap().len(), 2usize);
    assert_eq!(shared.next().unwrap().len(), 1usize);
    assert!(shared.next().is_none());
    let mut count = 0usize;
    for run in data.chunk_by_mut(|a, b| *a == *b) {
        count += 1;
        run[0] += 1;
    }
    assert_eq!(count, 3usize);
}

fn increment(x: u32) -> u32 { x + 1u32 }

fn main() {
    let callbacks: [fn(u32) -> u32; 2] = [increment, increment];
    let callback_refs = callbacks.each_ref();
    let callback = *callback_refs[1];
    assert_eq!(callback(41u32), 42u32);
    let callback_ref_refs = callback_refs.each_ref();
    let indirect = **callback_ref_refs[0];
    assert_eq!(indirect(10u32), 11u32);
    let rows: [[fn(u32) -> u32; 2]; 1] = [[increment, increment]];
    let row_refs = rows.each_ref();
    let nested = row_refs[0][1];
    assert_eq!(nested(9u32), 10u32);
    assert_eq!(OFFSET, 4usize);
    assert_eq!(std::mem::offset_of!(Header, len), OFFSET);
    assert_eq!(core::mem::offset_of!(Header, len), OFFSET);
    check_text("a€z");
    let absent: Option<u32> = None;
    assert!(absent.is_none_or(|v| v == 1));
    assert!(Some(3u32).is_some_and(|v| v == 3));
    assert!(Ok::<u32, u8>(2).is_ok_and(|v| v == 2));
    assert!(Err::<u32, u8>(5).is_err_and(|v| v == 5));
    let mut words = [1u32, 2, 3, 4, 5];
    check_chunks(&mut words);
    let refs = words.each_ref();
    assert_eq!(*refs[0], 11u32);
    assert_eq!(*refs[1], 21u32);
    assert_eq!(*refs[2], 30u32);
    assert_eq!(*refs[3], 40u32);
    let slots = words.each_mut();
    *slots[1] = 7;
    *slots[4] = 9;
    assert_eq!(words[1], 7u32);
    assert_eq!(words[4], 9u32);
    let mut value = 8u32;
    let write = core::ptr::from_mut(&mut value);
    unsafe { *write = 12; }
    let read = std::ptr::from_ref(&value);
    unsafe { assert_eq!(*read, 12u32); }
    let mut runs = [1u32, 1, 2, 3, 3];
    check_runs(&mut runs);
    assert_eq!(runs[0], 2u32);
    assert_eq!(runs[1], 1u32);
    assert_eq!(runs[2], 3u32);
    assert_eq!(runs[3], 4u32);
    assert_eq!(runs[4], 3u32);
}
