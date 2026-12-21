const root = @import("../../lower.zig");
const std = root.std;
const workspace = root.workspace;
const runLoweredTests = @import("../tests.zig").runLoweredTests;

test "slice prefix and suffix preserve element type and stride" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "slice_strip",
        \\use std::ffi::OsStr;
        \\use std::os::unix::ffi::OsStrExt;
        \\use std::path::Path;
        \\#[test] fn check_strip() {
        \\    let path = b"/foo/bar".as_slice();
        \\    let rest: &[u8] = path.strip_prefix(b"/foo").unwrap();
        \\    assert!(rest.last().is_some_and(|&b| b != b'/'));
        \\    assert!(!rest.first().is_some_and(|&b| b != b'/'));
        \\    let os = OsStr::from_bytes(rest);
        \\    assert_eq!(Path::new(os).as_os_str().as_encoded_bytes(), b"/bar".as_slice());
        \\    assert_eq!(path.strip_suffix(b"/bar").unwrap(), b"/foo".as_slice());
        \\    assert!(rest.strip_prefix(path).is_none());
        \\    let words = [1u16, 300u16, 7u16];
        \\    let tail: &[u16] = words.strip_prefix(&[1u16]).unwrap();
        \\    assert!(tail.starts_with(&[300u16]) && tail.ends_with(&[7u16]));
        \\    assert_eq!(tail.to_vec().strip_suffix(&[7u16]).unwrap()[0], 300u16);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "string boundaries and non-overlapping replacements" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "strings",
        \\#[test] fn check_trim() {
        \\    assert_eq!("~/src".strip_prefix('~').unwrap(), "/src");
        \\    assert_eq!("xαα".to_owned().strip_suffix("α").unwrap(), "xα");
        \\    assert!("x".strip_prefix("xx").is_none());
        \\    assert!("ab".strip_suffix("a").is_none());
        \\    assert_eq!("abc".strip_suffix("").unwrap(), "abc");
        \\    assert_eq!("　 <<abc>>  ".trim().trim_start_matches('<').trim_end_matches('>'), "abc");
        \\    assert_eq!("   ".trim(), "");
        \\    assert_eq!("　abc ".to_owned().trim_start(), "abc ");
        \\    assert_eq!(" abc　".to_owned().trim_end(), " abc");
        \\    assert_eq!("ααxα".trim_matches('α'), "x");
        \\    let prefix_chars: &[_] = &[' ', '-', '+', '*', '>', '#', '/'];
        \\    assert_eq!("> -/x".trim_start_matches(prefix_chars), "x");
        \\    assert_eq!("αx🦀α".trim_end_matches(&['α', '🦀']), "αx");
        \\    assert_eq!("α-x-α".trim_matches(['-', 'α']), "x");
        \\    assert_eq!("ααxα".trim_matches(|c| c == 'α'), "x");
        \\    assert_eq!("ababxab".to_owned().trim_matches("ab"), "x");
        \\    assert_eq!("abc".trim_start_matches(""), "abc");
        \\}
        \\#[test] fn check_replace() {
        \\    assert_eq!("aaabcaa".replace("aa", "X").as_str(), "XabcX");
        \\    assert_eq!("a\nb".replace('\n', " ").as_str(), "a b");
        \\    assert_eq!("αxα".replace('α', "y").as_str(), "yxy");
        \\    assert_eq!("ab".replace("", "-").as_str(), "-a-b-");
        \\}
        \\#[test] fn check_words() {
        \\    assert_eq!(" a　bc  d ".split_whitespace().count(), 3);
        \\    assert_eq!("a=>b=>".split("=>").count(), 3);
        \\    assert_eq!("".lines().count(), 0);
        \\    assert_eq!("\n\n".lines().count(), 2);
        \\    assert_eq!("ab\r\nc\r".lines().map(|s| s.len()).sum::<usize>(), 4);
        \\    let parts: Vec<String> = " <a> => <b> ".replace("b","c").split("=>").map(|part| part.trim().trim_start_matches('<').trim_end_matches('>').to_owned()).collect();
        \\    assert_eq!(parts.len(), 2);
        \\    assert_eq!(parts[1].as_str(), "c");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}

test "lower regression utf8" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "utf8",
        \\#[test] fn check_utf8() {
        \\    assert!(fast_utf8_valid_up_to(b"abc").is_none());
        \\    assert_eq!(fast_utf8_valid_up_to(b"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa").unwrap(), 64usize);
        \\    assert_eq!(fast_utf8_valid_up_to(b"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\xc3x").unwrap(), 62usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "binary search compares reversed label bytes and reports insertion points" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "binary_search",
        \\use core::cmp::Ordering;
        \\static LABELS: [&'static str; 3] = ["z", "ba", "ab"];
        \\fn lookup(candidate: &[u8]) -> Result<usize, usize> {
        \\    LABELS.binary_search_by(|probe| {
        \\        let bytes = probe.as_bytes();
        \\        let c = bytes.len().cmp(&candidate.len());
        \\        if c != Ordering::Equal { return c; }
        \\        let left = bytes.iter().rev();
        \\        let right = candidate.iter().rev();
        \\        left.cmp(right)
        \\    })
        \\}
        \\#[test] fn check_search() {
        \\    assert_eq!(lookup(b"ab").unwrap(), 2usize);
        \\    assert_eq!(lookup(b"z").unwrap(), 0usize);
        \\    let values = [2u16, 4u16, 8u16];
        \\    let needle = 4u16;
        \\    assert_eq!(values.binary_search(&needle).unwrap(), 1usize);
        \\    let pos = match values.binary_search_by_key(&6u16, |x| *x * 2u16) {
        \\        Ok(_) => 99usize, Err(i) => i,
        \\    };
        \\    assert_eq!(pos, 1usize);
        \\    assert_eq!(values.partition_point(|x| *x < needle), 1usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "Deref to a byte slice supports methods, indexing, slicing and coercion" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "deref_byte_slice",
        \\struct View(Vec<u8>);
        \\impl std::ops::Deref for View {
        \\    type Target = [u8];
        \\    fn deref(&self) -> &[u8] { self.0.as_slice() }
        \\}
        \\fn take(s: &[u8]) -> usize { s.len() }
        \\#[test] fn check_view() {
        \\    let v = View(vec![10u8, 20u8, 30u8]);
        \\    assert_eq!(v.len(), 3usize);
        \\    assert!(!v.is_empty());
        \\    assert_eq!(v.as_ptr(), (&v[..]).as_ptr());
        \\    assert_eq!(take(v.as_ref()), 3usize);
        \\    assert_eq!(v[1], 20u8);
        \\    let prefix = &v[..2];
        \\    assert_eq!(prefix.len(), 2usize);
        \\    assert_eq!(take(&v), 3usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "unchecked scalar, borrowed and owned UTF-8, payloads and hints" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "unchecked",
        \\#[test] fn check_unchecked() {
        \\    core::hint::spin_loop();
        \\    let cp = core::hint::black_box(Some(0xe9u32));
        \\    let mut bytes = vec![0xc3u8, 0xa8u8];
        \\    unsafe {
        \\        *bytes.get_unchecked_mut(1usize) = 0xa9u8;
        \\        let c = char::from_u32_unchecked(cp.unwrap_unchecked());
        \\        assert_eq!(c, 'é');
        \\        assert_eq!(str::from_utf8_unchecked(&bytes[..]), "é");
        \\        assert_eq!(std::str::from_utf8_unchecked_mut(&mut bytes[..]).len(), 2usize);
        \\        assert_eq!(String::from_utf8_unchecked(bytes).as_str(), "é");
        \\        let ok: Result<u32, u32> = Ok(7u32);
        \\        let err: Result<u32, u32> = Err(9u32);
        \\        assert_eq!(ok.unwrap_unchecked(), 7u32);
        \\        assert_eq!(err.unwrap_err_unchecked(), 9u32);
        \\        if c != 'é' { core::hint::unreachable_unchecked(); }
        \\    }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "char predicates, radix digits and Unicode scalar boundaries" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "char_properties",
        \\#[test] fn check_chars() {
        \\    assert!("a界²".chars().all(|c| c.is_alphanumeric()));
        \\    assert!(!'_'.is_alphanumeric());
        \\    assert!('界'.is_alphabetic());
        \\    assert!('²'.is_numeric());
        \\    assert!(!'²'.is_digit(10));
        \\    assert!('ß'.is_lowercase());
        \\    assert!('𐐀'.is_uppercase());
        \\    assert!('\u{2003}'.is_whitespace());
        \\    assert!(!'\u{2003}'.is_ascii_whitespace());
        \\    assert!(char::from(0x9fu8).is_control());
        \\    assert_eq!('F'.to_digit(16).unwrap(), 15u32);
        \\    assert!('g'.to_digit(16).is_none());
        \\    assert!(char::from_u32(0xd800).is_none());
        \\    assert!(char::from_u32(0x110000).is_none());
        \\    assert_eq!(char::from_u32(0x10ffff).unwrap().len_utf8(), 4);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "slice constructors preserve element counts and alias the original storage" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "slice_constructors",
        \\use std::slice;
        \\use core::slice::from_raw_parts;
        \\unsafe fn view<'a>(p: *const u32, n: usize) -> &'a [u32] {
        \\    unsafe { slice::from_raw_parts(p, n) }
        \\}
        \\#[test] fn check_slices() {
        \\    let mut a = [11u32, 22u32];
        \\    let p = &mut a as *mut [u32; 2] as *mut u32;
        \\    unsafe {
        \\        let s = core::slice::from_raw_parts_mut(p, 2usize);
        \\        assert_eq!(s.len(), 2usize);
        \\        s[1] = 33u32;
        \\        assert_eq!(view(p as *const u32, 2usize)[1], 33u32);
        \\        assert_eq!(from_raw_parts(p, 0usize).len(), 0usize);
        \\    }
        \\    let one = std::slice::from_mut(&mut a[0]);
        \\    assert_eq!(one.len(), 1usize);
        \\    one[0] = 44u32;
        \\    let shared = slice::from_ref(&a[0]);
        \\    assert_eq!(shared.len(), 1usize);
        \\    assert_eq!(shared[0], 44u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "slice splits preserve endpoint references and disjoint remainders" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "slice_splits",
        \\struct Item { value: u64 }
        \\#[test] fn check_bytes() {
        \\    let bytes = "abc".as_bytes();
        \\    assert!(bytes.split_at_checked(4).is_none());
        \\    let (_, bytes) = bytes.split_at(0);
        \\    let (&byte, rest) = bytes.split_first().unwrap();
        \\    assert_eq!(byte, 97u8);
        \\    let (&last, middle) = rest.split_last().unwrap();
        \\    assert_eq!(last, 99u8);
        \\    assert_eq!(middle[0], 98u8);
        \\    let mut data = [1u8, 2u8];
        \\    assert!(data.split_at_mut_checked(3).is_none());
        \\    let (bytes, end) = data.split_at_mut_checked(2).unwrap();
        \\    assert!(end.is_empty());
        \\    let (a, tail) = bytes.split_first_mut().unwrap();
        \\    let (b, empty) = tail.split_last_mut().unwrap();
        \\    *a = 7u8;
        \\    *b = 9u8;
        \\    assert!(empty.split_first().is_none());
        \\    assert!(empty.split_last().is_none());
        \\    assert!(empty.split_first_mut().is_none());
        \\    assert!(empty.split_last_mut().is_none());
        \\    assert_eq!(data[0], 7u8);
        \\    assert_eq!(data[1], 9u8);
        \\}
        \\#[test] fn check_items() {
        \\    let mut data = vec![Item { value: 3u64 }, Item { value: 5u64 }];
        \\    let items: &[Item] = data.as_slice();
        \\    let (last, head) = items.split_last().unwrap();
        \\    assert_eq!(last.value, 5u64);
        \\    let (first, empty) = head.split_first().unwrap();
        \\    assert_eq!(first.value, 3u64);
        \\    assert!(empty.split_first().is_none());
        \\    assert!(empty.split_last().is_none());
        \\    let (b, head) = data.split_last_mut().unwrap();
        \\    let (a, empty) = head.split_first_mut().unwrap();
        \\    b.value = 11u64;
        \\    a.value = 13u64;
        \\    assert!(empty.split_first_mut().is_none());
        \\    assert!(empty.split_last_mut().is_none());
        \\    assert_eq!(data[0].value, 13u64);
        \\    assert_eq!(data[1].value, 11u64);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "encode_utf8 infers the element type of a local repeat array" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "infer_utf8_buffer",
        \\#[test] fn check_buffer() {
        \\    let c = 'é';
        \\    let mut buf = [0; 4];
        \\    let bytes = c.encode_utf8(&mut buf).as_bytes();
        \\    assert_eq!(bytes.len(), 2usize);
        \\    assert_eq!(bytes[0], 195u8);
        \\    assert_eq!(bytes[1], 169u8);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "empty local borrows infer slice and zero-length array elements" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "empty_borrows",
        \\fn take_mut_slice(s: &mut [Option<u32>]) -> usize { s.len() }
        \\fn take_slice(s: &[u64]) -> usize { s.len() }
        \\fn take_array(s: &[u16; 0]) -> usize { s.len() }
        \\#[test] fn check_empty() {
        \\    let slots = &mut [];
        \\    assert_eq!(take_mut_slice(slots), 0usize);
        \\    let empty = &[];
        \\    assert_eq!(take_slice(empty), 0usize);
        \\    let array = [];
        \\    assert_eq!(take_array(&array), 0usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "mutable slice parameter infers local array elements" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "infer_slice_element",
        \\fn takes_u16_slice(s: &mut [u16]) {
        \\    assert_eq!(s.len(), 3usize);
        \\    s[1] = 513u16;
        \\}
        \\#[test] fn check_arrays() {
        \\    let mut arr = [0; 3];
        \\    takes_u16_slice(&mut arr);
        \\    assert_eq!(arr[1], 513u16);
        \\    let mut list = [0, 1, 2];
        \\    takes_u16_slice(&mut list);
        \\    assert_eq!(list[1], 513u16);
        \\    assert_eq!(list[2], 2u16);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "indexed char fields from a returned slice encode into a temporary byte array" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "indexed_char_fields",
        \\struct Pair { start: char, end: char }
        \\struct Pairs { items: [Pair; 1] }
        \\impl Pairs {
        \\    fn ranges(&self) -> &[Pair] { &self.items }
        \\    fn literal(&self) -> Option<Vec<u8>> {
        \\        let rs = self.ranges();
        \\        if rs.len() == 1 && rs[0].start == rs[0].end {
        \\            Some(rs[0].start.encode_utf8(&mut [0; 4]).to_string().into_bytes())
        \\        } else {
        \\            None
        \\        }
        \\    }
        \\}
        \\fn singleton(c: char) -> Vec<u8> {
        \\    let pairs = Pairs { items: [Pair { start: c, end: c }] };
        \\    pairs.literal().unwrap()
        \\}
        \\fn equal(rs: &[Pair]) -> bool { rs[0].start == rs[0].end }
        \\struct BytePair { start: u8, end: u8 }
        \\fn bytes(rs: &[Pair]) -> Vec<BytePair> {
        \\    rs.iter().map(|r| BytePair {
        \\        start: u8::try_from(r.start).unwrap(),
        \\        end: u8::try_from(r.end).unwrap(),
        \\    }).collect()
        \\}
        \\#[test] fn check_fields() {
        \\    let pairs = Pairs { items: [Pair { start: 'a', end: 'z' }] };
        \\    assert!(!equal(pairs.ranges()));
        \\    assert!(pairs.literal().is_none());
        \\    let mapped = bytes(pairs.ranges());
        \\    assert_eq!(mapped[0].start, 97u8);
        \\    assert_eq!(mapped[0].end, 122u8);
        \\}
        \\#[test] fn check_encoded_bytes() {
        \\    let ascii = singleton('a');
        \\    assert_eq!(ascii.len(), 1usize);
        \\    assert_eq!(ascii[0], 97u8);
        \\    let accent = singleton('é');
        \\    assert_eq!(accent.len(), 2usize);
        \\    assert_eq!(accent[0], 195u8);
        \\    assert_eq!(accent[1], 169u8);
        \\    let crab = singleton('🦀');
        \\    assert_eq!(crab.len(), 4usize);
        \\    assert_eq!(crab[0], 240u8);
        \\    assert_eq!(crab[1], 159u8);
        \\    assert_eq!(crab[2], 166u8);
        \\    assert_eq!(crab[3], 128u8);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "checked char conversions preserve scalar values and reject invalid inputs" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "checked_char_conversions",
        \\#[test] fn check_conversions() {
        \\    assert_eq!(u8::try_from('A').unwrap(), 65u8);
        \\    assert_eq!(u8::try_from('ÿ').unwrap(), 255u8);
        \\    assert!(u8::try_from('Ā').is_err());
        \\    assert!(u8::try_from('🦀').is_err());
        \\    assert_eq!(u16::try_from('€').unwrap(), 8364u16);
        \\    assert!(u16::try_from('🦀').is_err());
        \\    assert_eq!(u32::from('🦀'), 129408u32);
        \\    assert_eq!(char::try_from(129408u32).unwrap(), '🦀');
        \\    assert!(char::try_from(0xd800u32).is_err());
        \\    assert!(char::try_from(0x110000u32).is_err());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}
