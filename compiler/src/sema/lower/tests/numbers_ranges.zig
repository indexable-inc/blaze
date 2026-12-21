const root = @import("../../lower.zig");
const std = root.std;
const workspace = root.workspace;
const runLoweredTests = @import("../tests.zig").runLoweredTests;

test "lower regression padding" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "padding",
        \\#[test] fn check_padding() {
        \\    assert_eq!(format!("{:>8}", "hi"), "      hi");
        \\    assert_eq!(format!("{:<8}", "hi"), "hi      ");
        \\    assert_eq!(format!("{:^8}", "hi"), "   hi   ");
        \\    assert_eq!(format!("{:.3}", "hello"), "hel");
        \\    assert_eq!(format!("{:->6}", "hi"), "----hi");
        \\    assert_eq!(format!("{:>5.3}", "é猫abc"), "  é猫a");
        \\    assert_eq!(format!("{:0>5}", 42), "00042");
        \\    assert_eq!(format!("{:>5}", true), " true");
        \\    assert_eq!(format!("{:<2}", 'x'), "x ");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lower regression floats" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "floats",
        \\#[test] fn check_floats() {
        \\    assert_eq!(format!("{:.2}", f64::NAN), "NaN");
        \\    assert_eq!(format!("{:.2}", f64::INFINITY), "inf");
        \\    assert_eq!(format!("{:.2}", f64::NEG_INFINITY), "-inf");
        \\    assert_eq!(format!("{:.2}", -0.0f64), "-0.00");
        \\    assert_eq!(format!("{:.2}", 1000000000000.0f64), "1000000000000.00");
        \\    assert_eq!(format!("{:.2}", 100000000000000000000.0f64), "100000000000000000000.00");
        \\    assert_eq!(format!("{:>6.2}", 1.5f32), "  1.50");
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "float classify matches FpCategory at both IEEE normal boundaries" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "fp_category",
        \\use core::num::FpCategory;
        \\fn category(c: FpCategory) -> u8 {
        \\    match c {
        \\        FpCategory::Nan | FpCategory::Infinite => 1,
        \\        FpCategory::Zero => 2,
        \\        FpCategory::Normal => 3,
        \\        FpCategory::Subnormal => 4,
        \\    }
        \\}
        \\#[test] fn check_classify() {
        \\    let x = f32::from_bits(0x7fc00001u32);
        \\    assert!(x.is_nan() && !x.is_finite());
        \\    assert_eq!(x.to_bits(), 0x7fc00001u32);
        \\    let nan = x.classify();
        \\    let y = f64::from_bits(0xfff0000000000000u64);
        \\    assert!(y.is_infinite() && !y.is_finite());
        \\    assert_eq!(y.to_bits(), 0xfff0000000000000u64);
        \\    let inf = f64::classify(y);
        \\    assert!(f32::from_bits(1u32).is_subnormal());
        \\    assert!(f64::from_bits(0x0010000000000000u64).is_normal());
        \\    assert!(nan == FpCategory::Nan && inf == FpCategory::Infinite && nan != inf);
        \\    assert_eq!(category(nan), 1u8);
        \\    assert_eq!(category(inf), 1u8);
        \\    assert_eq!(category(f32::from_bits(0x80000000u32).classify()), 2u8);
        \\    assert_eq!(category(f64::from_bits(0u64).classify()), 2u8);
        \\    assert_eq!(category(f32::from_bits(0x00800000u32).classify()), 3u8);
        \\    assert_eq!(category(f64::from_bits(0x0010000000000000u64).classify()), 3u8);
        \\    assert_eq!(category(f32::from_bits(0x007fffffu32).classify()), 4u8);
        \\    assert_eq!(category(f64::from_bits(0x000fffffffffffffu64).classify()), 4u8);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "integer logarithms preserve wide maxima and itoa buffer length" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "integer_logs",
        \\fn log(value: u64, base: u64) -> u32 { value.ilog(base) }
        \\#[test] fn check_logs() {
        \\    assert_eq!(u8::MAX.ilog10(), 2);
        \\    assert_eq!(u64::MAX.ilog10(), 19);
        \\    assert_eq!(u128::MAX.ilog10(), 38);
        \\    assert_eq!(i128::MAX.ilog10(), 38);
        \\    let buf: [u8; i128::MAX.ilog10() as usize + 2] = [0u8; 40];
        \\    assert_eq!(core::mem::size_of::<[u8; i128::MAX.ilog10() as usize + 2]>(), 40);
        \\    assert_eq!(buf.len(), 40);
        \\    assert_eq!(u64::MAX.ilog2(), 63);
        \\    assert_eq!(log(80, 3), 3);
        \\    assert_eq!(log(81, 3), 4);
        \\    assert_eq!(u128::MAX.ilog2(), 127);
        \\    assert_eq!(i8::MIN.unsigned_abs(), 128u8);
        \\    let scale: u16 = 10_000.try_into().expect("fits");
        \\    assert_eq!(scale, 10000u16);
        \\    assert_eq!(core::mem::size_of::<[u8; 81u32.checked_ilog(3).unwrap() as usize]>(), 4);
        \\    assert!(0u8.checked_ilog10().is_none());
        \\    assert!((-1i32).checked_ilog2().is_none());
        \\    assert!(8usize.checked_ilog(1).is_none());
        \\    assert_eq!(81u32.checked_ilog(3).unwrap_or(0), 4);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "integer endian conversions and float bit patterns" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "primitive_bits",
        \\#[test] fn check_bits() {
        \\    let x = 0x12345678u32;
        \\    assert_eq!(x.to_le(), x);
        \\    assert_eq!(x.to_be(), 0x78563412u32);
        \\    assert_eq!(u32::from_le(x), x);
        \\    assert_eq!(u32::from_be(x), x.swap_bytes());
        \\    assert_eq!(1.0f64.to_bits(), 0x3ff0000000000000u64);
        \\    assert_eq!(f64::from_bits(0x8000000000000000u64).to_bits(), 0x8000000000000000u64);
        \\    assert_eq!(f32::from_bits(0x7fc01234u32).to_bits(), 0x7fc01234u32);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "range containment rejects negative signed probes against unsuffixed zero" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "signed_contains",
        \\fn neighbor(i: i64, end: i64) -> bool { (0..end).contains(&i) }
        \\fn displacement(d: i32) -> bool { (0..=32760).contains(&d) }
        \\#[test] fn check_signed_bounds() {
        \\    assert!(!neighbor(-1, 3));
        \\    assert!(neighbor(0, 3));
        \\    assert!(!neighbor(3, 3));
        \\    assert!(!displacement(-129));
        \\    assert!(displacement(32760));
        \\    assert!(!displacement(32761));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "const character ranges preserve inclusive endpoints through parameters" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "char_ranges",
        \\const R: core::ops::RangeInclusive<char> = 'a'..='z';
        \\fn includes(range: core::ops::RangeInclusive<char>, c: char) -> bool {
        \\    range.contains(&c)
        \\}
        \\#[test] fn check_bounds() {
        \\    let c = 'z';
        \\    assert!(R.contains(&c));
        \\    assert!(includes(R, c));
        \\    assert!(includes(R, 'a'));
        \\    assert!(!includes(R, '\x60'));
        \\    assert!(!includes(R, '{'));
        \\    assert!(!('a'..'z').contains(&c));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "RangeBounds borrows typed endpoints and distinguishes all six range forms" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "range_bounds",
        \\fn bounds_of<R: core::ops::RangeBounds<u8>>(range: R) -> (usize, Option<usize>) {
        \\    use core::ops::Bound;
        \\    let start = match range.start_bound() {
        \\        Bound::Included(&i) => usize::from(i),
        \\        Bound::Excluded(&i) => usize::from(i).checked_add(1).unwrap(),
        \\        Bound::Unbounded => 0,
        \\    };
        \\    let end = match range.end_bound() {
        \\        Bound::Included(&i) => Some(usize::from(i).checked_add(1).unwrap()),
        \\        Bound::Excluded(&i) => Some(usize::from(i)),
        \\        Bound::Unbounded => None,
        \\    };
        \\    (start, end)
        \\}
        \\fn verify(pair: (usize, Option<usize>), start: usize, end: usize) {
        \\    assert_eq!(pair.0, start);
        \\    assert_eq!(pair.1.unwrap_or(257usize), end);
        \\}
        \\#[test] fn check_bounds() {
        \\    verify(bounds_of(..), 0, 257);
        \\    verify(bounds_of(3u8..7u8), 3, 7);
        \\    verify(bounds_of(3u8..=7u8), 3, 8);
        \\    verify(bounds_of(5u8..), 5, 257);
        \\    verify(bounds_of(..9u8), 0, 9);
        \\    verify(bounds_of(..=9u8), 0, 10);
        \\    use core::ops::Bound;
        \\    verify(bounds_of((Bound::Excluded(3u8), Bound::Included(7u8))), 4, 8);
        \\}
        \\fn includes<R: core::ops::RangeBounds<u8>>(range: R, x: u8) -> bool {
        \\    range.contains(&x)
        \\}
        \\#[test] fn check_contains() {
        \\    assert!(includes(.., 0));
        \\    assert!(includes(.., 255));
        \\    assert!(includes(3u8..7u8, 3));
        \\    assert!(!includes(3u8..7u8, 7));
        \\    assert!(includes(3u8..=7u8, 7));
        \\    assert!(!includes(3u8..=7u8, 2));
        \\    assert!(includes(5u8.., 5));
        \\    assert!(!includes(5u8.., 4));
        \\    assert!(includes(..9u8, 8));
        \\    assert!(!includes(..9u8, 9));
        \\    assert!(includes(..=9u8, 9));
        \\    assert!(!includes(..=9u8, 10));
        \\    use core::ops::Bound;
        \\    assert!(!includes((Bound::Excluded(3u8), Bound::Included(7u8)), 3));
        \\    assert!(includes((Bound::Excluded(3u8), Bound::Included(7u8)), 7));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "Bound constructors and open slice indices" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "bound_values",
        \\use std::ops::Bound;
        \\fn decode(b: core::ops::Bound<u8>) -> usize {
        \\    match b {
        \\        Bound::Included(i) => usize::from(i),
        \\        Bound::Excluded(i) => usize::from(i) + 1,
        \\        Bound::Unbounded => 0,
        \\    }
        \\}
        \\#[test] fn check_values() {
        \\    assert_eq!(decode(Bound::Included(4u8)), 4usize);
        \\    assert_eq!(decode(Bound::Excluded(4u8)), 5usize);
        \\    assert_eq!(decode(Bound::Unbounded), 0usize);
        \\}
        \\#[test] fn check_indices() {
        \\    let bytes: &[u8] = &[1u8, 2u8, 3u8];
        \\    let all = &bytes[..];
        \\    let tail = &bytes[1..];
        \\    let head = &bytes[..1];
        \\    let prefix = &bytes[..=1];
        \\    assert_eq!(all.len(), 3usize);
        \\    assert_eq!(tail[0], 2u8);
        \\    assert_eq!(head.len(), 1usize);
        \\    assert_eq!(prefix.len(), 2usize);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 2);
}

test "lowered semantics range from" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "range_from",
        \\#[test] fn check_range_from() {
        \\    let mut sum = 0usize;
        \\    for n in 0usize.. { sum += n; if n == 4 { break; } }
        \\    assert_eq!(sum, 10usize);
        \\    assert_eq!((0usize..).take(5).sum::<usize>(), 10usize);
        \\    assert_eq!((0usize..).map(|x| x + 1).take(3).sum::<usize>(), 6usize);
        \\    assert_eq!((10usize..).zip(0usize..3).count(), 3usize);
        \\    let mut it = 7usize..;
        \\    assert_eq!(it.next(), Some(7usize));
        \\    assert_eq!(it.next(), Some(8usize));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lowered semantics inclusive max" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "inclusive_max",
        \\#[test] fn check_inclusive_max() {
        \\    assert_eq!((0u64..=u64::MAX).take(3).sum::<u64>(), 3u64);
        \\    assert_eq!((u64::MAX..=u64::MAX).count(), 1usize);
        \\    assert_eq!((0u64..=u64::MAX).rev().next(), Some(u64::MAX));
        \\    let mut it = u64::MAX..=u64::MAX;
        \\    assert_eq!(it.next(), Some(u64::MAX));
        \\    assert!(it.next().is_none());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "lowered semantics inclusive slice" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "inclusive_slice",
        \\#[test] fn check_inclusive_slice() {
        \\    let a = [3u8, 4u8, 5u8, 6u8];
        \\    let s = &a[..];
        \\    assert_eq!(a[0..=2].len(), 3usize);
        \\    assert_eq!(s[0..=2].len(), 3usize);
        \\    assert_eq!(s[..=2].len(), 3usize);
        \\    let r = 0..=2;
        \\    let part = &s[r];
        \\    assert_eq!(part.len(), 3usize);
        \\    let to = ..=2;
        \\    assert_eq!(s[to].len(), 3usize);
        \\    let v = vec![1u8, 2u8, 3u8, 4u8];
        \\    assert_eq!(v[0..=2].len(), 3usize);
        \\    assert_eq!(&"abcd"[0..=2], "abc");
        \\    assert_eq!(s.get(0..=2).unwrap().len(), 3usize);
        \\    assert!(s.get(..=usize::MAX).is_none());
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "indexed constant table reads stay independent of mutable copies" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "fixture",
        \\mod table { pub const DATA: [u8; 8] = [8,7,6,5,4,3,2,1]; }
        \\fn rank(i: usize) -> u8 { table::DATA[i] }
        \\#[test] fn check_index() {
        \\    let mut local = table::DATA;
        \\    local[7] = 9;
        \\    assert_eq!(rank(0), 8);
        \\    assert_eq!(rank(7), 1);
        \\    assert_eq!(local[7], 9);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 1);
}

test "integer bit methods respect receiver width and signedness" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "bit_width",
        \\fn reverse(n: u16) -> u16 { n.reverse_bits() }
        \\#[test] fn check_unsigned() {
        \\    assert_eq!(3u8.reverse_bits(), 0xc0u8);
        \\    assert_eq!(reverse(3), 0xc000u16);
        \\    assert_eq!(3u32.reverse_bits(), 0xc0000000u32);
        \\    assert_eq!(3u64.reverse_bits(), 0xc000000000000000u64);
        \\    assert_eq!(3u8.swap_bytes(), 3u8);
        \\    assert_eq!(3u16.swap_bytes(), 0x300u16);
        \\    assert_eq!(3u32.swap_bytes(), 0x3000000u32);
        \\    assert_eq!(3u64.swap_bytes(), 0x300000000000000u64);
        \\    assert_eq!(0x81u8.rotate_left(9), 3u8);
        \\    assert_eq!(0x8001u16.rotate_left(17), 3u16);
        \\    assert_eq!(0x80000001u32.rotate_left(33), 3u32);
        \\    assert_eq!(0x8000000000000001u64.rotate_left(65), 3u64);
        \\    assert_eq!(3u8.leading_zeros(), 6);
        \\    assert_eq!(3u16.leading_zeros(), 14);
        \\    assert_eq!(3u32.leading_zeros(), 30);
        \\    assert_eq!(3u64.leading_zeros(), 62);
        \\}
        \\#[test] fn check_signed() {
        \\    assert_eq!(1i8.reverse_bits(), i8::MIN);
        \\    assert_eq!(1i16.reverse_bits(), i16::MIN);
        \\    assert_eq!(1i32.reverse_bits(), i32::MIN);
        \\    assert_eq!(1i64.reverse_bits(), i64::MIN);
        \\    assert_eq!((-2i8).count_ones(), 7);
        \\    assert_eq!(0i16.trailing_zeros(), 16);
        \\    assert_eq!(1i32.rotate_right(1), i32::MIN);
        \\}
        \\#[test] fn check_range() {
        \\    for i in 0..512 { assert_eq!(reverse(i), i.reverse_bits()); }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try runLoweredTests(&ws, "check_", 3);
}
