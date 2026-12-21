const std = @import("std");
const build = @import("../cli/build_cmd.zig");
const testing = std.testing;
const Io = std.Io;
const workspace = @import("../sema/workspace/mod.zig");
const resolve = @import("../sema/resolve/mod.zig");
const typeck = @import("../sema/typeck.zig");
const lower = @import("../sema/lower.zig");
const opt = @import("../ir/opt.zig");
const jit = @import("../codegen/jit.zig");
const macho = @import("../codegen/macho.zig");
const elapsedMs = @import("../e2e_tests.zig").elapsedMs;
const compileRunAndVerifyMachO = @import("../e2e_tests.zig").compileRunAndVerifyMachO;
const compileNative = @import("../e2e_tests.zig").compileNative;
const checkSignature = @import("../e2e_tests.zig").checkSignature;

test "e2e 10: u128 atto_usd + &dyn Trait vtable + String + Iterator + Darwin fs::read -> MAP_JIT + codesign Mach-O" {
    const io = testing.io;
    const path = "/tmp/blaze_e2e_rung2_input.txt";
    const input = try Io.Dir.createFileAbsolute(io, path, .{ .exclusive = true });
    defer Io.Dir.deleteFileAbsolute(io, path) catch |err| std.debug.print("cleanup {s}: {s}\n", .{ path, @errorName(err) });
    {
        defer input.close(io);
        try input.writeStreamingAll(io, "blaze-rung2-42\n");
    }

    const src =
        \\use std::io::Write;
        \\struct Amount(u128);
        \\trait Scorer {
        \\    fn score(&self, x: u64) -> u64;
        \\    fn bonus(&self) -> u64;
        \\}
        \\struct Linear { slope: u64 }
        \\struct Quadratic { scale: u64 }
        \\impl Scorer for Linear {
        \\    fn score(&self, x: u64) -> u64 { self.slope * x }
        \\    fn bonus(&self) -> u64 { 3 }
        \\}
        \\impl Scorer for Quadratic {
        \\    fn score(&self, x: u64) -> u64 { self.scale * x * x }
        \\    fn bonus(&self) -> u64 { 7 }
        \\}
        \\fn eval(s: &dyn Scorer, x: u64) -> u64 { s.score(x) + s.bonus() }
        \\pub fn main() -> u64 {
        \\    let atto_usd = Amount(1_000_000_000_000_000_000u128);
        \\    let n = atto_usd.0;
        \\    if n.checked_add(n).unwrap() != 2_000_000_000_000_000_000u128 { return 1; }
        \\    if n.checked_mul(32u128).unwrap() != 32_000_000_000_000_000_000u128 { return 2; }
        \\    if !u128::MAX.checked_add(1).is_none() { return 3; }
        \\    let wide = 5u128 << 70;
        \\    if wide <= 5u128 || (wide >> 70) != 5u128 { return 4; }
        \\    let neg = -17i128;
        \\    if neg >= 0i128 || neg + 4i128 != -13i128 { return 5; }
        \\    if wide / 5u128 != (1u128 << 70) { return 6; }
        \\    if wide % 3u128 != 2u128 { return 7; }
        \\    let linear = Linear { slope: 2 };
        \\    let quadratic = Quadratic { scale: 3 };
        \\    if eval(&linear, 4) != 11 { return 8; }
        \\    if eval(&quadratic, 4) != 55 { return 9; }
        \\    let mut text = String::from("blaze-");
        \\    text.push_str("rung2");
        \\    if !(text.as_str() == "blaze-rung2") { return 10; }
        \\    let values: Vec<u64> = vec![2, 3, 5];
        \\    if values.iter().rev().copied().enumerate().count() != 3 { return 11; }
        \\    if values.iter().copied().sum::<u64>() != 10 { return 12; }
        \\    let data = std::fs::read("/tmp/blaze_e2e_rung2_input.txt");
        \\    if data.is_err() { return 13; }
        \\    if !(data.unwrap().as_slice() == b"blaze-rung2-42\n") { return 14; }
        \\    if std::io::stdout().write_all(b"").is_err() { return 15; }
        \\    let mut texts: Vec<String> = vec![String::from("a"); 2];
        \\    texts[0].push_str("b");
        \\    texts[1].push_str("c");
        \\    if !(texts[0].as_str() == "ab") { return 16; }
        \\    let mut rows: Vec<Vec<u64>> = vec![vec![3u64]; 2];
        \\    rows[0][0] = 7;
        \\    if rows[1][0] != 3 { return 17; }
        \\    0
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, io, "rung2", src, "/tmp/blaze_e2e_rung2", 0);
    std.debug.print("\n[E2E-10] jit=0 macho=0 codesign=PASS code_words={d} cold={d:.3}ms\n", .{ result.code_words, result.cold_ms });
}

// ============================================================================
// Test 12: Rung-3 hermetic regression (data enums, guards/or/rest match,
// const fn / assoc const, bitwise/checked/le_bytes, Box<T>, generic Vec<T>,
// &[T] slice methods, #[repr(C)] + size_of/align_of, Darwin env::args)
// ============================================================================

test "e2e 12: Rung-3 data enums + match destructuring + const/bitwise + Box/Vec/slice + repr(C) size_of + Darwin env::args" {
    const gpa = testing.allocator;
    const io = testing.io;

    const src =
        \\use std::io::Write;
        \\
        \\#[derive(Default, PartialEq, Eq, Clone, Copy)]
        \\enum Mode {
        \\    Fast,
        \\    #[default]
        \\    Strict,
        \\}
        \\
        \\enum VerifyError {
        \\    InvalidOpcode { offset: usize, word: u32 },
        \\    OutOfRange(u32, u32),
        \\    Empty,
        \\}
        \\
        \\#[repr(C)]
        \\struct ReprHeader {
        \\    tag: u8,
        \\    val: u32,
        \\    wide: u64,
        \\}
        \\
        \\impl ReprHeader {
        \\    const MAGIC: u32 = 0x1234_5678;
        \\    const fn limit() -> usize { 64 }
        \\}
        \\
        \\#[derive(Clone, Copy, PartialEq, Eq)]
        \\struct Point { x: u32, y: u32 }
        \\
        \\fn classify(err: VerifyError) -> u64 {
        \\    match err {
        \\        VerifyError::InvalidOpcode { offset, word } if word & 1 == 1 => offset as u64 + 1000,
        \\        VerifyError::InvalidOpcode { word, .. } => word as u64,
        \\        VerifyError::OutOfRange(lo, hi) if lo < hi => (hi - lo) as u64,
        \\        VerifyError::OutOfRange(_, _) | VerifyError::Empty => 99,
        \\    }
        \\}
        \\
        \\pub fn main() -> u64 {
        \\    // 1. Default with #[default] + data-enum destructuring + guards + or/rest patterns + matches!
        \\    let m = Mode::default();
        \\    if m != Mode::Strict { return 1; }
        \\    if classify(VerifyError::InvalidOpcode { offset: 12, word: 7 }) != 1012 { return 2; }
        \\    if classify(VerifyError::InvalidOpcode { offset: 4, word: 8 }) != 8 { return 3; }
        \\    if classify(VerifyError::OutOfRange(10, 25)) != 15 { return 4; }
        \\    if classify(VerifyError::Empty) != 99 { return 5; }
        \\    let neg: i32 = -5;
        \\    let neg_ok = match neg { -5 => true, _ => false };
        \\    if !neg_ok || !matches!(7u32, 3 | 7 | 11) { return 6; }
        \\
        \\    // 2. Assoc const, from_le_bytes/to_le_bytes, div_ceil, checked/wrapping/saturating/bitwise
        \\    if ReprHeader::MAGIC != 0x1234_5678 || ReprHeader::limit() != 64 { return 7; }
        \\    let w = u32::from_le_bytes([0x78, 0x56, 0x34, 0x12]);
        \\    if w != 0x1234_5678 { return 8; }
        \\    let le = w.to_le_bytes();
        \\    if le[0] != 0x78 || le[3] != 0x12 { return 9; }
        \\    if 17usize.div_ceil(8) != 3 || 16usize.div_ceil(8) != 2 { return 10; }
        \\    if 5u32.saturating_sub(9) != 0 { return 11; }
        \\    if u32::MAX.checked_add(1).is_some() || 10u32.checked_add(5).unwrap() != 15 { return 12; }
        \\    if 1u64.checked_shl(64).is_some() || 3u64.checked_shl(4).unwrap() != 48 { return 13; }
        \\    if 10usize.checked_add_signed(-3).unwrap() != 7 || 2usize.checked_add_signed(-5).is_some() { return 14; }
        \\    if u32::MAX.wrapping_add(1) != 0 { return 15; }
        \\    if 0x8000_0001u32.rotate_left(1) != 3 || 3u32.rotate_right(1) != 0x8000_0001 { return 16; }
        \\    if 0x0010_0000u32.leading_zeros() != 11 || 0x0010_0000u32.trailing_zeros() != 20 { return 17; }
        \\    if 0b1011_0101u32.count_ones() != 5 { return 18; }
        \\
        \\    // 3. #[repr(C)] + core::mem::size_of / align_of compile-time folding
        \\    if core::mem::size_of::<ReprHeader>() != 16 || core::mem::align_of::<ReprHeader>() != 8 { return 19; }
        \\    if core::mem::size_of::<u32>() != 4 || core::mem::align_of::<u64>() != 8 { return 20; }
        \\
        \\    // 4. Box<T> + generic Vec<T> + &[T] slice methods (chunks_exact, windows, split, first/last/get_mut, starts_with/ends_with, copy_from_slice, fill, concat)
        \\    let boxed = Box::new(Point { x: 11, y: 29 });
        \\    if boxed.x + boxed.y != 40 { return 21; }
        \\    let mut pts: Vec<Point> = Vec::new();
        \\    pts.push(Point { x: 1, y: 2 });
        \\    pts.push(Point { x: 3, y: 4 });
        \\    if pts.first().unwrap().x != 1 || pts.last().unwrap().y != 4 { return 22; }
        \\
        \\    let mut bytes = vec![0u8; 8];
        \\    bytes.fill(0xAA);
        \\    *bytes.last_mut().unwrap() = 0x55;
        \\    bytes[..4].copy_from_slice(&[1, 2, 3, 4]);
        \\    if !bytes.starts_with(&[1, 2, 3]) || !bytes.ends_with(&[0xAA, 0x55]) { return 23; }
        \\    let mut chunk_sum: u32 = 0;
        \\    for ch in bytes.chunks_exact(4) {
        \\        chunk_sum = chunk_sum.wrapping_add(u32::from_le_bytes([ch[0], ch[1], ch[2], ch[3]]));
        \\    }
        \\    if chunk_sum != 0x0403_0201u32.wrapping_add(0x55AA_AAAA) { return 24; }
        \\    let mut win_count: usize = 0;
        \\    for w2 in bytes.windows(3) {
        \\        if w2.len() == 3 { win_count += 1; }
        \\    }
        \\    if win_count != 6 { return 25; }
        \\    let csv = b"aa,bbb,c";
        \\    let mut parts: usize = 0;
        \\    for part in csv.split(|&b| b == b',') {
        \\        parts += part.len();
        \\    }
        \\    if parts != 6 { return 26; }
        \\    let joined = [&[10u8, 20][..], &[30u8][..]].concat();
        \\    if joined.len() != 3 || joined[2] != 30 { return 27; }
        \\
        \\    // 5. Darwin env::args(): 0 in MAP_JIT, real CLI args in Mach-O!
        \\    let mut args = std::env::args();
        \\    let _prog = args.next();
        \\    if let Some(a1) = args.next() {
        \\        if let Some(a2) = args.next() {
        \\            std::io::stdout().write_all(a1.as_bytes()).unwrap();
        \\            std::io::stdout().write_all(b":").unwrap();
        \\            std::io::stdout().write_all(a2.as_bytes()).unwrap();
        \\            std::io::stdout().write_all(b"\n").unwrap();
        \\        }
        \\    }
        \\    0
        \\}
    ;

    const t0 = Io.Clock.Timestamp.now(io, .boot);
    var ws = try workspace.Workspace.loadFromSource(gpa, "rung3_hermetic", src);
    defer ws.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);

    // 1. MAP_JIT proof
    var lowered_jit = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .native, .emit_macho_entry = false });
    defer lowered_jit.deinit(gpa);
    var compiled_jit = try compileNative(gpa, &lowered_jit.module);
    defer compiled_jit.deinit(gpa);
    var arena = try jit.JitArena.loadNamed(gpa, &compiled_jit, &lowered_jit.module);
    defer arena.deinit();
    const jit_ret = try arena.call0(lowered_jit.main_fn.?);
    const t1 = Io.Clock.Timestamp.now(io, .boot);
    try testing.expectEqual(@as(u64, 0), jit_ret);

    // 2. Signed Mach-O proof WITH real Darwin argc/argv!
    const macho_path = "/tmp/blaze_e2e_rung3_hermetic";
    var lowered_bin = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .native, .emit_macho_entry = true });
    defer lowered_bin.deinit(gpa);
    var compiled_bin = try compileNative(gpa, &lowered_bin.module);
    defer compiled_bin.deinit(gpa);
    try macho.writeExecutableFile(gpa, io, macho_path, &compiled_bin, lowered_bin.entry_fn.?, "rung3_hermetic");
    defer Io.Dir.deleteFileAbsolute(io, macho_path) catch {};

    try checkSignature(macho_path);

    const run_res = try std.process.run(gpa, io, .{
        .argv = &.{ macho_path, "alpha", "beta" },
    });
    defer gpa.free(run_res.stdout);
    defer gpa.free(run_res.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, run_res.term);
    try testing.expectEqualStrings("alpha:beta\n", run_res.stdout);

    std.debug.print("\n[E2E-12] Rung-3 hermetic: jit=0 macho=0 args=alpha:beta codesign=PASS code_words={d} cold={d:.3}ms\n", .{ compiled_jit.code_words, elapsedMs(t0, t1) });
}

test "e2e 14: Rung-4 hermetic — macro_rules!, [T; N] const generics, BTreeMap/HashMap/HashSet, read_dir, let-else" {
    const io = testing.io;
    const dir = Io.Dir.cwd();
    const root = "/tmp/blaze_e2e14_dir";
    dir.deleteTree(io, root) catch {};
    try dir.createDir(io, root, .default_dir);
    defer dir.deleteTree(io, root) catch |err| std.debug.panic("cleanup {s}: {t}", .{ root, err });
    try dir.createDirPath(io, root ++ "/sub");
    try dir.writeFile(io, .{ .sub_path = root ++ "/sample.rs", .data = "fn main() {}\n" });

    const src =
        \\use std::borrow::Borrow;
        \\use std::collections::{BTreeMap, HashMap, HashSet};
        \\use std::path::PathBuf;
        \\macro_rules! twice { ($x:expr) => { ($x) * 2 }; }
        \\macro_rules! bind { ($i:ident, $t:ty, $x:expr) => { let $i: $t = $x; }; }
        \\macro_rules! list { ($($x:expr),*) => { vec![$($x),*] }; }
        \\struct Pair<A, B> { a: A, b: B }
        \\enum Either<L, R> { Left(L), Right(R) }
        \\trait Score { fn score(&self) -> u64 { 7 } }
        \\impl Score for Pair<u64, u8> {}
        \\fn make_arr<const N: usize>(v: u8) -> [u8; N] { [v; N] }
        \\fn last(a: impl Borrow<[u8; 4]>) -> u8 { a.borrow()[3] }
        \\fn extract(opt: Option<u64>) -> u64 {
        \\    let Some(x) = opt else { return 99; };
        \\    x
        \\}
        \\pub fn main() -> u64 {
        \\    bind!(key, u64, twice!(1 + 2));
        \\    let values = list![key, 7u64, 8u64];
        \\    assert_eq!(values.len(), 3);
        \\    assert_eq!(values[0], 6);
        \\    assert_ne!(key, values[1]);
        \\    assert!(cfg!(target_os = "macos"));
        \\    assert_eq!(concat!("ab", "cd"), "abcd");
        \\    assert_eq!(stringify!(key), "key");
        \\    assert_eq!(format!("k{}", key), "k6");
        \\    let pair = Pair { a: key, b: last(make_arr::<4>(9)) };
        \\    assert_eq!(pair.score(), 7);
        \\    assert_eq!(pair.b, 9);
        \\    let side: Either<u64, u8> = Either::Left(pair.a);
        \\    assert!(matches!(side, Either::Left(6)));
        \\    if extract(Some(key)) != 6 || extract(None) != 99 { return 1; }
        \\
        \\    let mut tree = BTreeMap::<u64, u64>::new();
        \\    tree.insert(8, 80);
        \\    tree.entry(key).or_insert(60);
        \\    assert_eq!(*tree.get(&key).unwrap(), 60);
        \\    assert!(tree.contains_key(&8));
        \\    let keys: Vec<&u64> = tree.keys().collect();
        \\    assert_eq!(keys.len(), 2);
        \\    assert_eq!(*keys[0] + *keys[1], 14);
        \\    assert_eq!(tree.remove(&8).unwrap(), 80);
        \\    assert_eq!(tree.len(), 1);
        \\    let mut map = HashMap::<u64, u64>::new();
        \\    map.insert(key, 10);
        \\    map.entry(key).or_insert(20);
        \\    assert!(map.contains_key(&key));
        \\    assert_eq!(*map.get(&key).unwrap(), 10);
        \\    let entries: Vec<(&u64, &u64)> = map.iter().collect();
        \\    assert_eq!(entries.len(), 1);
        \\    assert_eq!(map.remove(&key).unwrap(), 10);
        \\    assert_eq!(map.len(), 0);
        \\    let mut set = HashSet::<u64>::new();
        \\    assert!(set.insert(key));
        \\    assert!(!set.insert(key));
        \\    assert!(set.contains(&key));
        \\    assert_eq!(set.len(), 1);
        \\    assert!(set.remove(&key));
        \\    assert_eq!(set.len(), 0);
        \\
        \\    let root = PathBuf::from("/tmp/blaze_e2e14_dir");
        \\    if !std::fs::metadata(root.join("sub")).unwrap().is_dir() { return 2; }
        \\    let mut dirs = 0;
        \\    let mut files = 0;
        \\    for entry in std::fs::read_dir(&root).unwrap() {
        \\        let path = entry.unwrap().path();
        \\        if std::fs::metadata(&path).unwrap().is_dir() { dirs += 1; }
        \\        else if path.to_str().unwrap().ends_with(".rs") { files += 1; }
        \\    }
        \\    if dirs != 1 || files != 1 { return 3; }
        \\    0
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, io, "rung4_hermetic", src, "/tmp/blaze_e2e14_bin", 0);
    std.debug.print("\n[E2E-14] Rung-4 hermetic: jit=0 macho=0 codesign=PASS code_words={d} cold={d:.3}ms\n", .{ result.code_words, result.cold_ms });
}

test "extern C sysconf and gethostname via MAP_JIT and signed Mach-O" {
    const src =
        \\extern "C" {
        \\    fn sysconf(name: i32) -> i64;
        \\    fn gethostname(buf: *mut u8, len: usize) -> i32;
        \\    #[cfg_attr(target_os = "macos", link_name = "\x01_getpid")]
        \\    fn renamed_pid() -> core::ffi::c_int;
        \\}
        \\fn main() -> u64 {
        \\    let mut buf = [0u8; 256];
        \\    unsafe {
        \\        if sysconf(72) <= 0 { return 1; }
        \\        if gethostname(buf.as_mut_ptr(), 256) != 0 { return 2; }
        \\        if renamed_pid() <= 0 { return 4; }
        \\    }
        \\    if buf[0] == 0 { return 3; }
        \\    42
        \\}
    ;
    _ = try compileRunAndVerifyMachO(testing.allocator, testing.io, "ffi_hostname", src, "/tmp/blaze_ffi_hostname", 42);
}

test "e2e: Vec shifts and removed values, String and Cow append assignment" {
    const src =
        \\use std::borrow::Cow;
        \\struct Pair { x: u64, y: u64 }
        \\fn main() -> u64 {
        \\    let mut v: Vec<u32> = vec![2, 4];
        \\    v.insert(0, 1);
        \\    v.insert(2, 3);
        \\    v.insert(v.len(), 5);
        \\    if v.len() != 5 || v[0] != 1 || v[1] != 2 || v[2] != 3 || v[3] != 4 || v[4] != 5 { return 1; }
        \\    if v.remove(1) != 2 || v.len() != 4 || v[1] != 3 || v[2] != 4 || v[3] != 5 { return 2; }
        \\    if v.swap_remove(0) != 1 || v.len() != 3 || v[0] != 5 || v[1] != 3 { return 3; }
        \\    if v.swap_remove(2) != 4 || v.remove(1) != 3 || v.len() != 1 { return 4; }
        \\
        \\    let mut p: Vec<Pair> = Vec::new();
        \\    p.insert(0, Pair { x: 2, y: 20 });
        \\    p.insert(1, Pair { x: 4, y: 40 });
        \\    p.insert(0, Pair { x: 1, y: 10 });
        \\    p.insert(2, Pair { x: 3, y: 30 });
        \\    if p.len() != 4 || p[0].x != 1 || p[1].y != 20 || p[2].x != 3 || p[3].y != 40 { return 5; }
        \\    let removed = p.remove(0);
        \\    let swapped = p.swap_remove(0);
        \\    if removed.x != 1 || removed.y != 10 || swapped.x != 2 || swapped.y != 20 { return 6; }
        \\    if p.len() != 2 || p[0].x != 4 || p[0].y != 40 || p[1].x != 3 || p[1].y != 30 { return 7; }
        \\
        \\    let mut text = String::from("a");
        \\    text += "b";
        \\    let ptr = &mut text;
        \\    *ptr += "c";
        \\    if !(text.as_str() == "abc") { return 8; }
        \\    let mut empty = Cow::from("");
        \\    empty += "hello";
        \\    if !(empty.as_ref() == "hello") { return 9; }
        \\    let mut word = Cow::Borrowed("a");
        \\    word += "b";
        \\    if !(word.as_ref() == "ab") { return 10; }
        \\    let dest = &mut word;
        \\    *dest += Cow::Borrowed("c");
        \\    if !(word.as_ref() == "abc") { return 11; }
        \\    0
        \\}
    ;
    _ = try compileRunAndVerifyMachO(testing.allocator, testing.io, "vec_append", src, "/tmp/blaze_e2e_vec_append", 0);
}

test "e2e: nested match and if infer large tuple payloads after a leading None" {
    const src =
        \\struct BigPayload { vals: [u64; 4] }
        \\enum State { Group { a: u64, b: u64 }, Alt(BigPayload) }
        \\fn pop_group(with_alt: bool) -> u64 {
        \\    let mut stack: Vec<State> = Vec::new();
        \\    stack.push(State::Group { a: 3, b: 5 });
        \\    if with_alt {
        \\        stack.push(State::Alt(BigPayload { vals: [11, 13, 17, 19] }));
        \\    }
        \\    let (a, b, alt) = match stack.pop() {
        \\        Some(State::Group { a, b }) => (a, b, None),
        \\        Some(State::Alt(payload)) => match stack.pop() {
        \\            Some(State::Group { a, b }) => (a, b, Some(payload)),
        \\            None | Some(State::Alt(_)) => return 0,
        \\        },
        \\        None => return 0,
        \\    };
        \\    match alt {
        \\        Some(mut p) => {
        \\            p.vals[0] = 99;
        \\            a + b + p.vals[0] + p.vals[3]
        \\        }
        \\        None => a + b,
        \\    }
        \\}
        \\fn choose(cond: bool) -> u64 {
        \\    let big = BigPayload { vals: [23, 29, 31, 37] };
        \\    let (tag, alt) = if cond { (1u64, None) } else { (2u64, Some(big)) };
        \\    match alt {
        \\        Some(p) => tag + p.vals[0] + p.vals[3],
        \\        None => tag,
        \\    }
        \\}
        \\pub fn main() -> u64 {
        \\    if pop_group(false) != 8 { return 1; }
        \\    if pop_group(true) != 126 { return 2; }
        \\    if choose(true) != 1 { return 3; }
        \\    if choose(false) != 62 { return 4; }
        \\    42
        \\}
    ;
    _ = try compileRunAndVerifyMachO(testing.allocator, testing.io, "branch_payload", src, "/tmp/blaze_e2e_branch_payload", 42);
}

test "live patches native derives execute in JIT and signed Mach-O" {
    const src =
        \\#[derive(Debug, Clone, PartialEq, Default, Hash)]
        \\struct Point { x: u64, y: u64 }
        \\fn main() -> u64 {
        \\    let mut p = Point::default();
        \\    p.x = 42;
        \\    let q = p.clone();
        \\    if p == q { q.x + q.y } else { 1 }
        \\}
    ;
    _ = try compileRunAndVerifyMachO(testing.allocator, testing.io, "derive_point", src, "/tmp/blaze_e2e_derive_point", 42);
}

test "live patches serde opt-out preserves independent Error expansion" {
    const cli = @import("../cli/check_cmd.zig");
    const a = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const path = try tmp.dir.realPathFileAlloc(io, ".", a);
    defer a.free(path);
    const file = try std.fs.path.join(a, &.{ path, "main.rs" });
    defer a.free(file);
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data =
        \\#[derive(Serialize, Deserialize)]
        \\struct Wire { value: u32 }
        \\#[derive(Error)]
        \\enum Fault { #[error("bad")] Bad }
        \\fn main() -> u64 { 42 }
    });
    for ([_][]const u8{ "", "--disable-patch=serde_derive", "--no-patches" }, 0..) |flag, n| {
        var opts = try cli.PatchOptions.init(.empty);
        var i: usize = 0;
        if (n != 0) try testing.expect(try opts.consume(&.{flag}, &i));
        var ws = try cli.loadPatched(.{ .path = file }, a, io, .{}, opts.policy(), null);
        defer ws.deinit(a);
        const src = ws.files.items(.src)[0];
        try testing.expectEqual(n == 0, std.mem.find(u8, src, "impl ::serde::Serialize for Wire") != null);
        try testing.expectEqual(n == 0, std.mem.find(u8, src, "::serde::Deserialize<") != null);
        try testing.expectEqual(n != 2, std.mem.find(u8, src, "::core::error::Error for Fault") != null);
        try testing.expectEqual(0, ws.totalParseErrors());
        try testing.expectEqual(0, ws.totalInvalidTokens());
    }
}

test "live patches fused release matches separate release after inlining" {
    const a = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data =
        \\#[derive(Debug, Clone, PartialEq, Default, Hash)]
        \\struct Point { x: u64, y: u64 }
        \\fn main() -> u64 {
        \\    let p = Point { x: 42, y: 0 };
        \\    let q = p.clone();
        \\    if p == q { q.x } else { 1 }
        \\}
    });
    const root = try tmp.dir.realPathFileAlloc(io, "main.rs", a);
    defer a.free(root);
    const out = try std.fs.path.join(a, &.{ std.fs.path.dirname(root).?, "point" });
    defer a.free(out);
    var sink = Io.Writer.Allocating.init(a);
    defer sink.deinit();
    var opts: build.BuildOptions = .{ .silent = true, .release = true, .target = .{ .positional = root }, .out = out, .stats = false };
    try testing.expectEqual(0, try build.emitBuild(a, io, &sink.writer, opts));
    const fused = try tmp.dir.readFileAlloc(io, "point", a, .limited(1024 * 1024));
    defer a.free(fused);
    opts.load.jobs = 1;
    try testing.expectEqual(0, try build.emitBuild(a, io, &sink.writer, opts));
    const separate = try tmp.dir.readFileAlloc(io, "point", a, .limited(1024 * 1024));
    defer a.free(separate);
    try testing.expectEqualSlices(u8, separate, fused);
}

fn expectProgramOutput(src: []const u8, expected: []const u8) !void {
    const a = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data = src });
    const exe = try Io.Dir.cwd().realPathFileAlloc(io, "zig-out/bin/blaze", a);
    defer a.free(exe);
    const run = try std.process.run(a, io, .{ .argv = &.{ exe, "run", "main.rs" }, .cwd = .{ .dir = tmp.dir } });
    defer a.free(run.stdout);
    defer a.free(run.stderr);
    errdefer std.debug.print("{s}", .{run.stderr});
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, run.term);
    try testing.expectEqualStrings(expected, run.stdout);
}

test "library bodies u128 rotation and checked arithmetic" {
    try expectProgramOutput(
        \\fn main() {
        \\    let n = (1u128 << 127) | 3;
        \\    println!("{} {}", n.rotate_left(129) as u64, n.rotate_right(127).leading_zeros());
        \\    println!("{} {}", n.checked_mul(2).is_none(), n.checked_add(4).unwrap() as u64);
        \\}
    , "7 125\ntrue 7\n");
}

test "library bodies checked and wrapping shifts" {
    try expectProgramOutput(
        \\fn main() {
        \\    println!("{} {}", 1u128.wrapping_shl(129) as u64, 1u128.checked_shr(128).is_none());
        \\    let (value, overflow) = (-8i8).overflowing_shr(10);
        \\    println!("{} {} {}", value, overflow, 1u16.checked_shl(15).unwrap());
        \\}
    , "2 true\n-2 true 32768\n");
}

test "library bodies powers and division boundaries" {
    try expectProgramOutput(
        \\fn main() {
        \\    let hi = 1u128 << 126;
        \\    println!("{} {} {}", (hi - 1).next_power_of_two() == hi, 129u8.checked_next_power_of_two().is_none(), 4u8.is_multiple_of(2));
        \\    println!("{} {} {}", i8::MIN.wrapping_div(-1), i32::MIN.saturating_div(-1), (-9i64).wrapping_rem(4));
        \\}
    , "true true true\n-128 2147483647 -1\n");
}

test "library bodies float signs and special values" {
    try expectProgramOutput(
        \\fn main() {
        \\    let neg = f32::from_bits(0x80000000u32);
        \\    println!("{} {} {}", neg.is_sign_negative(), 0.0f64.is_sign_positive(), neg.to_bits());
        \\    println!("{} {} {}", f32::NAN.is_nan(), f64::NEG_INFINITY.is_infinite(), f64::NAN.is_finite());
        \\}
    , "true true 2147483648\ntrue true false\n");
}

test "library bodies float math module" {
    try expectProgramOutput(
        \\fn main() {
        \\    println!("{} {} {}", 4f32.sqrt() == 2.0, (-2.5f64).round() == -3.0, 1.5f32.trunc() == 1.0);
        \\    println!("{} {}", (-1.1f64).floor() == -2.0, 4.1f32.ceil() == 5.0);
        \\}
    , "true true true\ntrue true\n");
}

test "library bodies float neighbors and reciprocal" {
    try expectProgramOutput(
        \\fn main() {
        \\    println!("{} {} {}", 0.0f64.next_up().to_bits(), 0.0f32.next_down().to_bits(), 2.0f32.recip() == 0.5);
        \\    println!("{} {}", 1.0f64.next_up().next_down() == 1.0, f32::INFINITY.next_up().is_infinite());
        \\}
    , "1 2147483649 true\ntrue true\n");
}

test "library bodies float abs exp and copysign" {
    try expectProgramOutput(
        \\fn main() {
        \\    println!("{} {} {}", (-3.5f32).abs() == 3.5f32, 0.0f32.exp() == 1.0f32, 2.5f32.copysign(-0.0f32) == -2.5f32);
        \\    println!("{} {} {}", (-3.5f64).abs() == 3.5f64, 0.0f64.exp() == 1.0f64, 2.5f64.copysign(-0.0f64) == -2.5f64);
        \\}
    , "true true true\ntrue true true\n");
}

test "library bodies Result payload projections" {
    try expectProgramOutput(
        \\fn main() {
        \\    let n: Result<u128, i32> = Ok(1u128 << 80);
        \\    let e: Result<u128, i32> = Err(-7);
        \\    println!("{} {}", n.ok().unwrap() >> 80 == 1, e.err().unwrap());
        \\    let no: Result<i32, i32> = Err(9);
        \\    let yes: Result<i32, i32> = Ok(10);
        \\    println!("{} {}", no.ok().is_none(), yes.err().is_none());
        \\}
    , "true -7\ntrue true\n");
}

test "library bodies parse error Display" {
    try expectProgramOutput(
        \\fn main() { match "12x".parse::<i32>() { Ok(_) => (), Err(e) => println!("bad: {e}") } }
    , "bad: invalid digit found in string\n");
}

test "library bodies nested Debug" {
    try expectProgramOutput(
        \\use std::collections::HashMap;
        \\fn main() { let mut m = HashMap::new(); m.insert(1, Some(vec![(2, (3, 4))])); println!("{:?}", m); }
    , "{1: Some([(2, (3, 4))])}\n");
}

test "library bodies stable sort_by_key" {
    try expectProgramOutput(
        \\fn main() { let mut v = vec![21, 12, 11]; v.sort_by_key(|n| n % 10); println!("{} {} {}", v[0], v[1], v[2]); }
    , "21 11 12\n");
}

test "library bodies chained iterators" {
    try expectProgramOutput(
        \\fn main() { let n: i32 = (1..9).filter(|x| x % 2 == 0).map(|x| x * x).take(3).sum(); println!("{}", n); }
    , "56\n");
}

test "library bodies char methods" {
    try expectProgramOutput(
        \\fn main() { println!("{} {} {}", 'λ'.is_alphabetic(), 'λ'.len_utf8(), 'f'.to_digit(16).unwrap()); }
    , "true 2 15\n");
}

test "library bodies slice windows and chunks" {
    try expectProgramOutput(
        \\fn main() { let s = &[1, 2, 3, 4, 5]; for w in s.windows(3) { println!("{}", w[2]); } for c in s.chunks(2) { println!("{}", c.len()); } }
    , "3\n4\n5\n2\n2\n1\n");
}
