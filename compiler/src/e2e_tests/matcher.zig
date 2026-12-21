const std = @import("std");
const testing = std.testing;
const Io = std.Io;
const workspace = @import("../sema/workspace/mod.zig");
const resolve = @import("../sema/resolve/mod.zig");
const typeck = @import("../sema/typeck.zig");
const lower = @import("../sema/lower.zig");
const jit = @import("../codegen/jit.zig");
const macho = @import("../codegen/macho.zig");
const ripgrep_root = @import("../e2e_tests.zig").ripgrep_root;
const elapsedMs = @import("../e2e_tests.zig").elapsedMs;
const runUpstreamTests = @import("../e2e_tests.zig").runUpstreamTests;
const compileNative = @import("../e2e_tests.zig").compileNative;
const checkSignature = @import("../e2e_tests.zig").checkSignature;
const checkExit = @import("../e2e_tests.zig").checkExit;

// ============================================================================
// Test 7: REAL Unmodified Upstream `ripgrep/crates/matcher/src/{lib,interpolate}.rs`!
// ============================================================================

const MatcherFixture = struct {
    const driver_src =
        \\use grep_matcher::{
        \\    ByteSet, Captures, LineMatchKind, LineTerminator, Match, Matcher, NoCaptures, NoError,
        \\};
        \\
        \\struct ByteMatcher {
        \\    needle: u8,
        \\}
        \\
        \\impl Matcher for ByteMatcher {
        \\    type Captures = NoCaptures;
        \\    type Error = NoError;
        \\
        \\    fn find_at(&self, haystack: &[u8], at: usize) -> Result<Option<Match>, NoError> {
        \\        if at > haystack.len() {
        \\            return Ok(None);
        \\        }
        \\        match memchr::memchr(self.needle, &haystack[at..]) {
        \\            Some(rel) => Ok(Some(Match::new(at + rel, at + rel + 1))),
        \\            None => Ok(None),
        \\        }
        \\    }
        \\
        \\    fn new_captures(&self) -> Result<NoCaptures, NoError> {
        \\        Ok(NoCaptures::new())
        \\    }
        \\}
        \\
        \\struct TwoCaps {
        \\    g0: Match,
        \\    g1: Match,
        \\    g2: Match,
        \\}
        \\
        \\impl Captures for TwoCaps {
        \\    fn len(&self) -> usize {
        \\        3
        \\    }
        \\
        \\    fn get(&self, i: usize) -> Option<Match> {
        \\        match i {
        \\            0 => Some(self.g0),
        \\            1 => Some(self.g1),
        \\            2 => Some(self.g2),
        \\            _ => None,
        \\        }
        \\    }
        \\}
        \\
        \\pub fn main() -> u64 {
        \\    // 1. Upstream `Match`: new, zero, len, offset, with_start, with_end, Index<Match>, PartialEq, Clone
        \\    let m = Match::new(2, 5);
        \\    if m.len() != 3 || m.is_empty() {
        \\        return 1;
        \\    }
        \\    let shifted = m.offset(4);
        \\    if shifted.start() != 6 || shifted.end() != 9 {
        \\        return 2;
        \\    }
        \\    let ws = m.with_start(3).with_end(6);
        \\    if ws != Match::new(3, 6) || ws == m {
        \\        return 3;
        \\    }
        \\    let mc = m.clone();
        \\    if mc != m || !Match::zero(5).is_empty() {
        \\        return 4;
        \\    }
        \\    let bytes: &[u8] = b"abcdefghi";
        \\    if &bytes[m] != b"cde" {
        \\        return 5;
        \\    }
        \\
        \\    // 2. Upstream `LineTerminator`: byte, crlf, default, as_byte, as_bytes, is_crlf, is_suffix
        \\    let lt_lf = LineTerminator::byte(b'\n');
        \\    let lt_crlf = LineTerminator::crlf();
        \\    let lt_def = LineTerminator::default();
        \\    if lt_lf.is_crlf() || !lt_crlf.is_crlf() || lt_lf != lt_def {
        \\        return 6;
        \\    }
        \\    if lt_lf.as_byte() != b'\n' || lt_crlf.as_byte() != b'\n' {
        \\        return 7;
        \\    }
        \\    if lt_lf.as_bytes() != b"\n" || lt_crlf.as_bytes() != b"\r\n" {
        \\        return 8;
        \\    }
        \\    if !lt_lf.is_suffix(b"hello\n") || lt_lf.is_suffix(b"hello") {
        \\        return 9;
        \\    }
        \\
        \\    // 3. Upstream `ByteSet`: empty, full, add, add_all, remove, remove_all, contains
        \\    let mut bs = ByteSet::empty();
        \\    bs.add(b'z');
        \\    bs.add_all(b'a', b'c');
        \\    bs.remove(b'b');
        \\    if !bs.contains(b'z') || !bs.contains(b'a') || bs.contains(b'b') || !bs.contains(b'c') {
        \\        return 10;
        \\    }
        \\    let mut full = ByteSet::full();
        \\    full.remove_all(b'0', b'9');
        \\    if full.contains(b'5') || !full.contains(b'x') {
        \\        return 11;
        \\    }
        \\
        \\    // 4. Upstream `NoCaptures` + `Captures` trait default method `is_empty`
        \\    let nc = NoCaptures::new();
        \\    if !nc.is_empty() || nc.len() != 0 {
        \\        return 12;
        \\    }
        \\
        \\    // 5. Custom `impl Matcher` exercising upstream default methods + blanket `impl<'a, M> Matcher for &'a M`!
        \\    let bm = ByteMatcher { needle: b'a' };
        \\    let hay: &[u8] = b"banana";
        \\    if !bm.is_match(hay).unwrap() || bm.is_match(b"xyz").unwrap() {
        \\        return 13;
        \\    }
        \\    let first = bm.find(hay).unwrap().unwrap();
        \\    if first != Match::new(1, 2) {
        \\        return 14;
        \\    }
        \\    // Blanket `&M` dispatch:
        \\    let bm_ref = &bm;
        \\    if !bm_ref.is_match(hay).unwrap() {
        \\        return 15;
        \\    }
        \\    // `find_candidate_line` -> `LineMatchKind::Confirmed(2)`:
        \\    match bm.find_candidate_line(hay).unwrap() {
        \\        Some(LineMatchKind::Confirmed(pos)) => {
        \\            if pos != 2 {
        \\                return 16;
        \\            }
        \\        }
        \\        _ => return 17,
        \\    }
        \\    // `find_iter` (calls `find_iter_at` -> `try_find_iter_at` with nested closure + `Result<Result<_,_>,_>`!):
        \\    let mut count: usize = 0;
        \\    let mut pos_sum: usize = 0;
        \\    bm.find_iter(hay, |mt| {
        \\        count += 1;
        \\        pos_sum += mt.start();
        \\        true
        \\    }).unwrap();
        \\    // 'a' at indices 1, 3, 5 -> count = 3, sum = 9
        \\    if count != 3 || pos_sum != 9 {
        \\        return 18;
        \\    }
        \\    // Upstream `Matcher::replace` into `Vec<u8>`:
        \\    let mut replaced: Vec<u8> = Vec::new();
        \\    bm.replace(b"cat", &mut replaced, |_mt, dst| {
        \\        dst.extend(b"oo");
        \\        true
        \\    }).unwrap();
        \\    if replaced.as_slice() != b"coot" {
        \\        return 19;
        \\    }
        \\
        \\    // 6. Upstream `Captures::interpolate` -> unmodified `interpolate.rs::interpolate` into `Vec<u8>`!
        \\    let src_hay: &[u8] = b"hello world blaze";
        \\    let caps = TwoCaps {
        \\        g0: Match::new(0, 17),
        \\        g1: Match::new(6, 11),  // "world"
        \\        g2: Match::new(12, 17), // "blaze"
        \\    };
        \\    let mut dst: Vec<u8> = Vec::new();
        \\    caps.interpolate(
        \\        |name| -> Option<usize> {
        \\            if name.as_bytes() == b"who" {
        \\                Some(2)
        \\            } else {
        \\                None
        \\            }
        \\        },
        \\        src_hay,
        \\        b"hello $1, ${who} $$!",
        \\        &mut dst,
        \\    );
        \\    if dst.as_slice() != b"hello world, blaze $!" {
        \\        return 20;
        \\    }
        \\
        \\    0
        \\}
    ;
};

test "e2e 7: matcher_crate_e2e — unmodified upstream ripgrep grep-matcher -> MAP_JIT + signed Mach-O exits 0" {
    try @import("../e2e_tests.zig").requireAppleSilicon();
    const gpa = testing.allocator;
    const io = testing.io;

    const matcher_lib_path = ripgrep_root ++ "/crates/matcher/src/lib.rs";

    const t0 = Io.Clock.Timestamp.now(io, .boot);
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, io, "matcher_driver", MatcherFixture.driver_src, .{
        .deps = &.{.{ .name = "grep_matcher", .path = matcher_lib_path }},
    });
    defer ws.deinit(gpa);
    // Verify multi-file crate discovery: driver + lib.rs + sibling interpolate.rs = 3 files, 0 errors!
    try testing.expectEqual(@as(usize, 3), ws.files.len);
    try testing.expectEqual(@as(u32, 0), ws.totalParseErrors());
    try testing.expectEqual(@as(u32, 0), ws.totalInvalidTokens());

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);

    // 1. Live MAP_JIT execution
    var lowered_jit = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .native, .emit_macho_entry = false });
    defer lowered_jit.deinit(gpa);
    var compiled_jit = try compileNative(gpa, &lowered_jit.module);
    defer compiled_jit.deinit(gpa);
    var arena = try jit.JitArena.loadNamed(gpa, &compiled_jit, &lowered_jit.module);
    defer arena.deinit();
    const jit_ret = try arena.call0(lowered_jit.main_fn.?);
    const t1 = Io.Clock.Timestamp.now(io, .boot);
    try testing.expectEqual(@as(u64, 0), jit_ret);

    // 2. Standalone ad-hoc signed Mach-O executable + `codesign --verify --strict` + live execution!
    const macho_path = "/tmp/blaze_e2e_upstream_matcher";
    var lowered_bin = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .native, .emit_macho_entry = true });
    defer lowered_bin.deinit(gpa);
    var compiled_bin = try compileNative(gpa, &lowered_bin.module);
    defer compiled_bin.deinit(gpa);
    try macho.writeExecutableFile(gpa, io, macho_path, &compiled_bin, lowered_bin.entry_fn.?, "matcher_driver");
    defer Io.Dir.deleteFileAbsolute(io, macho_path) catch {};

    try checkSignature(macho_path);

    try checkExit(&.{macho_path}, 0);

    std.debug.print(
        "\n[E2E-7] upstream ripgrep/crates/matcher (1,710 LOC, {d} files): jit=0 macho=0 codesign=PASS lowered_fns={d} code_words={d} cold={d:.3}ms\n",
        .{ ws.files.len, lowered_jit.module.functions.items.len, compiled_jit.code_words, elapsedMs(t0, t1) },
    );
}

test "e2e 9: blaze test live on unmodified upstream ripgrep matcher + searcher/lines + MmapChoice" {
    const gpa = testing.allocator;
    const io = testing.io;
    const t0 = Io.Clock.Timestamp.now(io, .boot);
    const searcher = ripgrep_root ++ "/crates/searcher/src/";
    const lines = try Io.Dir.cwd().readFileAlloc(io, searcher ++ "lines.rs", gpa, .limited(1024 * 1024));
    defer gpa.free(lines);
    const mmap = try Io.Dir.cwd().readFileAlloc(io, searcher ++ "searcher/mmap.rs", gpa, .limited(1024 * 1024));
    defer gpa.free(mmap);
    const cases =
        \\use lines::{LineIter, LineStep};
        \\use mmap::MmapChoice;
        \\#[test]
        \\fn matcher_operations() {
        \\    assert_eq!(main(), 0);
        \\}
        \\#[test]
        \\fn line_boundaries() {
        \\    let text = b"a\nb";
        \\    let mut iter = LineIter::new(b'\n', text);
        \\    assert_eq!(iter.next().unwrap(), b"a\n");
        \\    assert_eq!(iter.next().unwrap(), b"b");
        \\    let mut step = LineStep::new(b'\n', 0, text.len());
        \\    assert_eq!(step.next(text).unwrap(), (0, 2));
        \\    assert_eq!(step.next(text).unwrap(), (2, 3));
        \\}
        \\#[test]
        \\fn mmap_choices() {
        \\    assert!(!MmapChoice::default().is_enabled());
        \\    assert!(!MmapChoice::never().is_enabled());
        \\    let auto = unsafe { MmapChoice::auto() };
        \\    assert!(auto.is_enabled());
        \\}
    ;
    const source = try std.mem.concat(gpa, u8, &.{
        MatcherFixture.driver_src, "\nmod lines {\n", lines, "\n}\nmod mmap {\n", mmap, "\n}\n", cases,
    });
    defer gpa.free(source);
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, io, "searcher", source, .{
        .include_tests = true,
        .deps = &.{.{ .name = "grep_matcher", .path = ripgrep_root ++ "/crates/matcher/src/lib.rs" }},
    });
    defer ws.deinit(gpa);
    try testing.expectEqual(3, ws.files.len);
    try testing.expectEqual(0, ws.totalParseErrors());
    try testing.expectEqual(0, ws.totalInvalidTokens());
    const result = try runUpstreamTests(&ws, null);
    std.debug.print("[E2E-9] {d} passed ({d:.2} ms)\n", .{ result.passed, elapsedMs(t0, Io.Clock.Timestamp.now(io, .boot)) });
    try testing.expect(result.passed >= 16);
    try testing.expectEqual(13, result.lines);
    try testing.expect(result.caught);
}
