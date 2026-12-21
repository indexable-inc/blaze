const std = @import("std");
const testing = std.testing;
const Io = std.Io;
const workspace = @import("../sema/workspace/mod.zig");
const resolve = @import("../sema/resolve/mod.zig");
const typeck = @import("../sema/typeck.zig");
const lower = @import("../sema/lower.zig");
const macho = @import("../codegen/macho.zig");
const ripgrep_root = @import("../e2e_tests.zig").ripgrep_root;
const elapsedMs = @import("../e2e_tests.zig").elapsedMs;
const compileRunAndVerifyMachO = @import("../e2e_tests.zig").compileRunAndVerifyMachO;
const compileNative = @import("../e2e_tests.zig").compileNative;
const checkSignature = @import("../e2e_tests.zig").checkSignature;

// ============================================================================
// Test 3: Real `grep-matcher` `ByteSet` + `Match` + `memchr::memchr` From `.rs`!
// ============================================================================

test "e2e 3: real grep-matcher ByteSet + Match + memchr::memchr -> MAP_JIT + signed Mach-O exits 13" {
    const gpa = testing.allocator;
    const io = testing.io;

    const grep_matcher_rs =
        \\#![no_std]
        \\
        \\pub struct Match {
        \\    start: usize,
        \\    end: usize,
        \\}
        \\
        \\impl Match {
        \\    pub fn new(start: usize, end: usize) -> Match {
        \\        assert!(start <= end);
        \\        Match { start, end }
        \\    }
        \\
        \\    pub fn start(&self) -> usize {
        \\        self.start
        \\    }
        \\
        \\    pub fn end(&self) -> usize {
        \\        self.end
        \\    }
        \\
        \\    pub fn len(&self) -> usize {
        \\        self.end - self.start
        \\    }
        \\}
        \\
        \\pub struct ByteSet([u64; 4]);
        \\
        \\impl ByteSet {
        \\    pub fn empty() -> ByteSet {
        \\        ByteSet([0; 4])
        \\    }
        \\
        \\    pub fn add(&mut self, byte: u8) {
        \\        let bucket = byte / 64;
        \\        let bit = byte % 64;
        \\        self.0[usize::from(bucket)] |= 1 << bit;
        \\    }
        \\
        \\    pub fn remove(&mut self, byte: u8) {
        \\        let bucket = byte / 64;
        \\        let bit = byte % 64;
        \\        self.0[usize::from(bucket)] &= !(1 << bit);
        \\    }
        \\
        \\    pub fn contains(&self, byte: u8) -> bool {
        \\        let bucket = byte / 64;
        \\        let bit = byte % 64;
        \\        (self.0[usize::from(bucket)] & (1 << bit)) != 0
        \\    }
        \\
        \\    pub fn is_empty(&self) -> bool {
        \\        self.0[0] == 0 && self.0[1] == 0 && self.0[2] == 0 && self.0[3] == 0
        \\    }
        \\}
        \\
        \\pub fn find_first_matching_needle(haystack: &[u8], allowed: &ByteSet, needle: u8) -> Option<Match> {
        \\    if !allowed.contains(needle) {
        \\        return None;
        \\    }
        \\    match memchr::memchr(needle, haystack) {
        \\        Some(pos) => Some(Match::new(pos, pos + 1)),
        \\        None => None,
        \\    }
        \\}
        \\
        \\pub fn main() -> usize {
        \\    let mut bs = ByteSet::empty();
        \\    if !bs.is_empty() {
        \\        return 101;
        \\    }
        \\    bs.add(b'z');
        \\    bs.add(b'r');
        \\    bs.remove(b'z');
        \\    if bs.contains(b'z') || !bs.contains(b'r') || bs.is_empty() {
        \\        return 102;
        \\    }
        \\    let hay: &[u8] = b"hello_blaze_ripgrep";
        \\    match find_first_matching_needle(hay, &bs, b'r') {
        \\        Some(m) => {
        \\            if m.len() == 1 {
        \\                m.start() // index 12!
        \\            } else {
        \\                103
        \\            }
        \\        }
        \\        None => 104,
        \\    }
        \\}
    ;

    const r = try compileRunAndVerifyMachO(
        gpa,
        io,
        "grep_matcher_live",
        grep_matcher_rs,
        "/tmp/blaze_e2e_grep_matcher",
        12,
    );
    try testing.expectEqual(@as(u32, 1), r.sysroot_crates);

    std.debug.print(
        "\n[E2E-3] grep-matcher ByteSet+Match+memchr: exit=12 codesign=PASS code_words={d} cold={d:.3}ms\n",
        .{ r.code_words, r.cold_ms },
    );
}

// ============================================================================
// Test 13: Real multi-crate upstream ripgrep CLI search binary (`blaze build`)
// using unmodified `grep_matcher` + `searcher/src/lines.rs` (`LineIter`) +
// `globset/src/fnv.rs` (`Hasher`) + `printer/src/counter.rs` (`CounterWriter`)
// ============================================================================

test "e2e 13: upstream ripgrep CLI search binary (grep_matcher + lines + fnv + counter) -> codesign + live file search" {
    try @import("../e2e_tests.zig").requireAppleSilicon();
    const gpa = testing.allocator;
    const io = testing.io;

    const driver_src =
        \\use std::io::Write;
        \\use std::hash::Hasher as _;
        \\use grep_matcher::{LineTerminator, Match};
        \\use grep_lines::{LineIter, without_terminator};
        \\use counter::CounterWriter;
        \\
        \\fn contains_bytes(haystack: &[u8], needle: &[u8]) -> Option<Match> {
        \\    if needle.is_empty() { return Some(Match::new(0, 0)); }
        \\    if needle.len() > haystack.len() { return None; }
        \\    let mut i = 0usize;
        \\    let limit = haystack.len() - needle.len();
        \\    while i <= limit {
        \\        if &haystack[i..i + needle.len()] == needle {
        \\            return Some(Match::new(i, i + needle.len()));
        \\        }
        \\        i += 1;
        \\    }
        \\    None
        \\}
        \\
        \\fn main() {
        \\    let mut args = std::env::args();
        \\    let _prog = args.next();
        \\    let needle = args.next().unwrap();
        \\    let path = args.next().unwrap();
        \\    let data = std::fs::read(&path).unwrap();
        \\
        \\    // Unmodified upstream ripgrep/crates/globset/src/fnv.rs (FNV-1a 64-bit)
        \\    let mut hasher = fnv::Hasher::default();
        \\    hasher.write(b"hello");
        \\    assert_eq!(hasher.finish(), 0xa430d84680aabd0b);
        \\
        \\    // Unmodified upstream ripgrep/crates/printer/src/counter.rs
        \\    let mut cw = CounterWriter::new(0u64);
        \\    cw.reset_count();
        \\    assert_eq!(cw.total_count(), 0);
        \\    assert_eq!(cw.into_inner(), 0);
        \\
        \\    // Unmodified upstream ripgrep/crates/matcher/src/lib.rs + searcher/src/lines.rs
        \\    let term = LineTerminator::byte(b'\n');
        \\    let mut it = LineIter::new(b'\n', &data);
        \\    while let Some(line) = it.next() {
        \\        let stripped = without_terminator(line, term);
        \\        if let Some(_m) = contains_bytes(stripped, needle.as_bytes()) {
        \\            std::io::stdout().write_all(line).unwrap();
        \\        }
        \\    }
        \\}
    ;

    const target_file = ripgrep_root ++ "/crates/matcher/src/lib.rs";
    const macho_path = "/tmp/blaze_e2e_rung3_rg_cli";

    const t0 = Io.Clock.Timestamp.now(io, .boot);
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, io, "rg_cli", driver_src, .{
        .deps = &.{
            .{ .name = "grep_matcher", .path = ripgrep_root ++ "/crates/matcher/src/lib.rs" },
            .{ .name = "grep_lines", .path = ripgrep_root ++ "/crates/searcher/src/lines.rs" },
            .{ .name = "fnv", .path = ripgrep_root ++ "/crates/globset/src/fnv.rs" },
            .{ .name = "counter", .path = ripgrep_root ++ "/crates/printer/src/counter.rs" },
        },
    });
    defer ws.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), ws.totalParseErrors());
    try testing.expectEqual(@as(u32, 0), ws.totalInvalidTokens());

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);

    var lowered_bin = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .native, .emit_macho_entry = true });
    defer lowered_bin.deinit(gpa);
    var compiled_bin = try compileNative(gpa, &lowered_bin.module);
    defer compiled_bin.deinit(gpa);
    try macho.writeExecutableFile(gpa, io, macho_path, &compiled_bin, lowered_bin.entry_fn.?, "rg_cli");
    defer Io.Dir.deleteFileAbsolute(io, macho_path) catch {};
    const t1 = Io.Clock.Timestamp.now(io, .boot);

    try checkSignature(macho_path);

    const run_res = try std.process.run(gpa, io, .{
        .argv = &.{ macho_path, "pub struct Match", target_file },
    });
    defer gpa.free(run_res.stdout);
    defer gpa.free(run_res.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, run_res.term);
    try testing.expectEqualStrings("pub struct Match {\n", run_res.stdout);

    std.debug.print(
        "\n[E2E-13] upstream ripgrep CLI (matcher+lines+fnv+counter): codesign=PASS exit=0 match={s} code_words={d} cold={d:.3}ms\n",
        .{ std.mem.trimEnd(u8, run_res.stdout, "\n"), compiled_bin.code_words, elapsedMs(t0, t1) },
    );
}

test "e2e 17: multi-crate upstream ripgrep recursive walker CLI (matcher+lines+fnv+pathutil+counter+escape)" {
    try @import("../e2e_tests.zig").requireAppleSilicon();
    const gpa = testing.allocator;
    const io = testing.io;
    Io.Dir.cwd().access(io, ripgrep_root, .{}) catch |err| switch (err) {
        error.FileNotFound => return error.SkipZigTest,
        else => return err,
    };

    const driver_src =
        \\use std::borrow::Cow;
        \\use std::hash::Hasher as _;
        \\use std::io::Write;
        \\use std::path::PathBuf;
        \\use grep_matcher::{LineTerminator, Match};
        \\use grep_lines::{LineIter, without_terminator};
        \\use counter::CounterWriter;
        \\
        \\struct Stats { files: u64, matches: u64, bytes_written: u64 }
        \\
        \\fn walk(root: &PathBuf, needle: &[u8], stats: &mut Stats) {
        \\    for entry in std::fs::read_dir(root).unwrap() {
        \\        let path = entry.unwrap().path();
        \\        if std::fs::metadata(&path).unwrap().is_dir() {
        \\            walk(&path, needle, stats);
        \\        } else {
        \\            stats.files += 1;
        \\            let data = std::fs::read(&path).unwrap();
        \\            let mut lines = LineIter::new(b'\n', &data);
        \\            let mut number = 0u64;
        \\            while let Some(line) = lines.next() {
        \\                number += 1;
        \\                let text = without_terminator(line, LineTerminator::byte(b'\n'));
        \\                if text == needle {
        \\                    let m = Match::new(0, text.len());
        \\                    let name = pathutil::normalize_path(Cow::Borrowed(path.to_str().unwrap().as_bytes()));
        \\                    let record = format!("{}:{}:{}\n", escape::escape(name.as_ref()), number, escape::escape(&text[m.start()..m.end()]));
        \\                    std::io::stdout().write_all(record.as_bytes()).unwrap();
        \\                    stats.bytes_written += record.len() as u64;
        \\                    stats.matches += 1;
        \\                }
        \\            }
        \\        }
        \\    }
        \\}
        \\
        \\fn main() {
        \\    let mut args = std::env::args();
        \\    let _prog = args.next();
        \\    let needle = args.next().unwrap();
        \\    let root = PathBuf::from(args.next().unwrap());
        \\    let mut hasher = fnv::Hasher::default();
        \\    hasher.write(b"hello");
        \\    assert_eq!(hasher.finish(), 0xa430d84680aabd0b);
        \\    let mut cw = CounterWriter::new(0u64);
        \\    cw.reset_count();
        \\    assert_eq!(cw.total_count(), 0);
        \\    let mut stats = Stats { files: 0, matches: 0, bytes_written: 0 };
        \\    walk(&root, needle.as_bytes(), &mut stats);
        \\    println!("SUMMARY files={} matches={} bytes_written={}", stats.files, stats.matches, stats.bytes_written);
        \\}
    ;
    const macho_path = "/tmp/blaze_e2e17_rg_cli";
    const t0 = Io.Clock.Timestamp.now(io, .boot);
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, io, "rg_walk", driver_src, .{
        .deps = &.{
            .{ .name = "grep_matcher", .path = ripgrep_root ++ "/crates/matcher/src/lib.rs" },
            .{ .name = "grep_lines", .path = ripgrep_root ++ "/crates/searcher/src/lines.rs" },
            .{ .name = "fnv", .path = ripgrep_root ++ "/crates/globset/src/fnv.rs" },
            .{ .name = "pathutil", .path = ripgrep_root ++ "/crates/globset/src/pathutil.rs" },
            .{ .name = "escape", .path = ripgrep_root ++ "/crates/cli/src/escape.rs" },
            .{ .name = "counter", .path = ripgrep_root ++ "/crates/printer/src/counter.rs" },
        },
    });
    defer ws.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), ws.totalParseErrors());
    try testing.expectEqual(@as(u32, 0), ws.totalInvalidTokens());

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);

    var lowered_bin = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .native, .emit_macho_entry = true });
    defer lowered_bin.deinit(gpa);
    var compiled_bin = try compileNative(gpa, &lowered_bin.module);
    defer compiled_bin.deinit(gpa);
    try macho.writeExecutableFile(gpa, io, macho_path, &compiled_bin, lowered_bin.entry_fn.?, "rg_walk");
    defer Io.Dir.deleteFileAbsolute(io, macho_path) catch {};
    const t1 = Io.Clock.Timestamp.now(io, .boot);

    try checkSignature(macho_path);

    const run_res = try std.process.run(gpa, io, .{
        .argv = &.{ macho_path, "pub struct Match {", ripgrep_root ++ "/crates" },
    });
    defer gpa.free(run_res.stdout);
    defer gpa.free(run_res.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, run_res.term);

    const start = std.mem.indexOf(u8, run_res.stdout, "SUMMARY files=") orelse return error.MissingSummary;
    const records = run_res.stdout[0..start];
    try testing.expect(std.mem.indexOf(u8, records, "matcher/src/lib.rs:69:pub struct Match {\n") != null);
    const summary = std.mem.trimEnd(u8, run_res.stdout[start..], "\n");
    var fields = std.mem.splitScalar(u8, summary["SUMMARY ".len..], ' ');
    var counts: [3]usize = undefined;
    for ([_][]const u8{ "files=", "matches=", "bytes_written=" }, &counts) |prefix, *count| {
        const field = fields.next() orelse return error.MissingSummaryField;
        try testing.expect(std.mem.startsWith(u8, field, prefix));
        count.* = try std.fmt.parseInt(usize, field[prefix.len..], 10);
    }
    try testing.expect(counts[0] >= 100);
    try testing.expect(counts[1] >= 1);
    try testing.expect(counts[2] > 0);
    try testing.expectEqual(records.len, counts[2]);
    try testing.expectEqual(std.mem.countScalar(u8, records, '\n'), counts[1]);
    std.debug.print("\n[E2E-17] upstream ripgrep recursive walker CLI: codesign=PASS exit=0 {s} cold={d:.3}ms\n", .{ summary, elapsedMs(t0, t1) });
}
