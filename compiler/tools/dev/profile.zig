//! Convert macOS `sample(1)` or Linux ELF (`perf script`, `perf report`, raw PC) reports without attaching.
const std = @import("std");
const r = @import("run.zig");
const S = []const u8;
const convert = @import("sample_report").convert;

pub const usage =
    \\dev profile MAP REPORT COUNTS   import a saved macOS sample or Linux perf report for a native speed build
    \\  blaze build --opt speed --profile-map MAP
    \\  macOS: capture a running build with sample PID 10 -file REPORT.
    \\  Linux: record with perf record -g -- PROGRAM, then perf script > REPORT
    \\         (or perf report --stdio --no-demangle -n > REPORT; add `# elf-digest: HEX` / `# dso: PATH` to bind).
    \\  dev profile MAP REPORT COUNTS
    \\  blaze build --opt speed --profile COUNTS
    \\  Use new paths. Call-graph reports credit callers and recursive frames (inclusive counts).
    \\  Zero means unseen in this run. A dash means the function emitted no instructions.
    \\
;

pub fn run(d: *r.Dev, args: []const S) !r.Exit {
    if (args.len != 3) return error.Usage;
    const dir = std.Io.Dir.cwd();
    const map = try dir.readFileAlloc(d.io, args[0], d.a, .limited(64 << 20));
    const report = try dir.readFileAlloc(d.io, args[1], d.a, .limited(256 << 20));
    const counts = try convert(d.a, map, report);
    try dir.writeFile(d.io, .{ .sub_path = args[2], .data = counts, .flags = .{ .exclusive = true } });
    try d.say("blaze build --opt speed --profile {s}\n", .{args[2]});
    return .ok;
}

test "native samples count slid call graph frames once and reject stale reports" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const map =
        "blaze-macho-v1 abababababababababababababababab 4030 4000 4010 4020\nblaze-samples-v1 arm 1\n-\tf\n-\tg\n-\th\n";
    const images = "\nBinary Images:\n  0x100000 - 0x110000 +app (0) <ABABABAB-ABAB-ABAB-ABAB-ABABABABABAB> /app\n";
    const report =
        "Call graph:\n    7 Thread_42\n    + 7 ??? (in app)  [0x104000]\n    + ! 4 g  (in app) + 0,4,...  [0x104010,0x104014,...]\n    + : 3 f  (in app) + 8  [0x104008]\n    + | 1 start [0x104030]\nTotal number in stack:\n  4 g [0x104010]" ++ images;
    try t.expectEqualStrings("blaze-samples-v1 arm 1\n10\tf\n4\tg\n0\th\n", try convert(a, map, report));
    try t.expectError(error.ProfileImageMismatch, convert(a, map, "Call graph:\nBinary Images:\n"));
    try t.expectError(error.NoProgramSamples, convert(a, map, "Call graph:\n  1 other [0x1]" ++ images));
    try t.expectError(
        error.Overflow,
        convert(a, map, "Call graph:\n  18446744073709551615 f [0x104000]\n  1 f [0x104000]" ++ images),
    );
}

test "native samples skip empty function ranges without losing their symbol rows" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const prefix = "blaze-macho-v1 abababababababababababababababab 4030 ";
    const rows = "\nblaze-samples-v1 arm 1\n-\ta\n-\tb\n-\tc\n-\td\n-\te\n-\tf\n";
    const report =
        \\Call graph:
        \\  3 b [0x104000]
        \\  2 b [0x10400c]
        \\  4 d [0x104010]
        \\  9 outside [0x104030]
        \\Binary Images:
        \\  0x100000 - 0x110000 +app (0) <ABABABAB-ABAB-ABAB-ABAB-ABABABABABAB> /app
    ;
    try t.expectEqualStrings(
        "blaze-samples-v1 arm 1\n-\ta\n5\tb\n-\tc\n4\td\n0\te\n-\tf\n",
        try convert(a, prefix ++ "4000 4000 4010 4010 4020 4030" ++ rows, report),
    );
    try t.expectError(error.InvalidMap, convert(a, prefix ++ "4000 4010 4000 4010 4020 4030" ++ rows, report));
    try t.expectError(error.InvalidMap, convert(a, prefix ++ "4000 4000 4010 4010 4020 4034" ++ rows, report));
    try t.expectError(error.InvalidMap, convert(a, prefix ++ "4030 4030 4030 4030 4030 4030" ++ rows, report));
}
