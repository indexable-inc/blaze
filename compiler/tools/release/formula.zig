//! Stamp the Homebrew formula from the same SHA256SUMS as the installer.
//! Require an exact filename and one digest per URL before writing anything.
const std = @import("std");
const S = []const u8;

fn checksum(sums: S, filename: S) !S {
    var found: ?S = null;
    var lines = std.mem.tokenizeScalar(u8, sums, '\n');
    while (lines.next()) |line| {
        var fields = std.mem.tokenizeAny(u8, line, " \t\r");
        const digest = fields.next() orelse continue;
        if (!std.mem.eql(u8, fields.next() orelse continue, filename)) continue;
        if (found != null) return error.DuplicateArchive;
        if (fields.next() != null or digest.len != 64 or std.mem.findNone(u8, digest, "0123456789abcdef") != null)
            return error.InvalidChecksum;
        found = digest;
    }
    return found orelse error.MissingArchive;
}

pub fn stamp(a: std.mem.Allocator, source: S, version: S, sums: S) !S {
    if (std.mem.findNone(u8, version, "0123456789.") != null) return error.InvalidVersion;
    _ = std.SemanticVersion.parse(version) catch return error.InvalidVersion;
    var out: std.ArrayList(u8) = .empty;
    errdefer out.deinit(a);
    var seen_version = false;
    var pending: ?S = null;
    var count: usize = 0;
    var lines = std.mem.splitScalar(u8, source, '\n');
    while (lines.next()) |line| {
        const text = std.mem.trimStart(u8, line, " ");
        const indent = line[0 .. line.len - text.len];
        if (std.mem.startsWith(u8, text, "version \"")) {
            if (seen_version) return error.BadFormula;
            seen_version = true;
            try out.print(a, "{s}version \"{s}\"", .{ indent, version });
        } else if (std.mem.startsWith(u8, text, "sha256 \"")) {
            try out.print(a, "{s}sha256 \"{s}\"", .{ indent, pending orelse return error.BadFormula });
            pending = null;
            count += 1;
        } else {
            if (std.mem.startsWith(u8, text, "url ")) {
                if (pending != null) return error.BadFormula;
                const tail = std.mem.cutPrefix(u8, text, "url \"https://blaze-releases.ix.dev/v#{version}/blaze-v#{version}-") orelse return error.BadFormula;
                const triple = std.mem.cutSuffix(u8, tail, ".tar.gz\"") orelse return error.BadFormula;
                var buf: [192]u8 = undefined;
                pending = try checksum(sums, try std.fmt.bufPrint(&buf, "blaze-v{s}-{s}.tar.gz", .{ version, triple }));
            }
            try out.appendSlice(a, line);
        }
        if (lines.index != null) try out.append(a, '\n');
    }
    if (!seen_version or pending != null or count != 3) return error.BadFormula;
    return out.toOwnedSlice(a);
}

test "Homebrew pins cannot come from another release or an ambiguous manifest" {
    const t = std.testing;
    const digest = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    const line = digest ++ "  blaze-v0.20261222.2-test.tar.gz\n";
    const name = "blaze-v0.20261222.2-test.tar.gz";
    try t.expectEqualStrings(digest, try checksum(line, name));
    try t.expectError(error.DuplicateArchive, checksum(line ++ line, name));
    try t.expectError(error.InvalidChecksum, checksum(line[1..], name));
    try t.expectError(error.MissingArchive, checksum(line, "blaze-v0.20261222.1-test.tar.gz"));
    try t.expectError(error.BadFormula, stamp(t.allocator, "", "0.20261222.2", line));
}

test "Homebrew stamping follows filenames even when the checksum order changes" {
    const t = std.testing;
    const old =
        \\  version "0.20261101.0"
        \\  url "https://blaze-releases.ix.dev/v#{version}/blaze-v#{version}-one.tar.gz"
        \\  sha256 "old"
        \\  url "https://blaze-releases.ix.dev/v#{version}/blaze-v#{version}-two.tar.gz"
        \\  sha256 "old"
        \\  url "https://blaze-releases.ix.dev/v#{version}/blaze-v#{version}-three.tar.gz"
        \\  sha256 "old"
        \\
    ;
    const sums =
        \\cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc  blaze-v0.20261222.2-three.tar.gz
        \\aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa  blaze-v0.20261222.2-one.tar.gz
        \\bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb  blaze-v0.20261222.2-two.tar.gz
    ;
    const result = try stamp(t.allocator, old, "0.20261222.2", sums);
    defer t.allocator.free(result);
    try t.expect(std.mem.startsWith(u8, result, "  version \"0.20261222.2\"\n"));
    try t.expect(std.mem.find(u8, result, "-one.tar.gz\"\n  sha256 \"aaaa") != null);
    try t.expect(std.mem.find(u8, result, "-two.tar.gz\"\n  sha256 \"bbbb") != null);
    try t.expect(std.mem.endsWith(u8, result, "cccc\"\n"));
}
