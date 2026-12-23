//! Project the generated index without keeping another set of paths or descriptions.
const std = @import("std");
const r = @import("run.zig");
const S = []const u8;

pub const usage =
    \\dev docs [WORD ...]           status and path from docs/README.md; all words must match
    \\  Searches paths and summaries, ignoring ASCII case. Add --summary to see descriptions.
    \\dev docs check                validate front matter, plan paths, switches and index
    \\dev docs write                rebuild docs/README.md and drop resolved plan exceptions
    \\
;

const Index = struct {
    status: S = "",

    fn match(index: *Index, line: S, words: []const S) !?struct { path: S, detail: S } {
        if (std.mem.cutPrefix(u8, line, "## ")) |heading| {
            index.status = std.mem.trimEnd(u8, heading, "\r");
            return null;
        }
        if (!r.starts(line, "- [")) return null;
        const path = r.between(line, "](", ")") orelse return error.InvalidDocIndex;
        if (index.status.len == 0 or path.len == 0) return error.InvalidDocIndex;
        for (words) |word| if (std.ascii.findIgnoreCase(line, word) == null) return null;
        return .{ .path = path, .detail = std.mem.trimEnd(u8, line[(std.mem.findScalar(u8, line, ')') orelse return error.InvalidDocIndex) + 1 ..], "\r") };
    }
};

pub fn run(d: *r.Dev, args: []const S) !r.Exit {
    if (args.len == 1 and (r.eql(args[0], "check") or r.eql(args[0], "write"))) return @import("doc_index.zig").run(d, r.eql(args[0], "write"));
    const summary = args.len != 0 and r.eql(args[0], "--summary");
    const words = args[@intFromBool(summary)..];
    const data = try d.read(try d.path(&.{ d.root, "docs", "README.md" }));
    var rows = r.lines(data);
    var index: Index = .{};
    var section: S = "";
    while (rows.next()) |line| {
        const row = try index.match(line, words) orelse continue;
        if (!r.eql(section, index.status)) {
            section = index.status;
            try d.say("{s}\n", .{section});
        }
        try d.say("docs/{s}{s}\n", .{ row.path, if (summary) row.detail else "" });
    }
    if (section.len != 0) return .ok;
    try d.note("No matching docs. Try fewer words or blaze know.\n", .{});
    return .fail;
}

test "docs searches summaries, emits a path once and keeps plan status" {
    const t = std.testing;
    var i: Index = .{};
    try t.expect(try i.match("## Plans\r", &.{}) == null);
    const line = "- [design.md](design.md) [partial]: Local workspace selection.\r";
    const row = (try i.match(line, &.{ "DESIGN", "workspace" })).?;
    try t.expectEqualStrings("Plans", i.status);
    try t.expectEqualStrings("design.md", row.path);
    try t.expectEqualStrings(" [partial]: Local workspace selection.", row.detail);
    try t.expect(try i.match(line, &.{ "workspace", "network" }) == null);
    try t.expectError(error.InvalidDocIndex, i.match("- [broken]", &.{}));
}
