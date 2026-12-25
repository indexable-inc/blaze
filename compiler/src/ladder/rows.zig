//! The rows of a ledger that have a text in them, in the reason, the item, the file or the source line.
const std = @import("std");
const ledger = @import("ledger.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;

pub fn run(a: A, io: Io, path: S, text: S, w: *Io.Writer) !u8 {
    const table = try ledger.load(a, io, path);
    var found: usize = 0;
    var crates: usize = 0;
    for (&table.values) |*roots| {
        for (roots.keys(), roots.values()) |name, *root| {
            const before = found;
            for (root.rows.bad.items) |row| {
                if (!matches(row, text)) continue;
                found += 1;
                try w.print("{s}  ", .{name});
                try row.print(w);
            }
            for (std.enums.values(@import("mod.zig").Rung)) |rung| {
                // On the rungs after it the same crate stands for nothing new.
                const on = root.waits.get(rung);
                if (on.len == 0) continue;
                const row: ledger.Row = .{
                    .key = 0,
                    .rung = rung,
                    .mark = .blocked,
                    .reason = try std.fmt.allocPrint(a, "blocked by {s}", .{on}),
                };
                if (matches(row, text)) {
                    found += 1;
                    try w.print("{s}  ", .{name});
                    try row.print(w);
                }
                break;
            }
            crates += @intFromBool(found != before);
        }
    }
    try w.print("{d} rows in {d} crates\n", .{ found, crates });
    return 0;
}

fn matches(row: ledger.Row, text: S) bool {
    for ([_]S{ row.reason, row.path, row.file, row.detail }) |s| if (std.mem.indexOf(u8, s, text) != null) return true;
    return false;
}

test "rust.session rows finds a text wherever a row has it" {
    const row: ledger.Row = .{
        .key = 1,
        .rung = .items,
        .mark = .wrong,
        .reason = "E0573",
        .path = "a::b",
        .file = "src/x.rs",
        .detail = "impl C {",
    };
    for ([_]S{ "E0573", "a::", "x.rs", "impl C" }) |s| try std.testing.expect(matches(row, s));
    try std.testing.expect(!matches(row, "E0574"));
}
