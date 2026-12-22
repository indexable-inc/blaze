//! Source language at a token. Expansion only stores changes from the file's edition.
const std = @import("std");
const Allocator = std.mem.Allocator;

pub const Edition = enum(u8) {
    rust2015,
    rust2018,
    rust2021,
    rust2024,
    blaze,

    pub fn fromString(s: []const u8) Edition {
        if (std.mem.eql(u8, s, "2015")) return .rust2015;
        if (std.mem.eql(u8, s, "2018")) return .rust2018;
        if (std.mem.eql(u8, s, "2021")) return .rust2021;
        if (std.mem.eql(u8, s, "blaze") or std.mem.startsWith(u8, s, "blaze-")) return .blaze;
        return .rust2024;
    }

    pub fn name(self: Edition) []const u8 {
        return switch (self) {
            .rust2015 => "2015",
            .rust2018 => "2018",
            .rust2021 => "2021",
            .rust2024 => "2024",
            .blaze => "blaze",
        };
    }
};

pub const Origins = struct {
    const Run = struct { start: usize, edition: Edition };
    runs: std.ArrayList(Run) = .empty,

    pub fn deinit(self: *Origins, a: Allocator) void {
        self.runs.deinit(a);
    }

    pub fn record(self: *Origins, a: Allocator, offset: usize, edition: Edition) !void {
        if (self.runs.getLastOrNull()) |last| {
            std.debug.assert(last.start <= offset);
            if (last.edition == edition) return;
            if (last.start == offset) _ = self.runs.pop();
        }
        try self.runs.append(a, .{ .start = offset, .edition = edition });
    }

    pub fn at(self: Origins, offset: usize, default: Edition) Edition {
        var lo: usize = 0;
        var hi = self.runs.items.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (self.runs.items[mid].start <= offset) lo = mid + 1 else hi = mid;
        }
        return if (lo == 0) default else self.runs.items[lo - 1].edition;
    }
};
