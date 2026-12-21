//! The counters belong to the whole source pass. Only the current call site
//! and output allocator are restored on return.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ExpandOptions = @import("mod.zig").ExpandOptions;

pub const Limit = struct {
    kind: enum { tokens, calls, depth },
    // Caller-owned storage survives destruction of the source engine.
    file: [4096]u8 = undefined,
    name: [256]u8 = undefined,
    file_len: usize,
    name_len: usize,

    pub fn filePath(self: *const Limit) []const u8 {
        return self.file[0..self.file_len];
    }
    pub fn macroName(self: *const Limit) []const u8 {
        return self.name[0..self.name_len];
    }
};

pub const Budget = struct {
    text: Allocator,
    output: Allocator,
    tokens: usize,
    calls: usize,
    max_depth: u32,
    diagnostic: ?*Limit,
    site: struct { file: []const u8 = "", name: []const u8 = "" } = .{},

    pub fn init(a: Allocator, opts: ExpandOptions) Budget {
        return .{ .text = a, .output = a, .tokens = opts.max_tokens, .calls = opts.max_calls, .max_depth = opts.max_depth, .diagnostic = opts.limit };
    }

    pub fn enter(self: *Budget, file: []const u8, name: []const u8, depth: u32) error{ MaxExpansionDepth, ExpansionLimit }!void {
        self.site = .{ .file = file, .name = name };
        if (depth >= self.max_depth) {
            self.record(.depth);
            return error.MaxExpansionDepth;
        }
        if (self.calls == 0) return self.fail(.calls);
        self.calls -= 1;
    }

    pub fn produce(self: *Budget, n: usize) error{ExpansionLimit}!void {
        if (n > self.tokens) return self.fail(.tokens);
        self.tokens -= n;
    }

    pub fn fail(self: *Budget, kind: @FieldType(Limit, "kind")) error{ExpansionLimit} {
        self.record(kind);
        return error.ExpansionLimit;
    }

    fn record(self: *Budget, kind: @FieldType(Limit, "kind")) void {
        @branchHint(.cold);
        const file = if (self.site.file.len == 0) "<input>" else self.site.file;
        const name = self.site.name;
        const info = self.diagnostic orelse {
            std.log.warn("{s}: {s}! exceeded macro expansion limit ({s})", .{ file, name, @tagName(kind) });
            return;
        };
        info.* = .{ .kind = kind, .file_len = @min(file.len, info.file.len), .name_len = @min(name.len, info.name.len) };
        @memcpy(info.file[0..info.file_len], file[0..info.file_len]);
        @memcpy(info.name[0..info.name_len], name[0..info.name_len]);
    }
};
