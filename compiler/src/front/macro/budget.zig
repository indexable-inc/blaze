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
        return .{ .text = a, .output = a, .tokens = opts.max_tokens, .calls = opts.max_calls, .max_depth = opts.max_depth orelse default_depth, .diagnostic = opts.limit };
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

const lexer = @import("../lexer.zig");

/// Read only leading inner attributes. A module, string, comment, or macro
/// template mentioning the attribute cannot change the caller's budget.
pub fn recursionLimit(a: Allocator, src: []const u8, tokens: *const lexer.TokenList) error{ OutOfMemory, InvalidLiteral }!u32 {
    const tags = tokens.items(.tag);
    var i: usize = 0;
    while (i + 3 < tags.len and tags[i] == .pound and tags[i + 1] == .bang and tags[i + 2] == .l_bracket) {
        i += 3;
        const start = tokens.items(.start)[i];
        if (std.mem.eql(u8, src[start..][0..tokens.items(.len)[i]], "recursion_limit")) {
            if (i + 3 >= tags.len or tags[i + 1] != .eq or (tags[i + 2] != .str_lit and tags[i + 2] != .raw_str_lit) or tags[i + 3] != .r_bracket) return error.InvalidLiteral;
            const lit = i + 2;
            const text = src[tokens.items(.start)[lit]..][0..tokens.items(.len)[lit]];
            const value = try lexer.unescapeStringLit(a, text, tags[lit]);
            defer a.free(value);
            for (value) |ch| if (!std.ascii.isDigit(ch)) return error.InvalidLiteral;
            return std.fmt.parseInt(u32, value, 10) catch return error.InvalidLiteral;
        }
        var brackets: usize = 1;
        while (i < tags.len and brackets != 0) : (i += 1) {
            if (tags[i] == .l_bracket) brackets += 1;
            if (tags[i] == .r_bracket) brackets -= 1;
        }
    }
    return default_depth;
}

pub const default_depth = 128;

test "item expansion counts tail calls at the exact crate limit" {
    const expander = @import("mod.zig").MacroEngine;
    const t = std.testing;
    const src =
        \\macro_rules! outer { () => { inner!() } }
        \\macro_rules! inner { () => { fn emitted() {} } }
        \\outer!();
    ;
    const result = try expander.expandSource(t.allocator, "#![recursion_limit = r\"2\"]\n" ++ src, &.{}, .{}) orelse return error.ExpectedExpansion;
    defer t.allocator.free(result);
    var limit: Limit = undefined;
    try t.expectError(error.MaxExpansionDepth, expander.expandSource(t.allocator, "#![recursion_limit = \"1\"]\n" ++ src, &.{}, .{ .limit = &limit }));
    try t.expectEqualStrings("inner", limit.macroName());
    try t.expectError(error.InvalidLiteral, expander.expandSource(t.allocator, "#![recursion_limit = \"no\"]\n" ++ src, &.{}, .{}));
}
