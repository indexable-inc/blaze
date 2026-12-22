//! Lexer keywords occupy one contiguous range in tag order.
const std = @import("std");
const Symbol = @import("ids.zig").Symbol;
const Tag = @import("syntax/lexer.zig").TokenTag;
const A = std.mem.Allocator;

const first = @backingInt(Tag.kw_as);
const last = @backingInt(Tag.kw_gen);
const words = blk: {
    @setEvalBranchQuota(10000);
    var keywords: [last - first + 1][]const u8 = undefined;
    for (first..last + 1) |i| {
        const name = @tagName(@as(Tag, @fromBackingInt(@as(u8, i))));
        if (!std.mem.startsWith(u8, name, "kw_")) @compileError("keyword tag range changed");
        keywords[i - first] = name[3..];
    }
    break :blk [_][]const u8{""} ++ keywords ++ [_][]const u8{
        "_",       "'_",        "'static", "abstract",    "become",            "box",              "builtin",  "catch",  "deref",
        "do",      "final",     "is",      "macro",       "override",          "priv",             "reuse",    "safe",   "typeof",
        "unsized", "virtual",   "yield",   "yeet",        "contract_requires", "contract_ensures", "null",     "bounds", "ptr",
        "ffi",     "transmute", "uninit",  "union_field", "inline_asm",        "sync",             "contract", "via",    "with",
        "using",   "inline",
    };
};

pub fn known(comptime spelling: []const u8) Symbol {
    return comptime blk: {
        @setEvalBranchQuota(10000);
        for (words, 0..) |word, i| {
            if (std.mem.eql(u8, spelling, word)) break :blk @fromBackingInt(@as(u32, i));
        }
        @compileError("unknown syntax word " ++ spelling);
    };
}

pub fn keyword(tag: Tag) Symbol {
    std.debug.assert(@backingInt(tag) >= first and @backingInt(tag) <= last);
    return @fromBackingInt(@as(u32, @backingInt(tag) - first + 1));
}

pub const Symbols = struct {
    table: @import("intern.zig").Interner(u8, &words, .shared),

    pub fn init(self: *Symbols, a: A) A.Error!void {
        try self.table.init(a);
    }

    pub fn deinit(self: *Symbols) void {
        self.table.deinit();
    }

    pub fn intern(self: *Symbols, spelling: []const u8) A.Error!Symbol {
        return @fromBackingInt(try self.table.intern(spelling));
    }

    pub fn get(self: *const Symbols, symbol: Symbol) []const u8 {
        return self.table.get(@backingInt(symbol));
    }
};

test "rust.syntax keyword ids match interned spellings" {
    const t = std.testing;
    const s = try t.allocator.create(Symbols);
    defer t.allocator.destroy(s);
    try s.init(t.allocator);
    defer s.deinit();
    try t.expectEqual(Symbol.empty, try s.intern(""));
    try t.expectEqual(known("_"), try s.intern("_"));
    for (first..last + 1) |i| {
        const tag: Tag = @fromBackingInt(@as(u8, @intCast(i)));
        try t.expectEqualStrings(@tagName(tag)[3..], s.get(keyword(tag)));
    }
}
