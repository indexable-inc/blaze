//! Dense ids shared by every stage. Zero is a real id unless the type has `none`.
const std = @import("std");
const math = std.math;

/// Interned text. The interner is append-only and shared by the session.
pub const Symbol = enum(u32) {
    empty = 0,
    _,
    /// For `squeeze`: the numbers are large.
    pub const scattered = {};
};

pub const Crate = enum(u32) {
    /// Owns the functions that the compiler makes itself. No crate gets this number, however many there are.
    made = (1 << 11) - 1,
    _,
};

/// A definition anywhere in the session. The crate part gives each crate its
/// own dense range, so crates number their definitions independently.
pub const Def = packed struct(u32) {
    index: u21,
    crate: u11,

    pub const none: Def = @bitCast(@as(u32, math.maxInt(u32)));

    pub fn init(crate: Crate, index: u32) error{TooManyDefinitions}!Def {
        // The last value is `none`.
        const c = math.cast(u11, @backingInt(crate)) orelse return error.TooManyDefinitions;
        const i = math.cast(u21, index) orelse return error.TooManyDefinitions;
        const def: Def = .{ .index = i, .crate = c };
        return if (def == none) error.TooManyDefinitions else def;
    }

    pub fn isMade(self: Def) bool {
        return self.owner() == .made;
    }

    pub fn owner(self: Def) Crate {
        return @fromBackingInt(@as(u32, self.crate));
    }

    pub fn raw(self: Def) u32 {
        return @bitCast(self);
    }

    pub fn fromRaw(word: u32) Def {
        return @bitCast(word);
    }
};

/// A token buffer in one crate: a source file or one macro expansion.
pub const Buffer = enum(u32) { _ };

/// Hygiene context of a token. Root tokens carry `root`; another value is one
/// more than the index of its `Mark` in the crate.
pub const Context = enum(u32) { root = 0, _ };

/// What one expansion of `macro` did to the tokens of its template that had the context
/// `written`. A name keeps it, because another macro may have put the name into the template.
/// `root` when the template is of another crate, whose contexts mean nothing here.
pub const Mark = struct { macro: Def, written: Context = .root };

/// Where a token came from. Expanded tokens keep the span they had in the
/// macro definition or the call.
pub const Span = struct {
    buffer: Buffer,
    token: u32,
    part: Part = .{},

    /// Bytes within split punctuation. A zero length denotes the entire token.
    pub const Part = packed struct(u16) {
        offset: u8 = 0,
        len: u8 = 0,

        pub fn fits(p: Part, size: usize) bool {
            return @as(usize, p.offset) + p.len <= size;
        }
    };

    pub fn within(s: Span, part: Part) Span {
        if (part.len == 0) return s;
        if (s.part.len != 0 and !part.fits(s.part.len)) return s;
        return .{
            .buffer = s.buffer,
            .token = s.token,
            .part = .{ .offset = s.part.offset + part.offset, .len = part.len },
        };
    }
};

pub const Edition = @import("edition.zig").Edition;

/// An expression and a pattern of one body.
pub const Expr = enum(u32) { _ };
pub const Pat = enum(u32) { _ };

test "rust.ids definitions keep their crate and refuse overflow" {
    _ = @import("edition.zig");
    const t = std.testing;
    const def = try Def.init(@fromBackingInt(3), 77);
    try t.expectEqual(3, @backingInt(def.owner()));
    try t.expectEqual(def, Def.fromRaw(def.raw()));
    try t.expectError(error.TooManyDefinitions, Def.init(@fromBackingInt(1 << 11), 0));
    try t.expectError(error.TooManyDefinitions, Def.init(@fromBackingInt(0), 1 << 21));
    try t.expectError(error.TooManyDefinitions, Def.init(@fromBackingInt((1 << 11) - 1), (1 << 21) - 1));
}

pub fn Opt(comptime T: type) type {
    return enum(u32) {
        none = math.maxInt(u32),
        _,

        pub fn of(v: T) @This() {
            return @fromBackingInt(@backingInt(v));
        }

        pub fn unwrap(self: @This()) ?T {
            return if (self == .none) null else @fromBackingInt(@backingInt(self));
        }
    };
}
