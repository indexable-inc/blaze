//! What an `unsafe` scope vouches for. `unsafe(bounds | ptr) {}` allows the
//! operations of those hazards only; `unsafe(ffi) fn` tells callers which one
//! they take on. Plain `unsafe {}` allows all, plain `unsafe fn` is `contract`.
const std = @import("std");
const P = @import("parse.zig").Parser;
const E = @import("parse.zig").Error;

pub const Set = packed struct(u32) {
    bounds: bool = false,
    ptr: bool = false,
    ffi: bool = false,
    transmute: bool = false,
    uninit: bool = false,
    union_field: bool = false,
    inline_asm: bool = false,
    sync: bool = false,
    /// A callee whose declaration names no hazard, or a function pointer.
    contract: bool = false,
    _: u23 = 0,

    pub const all: Set = .{
        .bounds = true,
        .ptr = true,
        .ffi = true,
        .transmute = true,
        .uninit = true,
        .union_field = true,
        .inline_asm = true,
        .sync = true,
        .contract = true,
    };

    fn bits(s: Set) u32 {
        return @bitCast(s);
    }

    pub fn empty(s: Set) bool {
        return s.bits() == 0;
    }

    pub fn within(s: Set, outer: Set) bool {
        return s.bits() & ~outer.bits() == 0;
    }

    pub fn with(s: Set, other: Set) Set {
        return @bitCast(s.bits() | other.bits());
    }
};

const names = std.meta.fieldNames(Set)[0..9];

pub const unnamed =
    "name the hazard: unsafe(bounds | ptr | ffi | transmute | uninit | union_field | inline_asm | sync | contract)";

/// Reads `(a | b)` after `unsafe`. Null when nothing was written.
pub fn grant(p: *P) E!?Set {
    if (p.tag() != .l_paren) {
        if (p.tokens.editionAt(p.pos).isBlaze()) return p.fail(unnamed);
        return null;
    }
    _ = p.bump();
    var out: Set = .{};
    while (true) {
        inline for (names) |name| {
            if (p.word(name)) {
                if (@field(out, name)) return p.fail("hazard named twice");
                @field(out, name) = true;
                break;
            }
        } else return p.fail("unknown hazard");
        _ = p.bump();
        if (!p.eat(.pipe)) break;
    }
    _ = try p.expect(.r_paren);
    return out;
}

/// What a caller of an unsafe function takes on.
pub fn callee(q: anytype, d: @import("../ids.zig").Def) Set {
    const node = q.node(d);
    if (node != .item_fn) return .{ .contract = true };
    var out = node.item_fn.hazards;
    if (q.parent(d)) |p| {
        if (q.kind(p) == .foreign_mod) {
            out.contract = false;
            out.ffi = true;
        }
    }
    return if (out.empty()) .{ .contract = true } else out;
}
