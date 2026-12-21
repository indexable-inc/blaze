//! Bind paths in outer attributes to the exports understood by the native
//! expander. Keep all derives and helpers together for item-wide validation.
const std = @import("std");
const lexer = @import("lexer.zig");
const Ast = @import("parser/mod.zig").Ast;
const registry = @import("../lang/mod.zig").registry;
const Bytes = []const u8;

fn exports(package: Bytes, qualifier: Bytes) bool {
    // Proc-macro packages also expose their derives through the facade.
    for ([_]Bytes{ "", "_derive", "-derive", "_macros", "-impl" }) |suffix| {
        if (!std.mem.endsWith(u8, package, suffix)) continue;
        const stem = package[0 .. package.len - suffix.len];
        if (stem.len != qualifier.len) continue;
        for (stem, qualifier) |x, y| {
            if (x != y and !(x == '-' and y == '_')) break;
        } else return true;
    }
    return false;
}

pub const Paths = struct {
    src: Bytes,
    lexed: *const lexer.LexResult,
    ast: *const Ast,
    config: registry.PatchConfig,

    pub fn canonical(self: Paths, a: std.mem.Allocator) !?[]u8 {
        var copy: ?[]u8 = null;
        _ = try self.walk(.{ .arena = a, .out = &copy });
        return copy;
    }

    // A remaining registered derive means the item was declined.
    pub fn remaining(self: Paths) !?u32 {
        return self.walk(null);
    }

    const Edit = struct { arena: std.mem.Allocator, out: *?[]u8 };

    fn walk(self: Paths, edit: ?Edit) !?u32 {
        const tags = self.lexed.tokens.items(.tag);
        const starts = self.lexed.tokens.items(.start);
        for (self.ast.nodes.items(.tag), 0..) |tag, node| {
            if (tag != .outer_attr) continue;
            const attr = self.ast.nodes.get(node);
            const begin: usize = attr.main_tok;
            const end: usize = attr.rhs;
            if (end < begin + 7 or !std.mem.eql(u8, self.lexed.slice(self.src, begin + 2), "derive") or
                tags[begin + 3] != .l_paren or tags[end - 2] != .r_paren) continue;
            var i = begin + 4;
            while (i < end - 2) {
                const first = i;
                if (tags[i] == .colon_colon) i += 1;
                const qualifier = i;
                while (i < end - 2 and tags[i] != .comma) i += 1;
                const last = i;
                i += 1;
                if (last <= first or !tags[last - 1].isIdentLike()) continue;
                const name = self.lexed.slice(self.src, last - 1);
                const package = registry.crateForDerive(name) orelse continue;
                if (!registry.enabledFor(self.config, package, name)) continue;
                if (edit) |e| {
                    if (last != qualifier + 3 or tags[qualifier + 1] != .colon_colon or
                        !exports(package, self.lexed.slice(self.src, qualifier))) continue;
                    if (e.out.* == null) e.out.* = try e.arena.dupe(u8, self.src);
                    @memset(e.out.*.?[starts[first]..starts[last - 1]], ' ');
                } else if (last == first + 1) return starts[first];
            }
        }
        return null;
    }
};
