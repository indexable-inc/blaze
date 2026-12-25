//! One name per item, the same in every run and whatever else stands around it: `crate::a::f`, `crate::a::<impl T for
//! S>`. Items of one parent that would have the same name are numbered from the second on, `f#2`, by their place among
//! equals.
const std = @import("std");
const ids = @import("../ids.zig");
const tt = @import("../names/tt.zig");
const extent = @import("../names/extent.zig");
const Crate = @import("../names/crate.zig").Crate;
const Map = @import("../map.zig").Map;
const Def = ids.Def;
const A = std.mem.Allocator;
const S = []const u8;
const Tag = @import("../syntax/tokens.zig").Tag;
const keyword = @import("../syntax/lex_scan.zig").keyword;
const fmt = std.fmt;
const mem = std.mem;

pub const Kind = enum {
    mod,
    @"fn",
    @"struct",
    @"enum",
    @"union",
    trait,
    impl,
    @"const",
    static,
    type,
    use,
    macro,
    @"extern",
    call,
};

/// Null for what is a part of an item, and for a block with items, which has no name.
pub fn kindOf(c: *const Crate, d: Def) ?Kind {
    return switch (c.column(d, .kind)) {
        .module => if (c.column(d, .name) == .empty and c.column(d, .parent) != Def.none) null else .mod,
        .struct_ => .@"struct",
        .union_ => .@"union",
        .enum_ => .@"enum",
        .trait, .trait_alias => .trait,
        .type_alias, .foreign_type, .assoc_type => .type,
        .impl => .impl,
        .fn_, .assoc_fn => .@"fn",
        .const_, .assoc_const => .@"const",
        .static => .static,
        .use, .extern_crate => .use,
        .foreign_mod => .@"extern",
        .macro => .macro,
        // Assembly has the place of its parsed text. The call that gives it is what the source has.
        .global_asm,
        .variant,
        .constructor,
        .param_type,
        .param_const,
        .param_lifetime,
        .closure,
        .anon_const,
        .opaque_type,
        .param_impl,
        .field,
        => null,
    };
}

/// The item that `d` is, or is a part of.
pub fn itemOf(c: *const Crate, d: Def) Def {
    var at = d;
    while (kindOf(c, at) == null) at = c.column(at, .parent);
    return at;
}

/// Of all crates of a session, made when asked for.
pub const Ids = struct {
    a: A,
    /// Has all crates that are asked about.
    of: *const Crate,
    known: Map(Def, S) = .empty,

    pub fn get(s: *Ids, d: Def) (extent.Error || std.Io.Writer.Error)!S {
        if (s.known.get(d)) |x| return x;
        const c = s.of.home(d);
        const parent = c.column(d, .parent);
        if (parent == Def.none) {
            const name = if (d.owner() == s.of.options.id) "crate" else try s.external(c, d);
            try s.known.put(s.a, d, name);
            return name;
        }
        const home = holder(c, parent);
        const above = try s.get(home);
        // Fields are parts of an item. Keep their refs distinct from associated items.
        if (c.column(d, .kind) == .field) {
            const sym = c.column(d, .name);
            const label = if (sym != .empty) c.text(sym) else blk: {
                var index: usize = 0;
                for (c.children(parent)) |child| {
                    if (child == d) break :blk try fmt.allocPrint(s.a, "{d}", .{index});
                    if (c.column(child, .kind) == .field) index += 1;
                }
                return error.NotAnItem;
            };
            const owner = if (c.column(parent, .kind) == .variant)
                try fmt.allocPrint(s.a, "{s}::{s}", .{ above, c.text(c.column(parent, .name)) })
            else
                above;
            const name = try fmt.allocPrint(s.a, "{s}::<field {s}>", .{ owner, label });
            try s.known.put(s.a, d, name);
            return name;
        }
        // Asked once per parent, so all of them cost one pass.
        var list: std.ArrayList(Named) = .empty;
        defer list.deinit(s.a);
        try s.members(c, home, &list);
        mem.sort(Named, list.items, {}, Named.before);
        for (list.items, 0..) |x, i| {
            var n: usize = 1;
            while (n <= i and mem.eql(u8, list.items[i - n].name, x.name)) n += 1;
            try s.known.put(
                s.a,
                x.def,
                if (n == 1)
                    try fmt.allocPrint(s.a, "{s}::{s}", .{ above, x.name })
                else
                    try fmt.allocPrint(s.a, "{s}::{s}#{d}", .{ above, x.name, n }),
            );
        }
        return s.known.get(d).?;
    }

    // Two versions of a dependency can have the same crate name. Count in
    // session order, independent of which body names either version first.
    fn external(s: *Ids, c: *const Crate, d: Def) A.Error!S {
        const name = c.text(c.column(d, .name));
        var n: usize = if (mem.eql(u8, name, "crate")) 2 else 1;
        for (s.of.foreign.items[0..d.crate]) |slot| {
            const other = slot orelse continue;
            const root = other.rootModule() orelse continue;
            if (mem.eql(u8, name, other.text(other.column(root, .name)))) n += 1;
        }
        return if (n == 1) name else fmt.allocPrint(s.a, "{s}#{d}", .{ name, n });
    }

    const Named = struct {
        name: S,
        space: u2,
        def: Def,

        fn before(_: void, x: Named, y: Named) bool {
            return switch (mem.order(u8, x.name, y.name)) {
                .lt => true,
                .gt => false,
                .eq => if (x.space != y.space) x.space < y.space else x.def.index < y.def.index,
            };
        }
    };

    fn members(s: *Ids, c: *const Crate, home: Def, out: *std.ArrayList(Named)) !void {
        for (c.children(home)) |d| {
            if (kindOf(c, d)) |kind| {
                const space: u2 = switch (kind) {
                    .mod, .@"struct", .@"enum", .@"union", .trait, .type => 0,
                    .@"fn", .@"const", .static => 1,
                    .macro => 2,
                    .impl, .use, .@"extern", .call => 3,
                };
                try out.append(s.a, .{ .name = try spelled(s.a, c, d, kind), .space = space, .def = d });
                if (kind != .@"extern") continue;
            }
            try s.members(c, d, out);
        }
    }
};

/// The item whose name the names of the items in `d` begin with. An `extern` block gives them to the module around it.
fn holder(c: *const Crate, d: Def) Def {
    var at = itemOf(c, d);
    while (c.column(at, .kind) == .foreign_mod) at = itemOf(c, c.column(at, .parent));
    return at;
}

fn spelled(a: A, c: *const Crate, d: Def, kind: Kind) extent.Error!S {
    const p = c.column(d, .place);
    const t = c.ast(p.buffer);
    const v = c.view(p.buffer);
    const at = @backingInt(t.token(p.node));
    return switch (kind) {
        .mod, .@"fn", .@"struct", .@"enum", .@"union", .trait, .@"const", .static, .type, .macro => c.text(c.column(
            d,
            .name,
        )),
        .impl => blk: {
            const x = t.as(.item_impl, p.node);
            var from = @backingInt(t.token(if (x.trait == .none) x.self else x.trait));
            if (x.flags.is_negative) from -= 1;
            var end = @backingInt(t.token(x.self));
            // The type ends before its members or `where`, but both can stand in its own arguments.
            var depth: u32 = 0;
            while (true) : (end = extent.after(v, end)) switch (v.tokens.tags[end]) {
                .lt => depth += 1,
                .shl => depth += 2,
                .gt => depth -|= 1,
                .shr => depth -|= 2,
                .l_brace, .kw_where, .eof => if (depth == 0 or v.tokens.tags[end] == .eof) break,
                else => {},
            };
            // What a derive writes names its trait by a word of its own, so the trait itself says its name.
            const words = if (x.trait != .none and t.tag(x.trait) == .path)
                t.list(t.as(.path, x.trait).segments)
            else
                &.{};
            if (words.len == 1) {
                if (c.path(.{ .buffer = p.buffer, .node = x.trait })) |r| {
                    if (r.unresolved == 0 and r.res == .def) {
                        const word = @backingInt(t.token(words[0]));
                        const name = c.home(r.res.def).text(c.home(r.res.def).column(r.res.def, .name));
                        if (name.len != 0 and !mem.eql(u8, name, v.word(word)))
                            break :blk fmt.allocPrint(a, "<impl {s}{s}{s}{s}>", .{
                                if (x.flags.is_negative) "!" else "",
                                name,
                                if (v.tokens.tags[word + 1] == .lt) "" else " ",
                                try text(a, v, word + 1, end),
                            });
                    }
                }
            }
            break :blk fmt.allocPrint(a, "<impl {s}>", .{try text(a, v, from, end)});
        },
        .use => blk: {
            const from = first(v, at);
            var end = from;
            while (v.tokens.tags[end] != .semi and v.tokens.tags[end] != .eof) end = extent.after(v, end);
            break :blk text(a, v, from, end);
        },
        .@"extern" => blk: {
            const abi = t.as(.item_foreign_mod, p.node).abi.unwrap();
            break :blk if (abi) |token| fmt.allocPrint(a, "extern {s}", .{v.word(@backingInt(token))}) else "extern";
        },
        .call => unreachable, // `kindOf` gives none
    };
}

/// Past a visibility.
fn first(v: tt.View, at: u32) u32 {
    if (v.tokens.tags[at] != .kw_pub) return at;
    return if (v.tokens.tags[at + 1] == .l_paren) v.mate(at + 1) + 1 else at + 1;
}

/// Tokens in one line, spaced the same however they were written.
pub fn text(a: A, v: tt.View, from: u32, end: u32) A.Error!S {
    var out: std.ArrayList(u8) = .empty;
    var before: Tag = .eof;
    for (from..end) |i| {
        const tag = v.tokens.tags[i];
        const word = v.word(@intCast(i));
        if (word.len == 0) continue;
        const spaced = switch (before) {
            .eof => false,
            .comma, .semi, .plus, .eq, .arrow, .colon, .kw_as, .kw_dyn, .kw_for, .kw_mut, .kw_const => true,
            else => switch (tag) {
                .plus, .eq, .arrow => true,
                .kw_for, .kw_as => before != .lt and before != .l_paren,
                else => wordy(out.items[out.items.len - 1]) and (wordy(word[0]) or word[0] == '\'' or word[0] == '"'),
            },
        };
        if (spaced) try out.append(a, ' ');
        // Only a word that means something else without it needs it.
        if (tag == .raw_ident and keyword(word) != .ident) try out.appendSlice(a, "r#");
        try out.appendSlice(a, word);
        before = tag;
    }
    return out.items;
}

fn wordy(ch: u8) bool {
    return ch == '_' or ch >= 0x80 or std.ascii.isAlphanumeric(ch);
}
