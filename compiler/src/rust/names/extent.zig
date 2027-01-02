//! Which tokens an item takes in its buffer. A tree node knows only its first one.
const std = @import("std");
const tree = @import("../syntax/tree.zig");
const tt = @import("tt.zig");
const parse = @import("../syntax/parse.zig");
const A = std.mem.Allocator;

pub const Extent = struct {
    /// With its attributes and doc comments.
    first: u32,
    /// The token after it.
    end: u32,
    /// Where the part begins that only the item itself sees: the body of a function, the value of a static.
    body: u32,
    /// `none` for an item without one.
    name: tree.OptToken = .none,

    pub fn holds(x: Extent, token: u32) bool {
        return x.first <= token and token < x.end;
    }
};

pub const Error = A.Error || error{ NotAnItem, ItemDoesNotParse };

/// `n` is an item, or a macro call anywhere. `scratch` gets nothing that lasts.
pub fn of(scratch: A, t: *const tree.Tree, v: tt.View, n: tree.Index) Error!Extent {
    const at = @backingInt(t.token(n));
    var first = at;
    switch (t.get(n)) {
        inline else => |x| if (@hasField(@TypeOf(x), "attrs")) for (t.list(x.attrs)) |attr| {
            first = @min(first, @backingInt(t.token(attr)));
        },
    }
    var out: Extent = .{ .first = first, .end = undefined, .body = undefined };
    var body: ?u32 = null;
    out.end = switch (t.get(n)) {
        .root => std.math.cast(u32, v.tokens.tags.len - 1) orelse return error.ItemDoesNotParse,
        .item_use, .item_extern_crate, .item_type, .item_const, .item_trait_alias => semi(v, at),
        .item_static => |x| blk: {
            if (x.value != .none) body = @backingInt(t.token(x.value));
            break :blk semi(v, at);
        },
        .item_fn => |x| if (x.body == .none) semi(v, at) else blk: {
            body = @backingInt(t.token(x.body));
            break :blk v.mate(body.?) + 1;
        },
        .item_reuse => |x| if (x.body == .none) semi(v, at) else blk: {
            body = @backingInt(t.token(x.body));
            break :blk v.mate(body.?) + 1;
        },
        inline .item_struct, .item_union => |x| blk: {
            const open = @backingInt(t.token(x.data));
            if (v.tokens.tags[@backingInt(x.name) - 1] == .kw_type) {
                const end = v.mate(open) + 1;
                // A trailing where clause has no terminator in Blaze.
                if (v.tokens.tags[end] == .kw_where) break :blk try parsedEnd(scratch, v, first);
                break :blk end;
            }
            break :blk if (t.tag(x.data) == .data_record) v.mate(open) + 1 else semi(v, at);
        },
        .item_enum => |x| try braces(scratch, t, v, at, first, x.variants),
        inline .item_trait, .item_impl, .item_foreign_mod => |x| try braces(scratch, t, v, at, first, x.items),
        .item_mod => |x| if (x.inline_ == .file) semi(v, at) else try braces(scratch, t, v, at, first, x.items),
        .item_macro_rules => |x| closed(v, v.mate(@backingInt(x.body.start) - 1)),
        .item_macro => |x| @backingInt(x.body.end),
        .item_global_asm => |x| closed(v, v.mate(@backingInt(x.args.start) - 1)),
        inline .item_macro_call, .stmt_macro => |x| closed(v, v.mate(@backingInt(x.open))),
        inline .expr_macro, .ty_macro, .pat_macro => |x| v.mate(@backingInt(x.open)) + 1,
        else => return error.NotAnItem,
    };
    out.body = body orelse out.end;
    if (out.first >= out.end) return error.ItemDoesNotParse;
    switch (t.get(n)) {
        inline else => |x| if (@hasField(@TypeOf(x), "name")) {
            out.name = if (@TypeOf(x.name) == tree.Token) @fromBackingInt(@backingInt(x.name)) else x.name;
        },
    }
    return out;
}

/// `of` or `part`.
pub fn any(scratch: A, t: *const tree.Tree, v: tt.View, n: tree.Index) Error!Extent {
    return of(scratch, t, v, n) catch |err| if (err == error.NotAnItem) try part(scratch, t, v, n) else err;
}

/// `n` is a statement, an expression, an arm, a field or a parameter: with its attributes and the `;` or `,` behind it.
pub fn part(scratch: A, t: *const tree.Tree, v: tt.View, n: tree.Index) A.Error!Extent {
    const tags = v.tokens.tags;
    var out: Extent = .{ .first = @backingInt(t.token(n)), .end = 0, .body = 0 };
    var stack: std.ArrayList(tree.Index) = .empty;
    defer stack.deinit(scratch);
    try stack.append(scratch, n);
    while (stack.pop()) |x| {
        if (x == .none) continue;
        const at = @backingInt(t.token(x));
        out.first = @min(out.first, at);
        out.end = @max(out.end, after(v, at));
        switch (t.get(x)) {
            inline else => |y| inline for (comptime std.meta.fieldNames(@TypeOf(y))) |name| {
                const field = @field(y, name);
                if (@TypeOf(field) == tree.Index) try stack.append(scratch, field);
                if (@TypeOf(field) == tree.List) try stack.appendSlice(scratch, t.list(field));
                if (@TypeOf(field) == tree.Token) out.end = @max(out.end, after(v, @backingInt(field)));
            },
        }
    }
    // A node knows the token that it begins with, not the brackets and signs that close it.
    while (true) switch (tags[out.end]) {
        .l_paren, .l_bracket => if (tags[out.end - 1] == .r_brace) break else {
            out.end = after(v, out.end);
        },
        .r_paren, .r_bracket, .r_brace => if (v.mate(out.end) < out.first or v.mate(out.end) == out.end) break else {
            out.end += 1;
        },
        .question => out.end += 1,
        .semi, .comma => {
            out.end += 1;
            break;
        },
        else => break,
    };
    out.body = out.end;
    return out;
}

/// A code argument excludes the separator that belongs to the enclosing call.
pub fn expressionText(a: A, t: *const tree.Tree, view: tt.View, body: tree.Index) ![]const u8 {
    const extent = try part(a, t, view, body);
    const last = view.tokens.tags[extent.end - 1];
    const end = if (last == .comma or last == .semi) extent.end - 1 else extent.end;
    return @import("builtin.zig").stringify(a, view, extent.first, end);
}

/// The comparison or the `&&` in the argument of a `code` parameter, without the parentheses around it. The message of
/// an `assert` quotes each comparison that is reached through these, with its parentheses, and nothing else.
pub fn comparisonOrAnd(t: *const tree.Tree, arg: tree.Index) ?tree.Index {
    var node = arg;
    while (t.tag(node) == .expr_paren) node = t.as(.expr_paren, node).value;
    if (t.tag(node) != .expr_binary) return null;
    return switch (t.as(.expr_binary, node).op) {
        .and_, .eq, .ne, .lt, .le, .gt, .ge => node,
        .add, .sub, .mul, .div, .rem, .bit_and, .bit_or, .bit_xor, .shl, .shr, .or_ => null,
    };
}

/// The words of a `requires`, an `ensures` or the range of a parameter, for messages. `node` is the condition or the
/// attribute.
pub fn conditionWords(a: A, t: *const tree.Tree, view: tt.View, node: tree.Index) ![]const u8 {
    const start, const end = switch (t.get(node)) {
        .condition => |x| .{ @backingInt(t.token(node)), @backingInt(x.end) },
        .attr => |x| .{ @backingInt(x.args.start) + 1, @backingInt(x.args.end) - 1 },
        else => unreachable,
    };
    // An attribute without a condition was refused.
    std.debug.assert(start < end);
    return @import("builtin.zig").stringify(a, view, start, end);
}

/// Past a token, or past all that its bracket opens. A closing one is left: what a macro gave can begin inside a group.
pub fn after(v: tt.View, i: u32) u32 {
    return @max(v.mate(i), i) + 1;
}

/// After the first `;` outside of all brackets.
fn semi(v: tt.View, from: u32) u32 {
    var i = from;
    while (v.tokens.tags[i] != .semi and v.tokens.tags[i] != .eof) i = after(v, i);
    return i + 1;
}

/// A call in brackets that are not braces takes the `;` behind it.
fn closed(v: tt.View, close: u32) u32 {
    const more = v.tokens.tags[close] != .r_brace and v.tokens.tags[close + 1] == .semi;
    return close + 1 + @intFromBool(more);
}

/// The end of an item whose members are in braces. A constant argument in front of them can have braces too, so they
/// are the ones around the first member; without a member the parser says where the item ends.
fn braces(scratch: A, t: *const tree.Tree, v: tt.View, at: u32, first: u32, members: tree.List) Error!u32 {
    if (members.len != 0) {
        const inside = @backingInt(t.token(t.list(members)[0]));
        var i = at;
        while (i < inside) : (i = after(v, i)) {
            if (v.tokens.tags[i] == .l_brace and v.mate(i) > inside) return v.mate(i) + 1;
        }
        return error.ItemDoesNotParse;
    }
    return parsedEnd(scratch, v, first);
}

fn parsedEnd(scratch: A, v: tt.View, first: u32) Error!u32 {
    const parsed = try parse.parse(scratch, &v.tokens, .item, first);
    if (parsed.node == .none) return error.ItemDoesNotParse;
    return parsed.end;
}
