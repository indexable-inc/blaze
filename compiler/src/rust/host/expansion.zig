//! Validate a worker frame before publishing it to names. Handles are
//! expansion-local and index only the caller-supplied origin table.
const std = @import("std");
const b = @import("bridge.zig");
const tt = @import("../names/tt.zig");
const names = @import("../names/crate.zig");
const Tokens = @import("../syntax/tokens.zig").Tokens;
const ids = @import("../ids.zig");
const A = std.mem.Allocator;
const S = []const u8;

pub fn tokens(a: A, symbols: *tt.Symbols, frame: S, spans: []const Tokens.Origin, call: Tokens.Origin) !Tokens {
    var r = b.Reader{ .rest = frame };
    const n = try r.number(u64);
    if (n > frame.len / 7 or n > 2_000_000) return error.InvalidMacroFrameSize;
    const count: usize = @intCast(n);
    const origins = try a.alloc(Tokens.Origin, count + 1);
    var source: std.ArrayList(u8) = .empty;
    const starts = try a.alloc(usize, count);
    for (starts, origins[0..count]) |*start, *origin| {
        const tree = try r.tree();
        start.* = source.items.len;
        const span = switch (tree) {
            .ident => |v| blk: {
                switch (v.prefix) {
                    .normal => {},
                    .raw => try source.appendSlice(a, "r#"),
                    .forced_keyword => return error.UnsupportedForcedKeyword,
                }
                if (v.symbol.len == 0) return error.EmptyMacroIdentifier;
                for (v.symbol, 0..) |ch, i| if (ch < 128 and ch != '_' and !std.ascii.isAlphabetic(ch) and !(i != 0 and std.ascii.isDigit(ch))) return error.InvalidMacroIdentifier;
                try source.appendSlice(a, v.symbol);
                break :blk v.span;
            },
            .punct => |v| blk: {
                if (v.joint) return error.UnsupportedJointMacroPunctuation;
                try source.append(a, v.ch);
                break :blk v.span;
            },
            .literal => |v| blk: {
                if (v.kind != .integer and v.kind != .float) return error.UnsupportedMacroLiteral;
                try source.appendSlice(a, v.symbol);
                if (v.suffix) |suffix| try source.appendSlice(a, suffix);
                break :blk v.span;
            },
            .group => return error.MissingMacroGroupFrame,
        };
        if (@backingInt(span) > spans.len) return error.UnknownBridgeSpan;
        origin.* = spans[@backingInt(span) - 1];
        origin.joint = false;
        try source.append(a, ' ');
    }
    if (r.rest.len != 0) return error.TrailingBridgeData;
    origins[count] = call;
    var out = try @import("../syntax/source.zig").lex(a, symbols, source.items, call.edition);
    if (out.tags.len != count + 1) return error.MacroTokenBoundary;
    r.rest = frame[8..];
    for (starts, 0..) |start, i| {
        if (out.starts.?[i] != start) return error.MacroTokenBoundary;
        const tag = out.tags[i];
        switch (try r.tree()) {
            .ident => if (!tt.ident(tag)) return error.InvalidMacroIdentifier,
            .punct => if (tag == .invalid) return error.InvalidBridgePunctuation,
            .literal => |v| if ((v.kind == .integer and tag != .int_lit) or (v.kind == .float and tag != .float_lit)) return error.InvalidMacroLiteral,
            .group => return error.MissingMacroGroupFrame,
        }
    }
    out.starts = null;
    out.origin = origins;
    return out;
}

pub fn checkGenerated(a: A, frames: []const S) !void {
    const t = std.testing;
    const Fixture = struct {
        fn read(_: A, file: S) !S {
            return file;
        }
    };
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    const Tag = @import("../syntax/tree.zig").Tag;
    const rows = [_]struct { issue: u16, program: S, site: Tag, structs: usize }{
        .{ .issue = 3377, .program = "#[derive(Emit)] pub struct Owner; pub fn get()->Generated { Generated }", .site = .attr, .structs = 2 },
        .{ .issue = 3349, .program = "#[emit] pub struct Owner; pub fn get()->Generated { Generated }", .site = .attr, .structs = 1 },
        .{ .issue = 4500, .program = "emit!(); pub fn get()->Generated { Generated }", .site = .item_macro_call, .structs = 1 },
    };
    for (rows, frames) |row, frame| {
        var opts = names.Options{ .symbols = syms, .id = @fromBackingInt(0), .file = row.program, .name = "caller", .read = Fixture.read, .edition = .rust2021 };
        const before = try names.build(a, opts);
        const tree = before.ast(@fromBackingInt(0));
        const index = std.mem.findScalar(Tag, tree.rows.items(.tag), row.site) orelse return error.MissingMacroCall;
        const call = @import("../names/defs.zig").Place{ .buffer = @fromBackingInt(0), .node = @fromBackingInt(@as(u32, @intCast(index))) };
        const origin = before.view(call.buffer).origin(@backingInt(tree.token(call.node)));
        opts.outputs = &.{.{ .call = call, .tokens = try tokens(a, syms, frame, &.{origin}, origin) }};
        const after = try names.build(a, opts);
        errdefer std.debug.print("issue {d} {any}\n", .{ row.issue, after.faults() });
        try t.expectEqual(0, after.faults().len);
        try t.expectEqual(row.structs, std.mem.countScalar(@import("../names/defs.zig").Kind, after.rows.items(.kind), .struct_));
    }
}
