//! Forward the physical ABI assigned by the caller through a load-time bind.
const std = @import("std");
const rust = @import("../mod.zig");
const abi = @import("../code/abi.zig");
const ssa = @import("../../ir/ssa/mod.zig");

pub fn thunk(a: std.mem.Allocator, ts: rust.ty.Types, signature: rust.ty.Sig, symbol: u32, opts: rust.code.calls.Options) !ssa.Function {
    if (ts.tag(signature) != .sig) return error.InvalidSignature;
    const sig = ts.get(signature).sig;
    if (sig.abi == .empty or sig.abi != opts.c_abi) return error.GapAbi;
    if (sig.flags.variadic) return error.GapForeignVariadic;
    if (opts.target != .apple_arm64) return error.GapForeignTarget;
    const types = ts.items(sig.tys);
    if (types.len == 0) return error.InvalidSignature;
    for (types) |arg| if (arg.sort != .ty) return error.InvalidSignature;
    const result = types[types.len - 1].term();
    var plan = try abi.Plan.init(ts, result, true, opts);
    if (plan.indirect or plan.output.isPair()) return error.GapForeignReturn;
    for (types[0 .. types.len - 1]) |param| {
        try plan.add(ts, param.term());
        // An incoming argument area belongs to the caller's frame.
        if (plan.cursor.bytes != 0) return error.GapForeignStack;
    }
    const physical = plan.signature();
    var b = try ssa.SsaBuilder.init(a, "", physical.params, physical.result);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    var args: [ssa.MAX_PARAMS]ssa.ValueId = undefined;
    for (physical.params, 0..) |_, i| args[i] = try b.param(@intCast(i));
    const address = try b.externAddr(symbol);
    const value = try b.invoke(.{ .indirect = address }, physical, args[0..physical.params.len]);
    if (result == rust.ty.Ty.never) {
        try b.trap();
    } else {
        try b.ret(if (physical.result == .void) null else value);
    }
    return b.finish();
}

pub fn linkName(a: std.mem.Allocator, q: *rust.session.Database.Worker, d: rust.ids.Def) ![]const u8 {
    var result: ?[]const u8 = null;
    for (q.attrs(d)) |place| {
        const home = q.db.crates[d.crate];
        const tree = &q.src(d, place).tree;
        if (tree.tag(place.node) != .attr) continue;
        const attr = tree.as(.attr, place.node);
        const segments = tree.list(tree.as(.path, attr.path).segments);
        if (segments.len != 1) continue;
        const v = home.view(place.buffer);
        if (!std.mem.eql(u8, v.word(@backingInt(tree.token(segments[0]))), "link_name")) continue;
        const i = @backingInt(attr.args.start);
        if (result != null or @backingInt(attr.args.end) - i != 2 or v.tokens.tags[i] != .eq) return error.GapForeignName;
        const name = try @import("../names/builtin.zig").decode(a, v, i + 1);
        if (name.len == 0 or name[0] == 1 or std.mem.indexOfScalar(u8, name, 0) != null) return error.GapForeignName;
        result = name;
    }
    return result orelse q.text(q.name(d));
}
