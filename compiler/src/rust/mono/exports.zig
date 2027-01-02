//! A library for a host that has no linker: its code is all that the exported C functions of the crate reach.
const std = @import("std");
const names = @import("../names/crate.zig");
const ty = @import("../types/ty.zig");
const ids = @import("../ids.zig");
const abi = @import("../code/abi.zig");
const slices = @import("../code/slices.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const mono = @import("mod.zig");
const Def = ids.Def;

/// The host has no names but these, so a crate without any is an error.
pub fn make(queue: *mono.Queue, root: *const names.Crate, workers: anytype, measurement: ?mono.Measurement) !void {
    const q = queue.q;
    var list: std.ArrayList(ssa.Module.Export) = .empty;
    for (root.rows.items(.kind), 0..) |kind, i| {
        if (kind != .fn_ and kind != .assoc_fn and kind != .static) continue;
        const d = try Def.init(root.options.id, @intCast(i));
        const dispatch = @import("dispatch.zig");
        const raw = dispatch.exported(q, d) orelse continue;
        errdefer if (queue.out.at == Def.none) {
            queue.out.at = d;
        };
        const text = q.text(raw);
        if (!dispatch.validSymbol(text)) return error.GapForeignName;
        const name = dispatch.normalize(queue.out.target, text);
        if (kind == .static) return error.GapStaticExport;
        if ((try q.generics(d)).count() != 0) return error.GapGenericExport;
        const sig = queue.ts.get((try q.signature(d)).sig).sig;
        if (sig.abi == .empty or sig.flags.variadic or queue.follows(sig.abi) != queue.out.target) {
            return refuse(queue, name, "is not `extern \"C\"`", error.GapExportAbi);
        }
        const id = std.math.cast(u32, queue.jobs.items.len) orelse return error.TooManyInstances;
        try queue.seed(d);
        std.debug.assert(queue.jobs.items.len == id + 1);
        const all = queue.ts.items(sig.tys);
        const params = try queue.a.alloc(ssa.IrType, all.len - 1);
        for (params, all[0..params.len]) |*to, t| to.* = try seen(queue, name, t.term(), false);
        try list.append(queue.a, .{
            .name = name,
            .function = id,
            .params = params,
            .result = try seen(queue, name, all[params.len].term(), true),
        });
    }
    if (list.items.len == 0) return error.MissingExport;
    if (measurement) |m| return queue.measure(m.backing, m.coverage, workers, null);
    try queue.finish(workers);
    // Nothing here runs before the host calls.
    if (queue.sections.begins()) return error.GapLinkSection;
    queue.out.module.exports = list.items;
}

/// The type that the host sees: a pointer and a number of up to 32 bits are words.
fn seen(queue: *mono.Queue, name: []const u8, t: ty.Ty, result: bool) !ssa.IrType {
    const ts = queue.ts;
    if (result and (t == ty.Ty.unit or t == ty.Ty.never)) return .void;
    _ = try queue.layout.get(t);
    const one = try abi.carrier(ts, &queue.records, t, true);
    const word: ssa.IrType = if (ts.word() == 4) .u32 else .u64;
    switch (ts.tag(one)) {
        .ptr, .ref => if (!slices.fat(ts, &queue.records, one)) return word,
        .fn_ptr => return word,
        .prim => switch (ts.get(one).prim) {
            .f32 => return .f32,
            .f64 => return .f64,
            .i64, .u64 => return .u64,
            .isize, .usize => return word,
            .bool, .char, .i8, .i16, .i32, .u8, .u16, .u32 => return .u32,
            .i128, .u128, .f16, .f128, .str, .never => {},
        },
        else => {},
    }
    return refuse(
        queue,
        name,
        "takes or returns something that is no number and no pointer of one word",
        error.GapExportType,
    );
}

fn refuse(queue: *mono.Queue, name: []const u8, why: []const u8, err: anyerror) anyerror {
    queue.out.said.fault = try std.fmt.allocPrint(queue.a, "{t} `{s}` {s}", .{ err, name, why });
    return err;
}
