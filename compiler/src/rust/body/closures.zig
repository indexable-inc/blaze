//! What `items` asks about closures: only the checked body of their owner knows it.
const std = @import("std");
const ty = @import("../types/ty.zig");
const Def = @import("../ids.zig").Def;
const Error = @import("../types/query.zig").Error;
const Closure = @import("../items/signature.zig").Closure;
const body = @import("mod.zig");
const CrateDatabase = @import("../items/mod.zig").CrateDatabase;

pub fn closures(q: *CrateDatabase.Worker, owner: Def) Error![]const Closure {
    const cr = q.db.crates[owner.crate];
    var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse q.a);
    defer arena.deinit();
    const a = arena.allocator();
    const b = body.lower(a, cr, owner, q.db.symbols) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        return q.failed(owner, err);
    };
    const local = try a.create(ty.Types.Local);
    try local.init(a);
    const saved = q.current;
    defer q.current = saved;
    q.current = owner.owner();
    const result = body.check(a, .{ .global = q.db.types.global, .local = local }, q, &b, cr.options.edition) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        return q.failed(owner, err);
    };
    if (result.faults.len != 0) return q.report(owner, result.faults[0].code.state(), @tagName(result.faults[0].code));
    const out = try q.a.alloc(Closure, result.closures.len);
    for (result.closures, out) |cl, *slot| {
        const args = try a.alloc(ty.Arg, cl.captures.len);
        for (cl.captures, args) |cap, *arg| arg.* = .of(.ty, cap.ty);
        slot.* = .{ .def = cl.def, .value = .{ .kind = cl.kind, .signature = .{ .regions = cl.signature.regions, .sig = cl.signature.sig, .constness = cl.signature.constness, .bound = cl.signature.bound, .has_self = false }, .captures = try q.types.list(args) } };
    }
    std.mem.sortUnstable(Closure, out, {}, Closure.before);
    return out;
}
