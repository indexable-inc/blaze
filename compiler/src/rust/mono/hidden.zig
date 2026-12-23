//! What a trait's method hides with `impl Trait` is what the method that `Self` selects returns there.
const std = @import("std");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const query = @import("../types/query.zig");
const hidden = @import("../types/hidden.zig");
const solving = @import("../types/mod.zig");
const Def = @import("../ids.zig").Def;
const T = ty.Ty;

/// The type behind the opaque type `def` of `method`, which a trait declares. `args` hold no parameter.
pub fn find(queue: anytype, method: Def, def: Def, args: T) anyerror!T {
    const ts = queue.ts;
    const key = try ts.make(.{ .alias = .{ .kind = .opaque_, .def = def, .args = args } });
    const r = queue.q.reads;
    if (queue.hidden.get(key)) |known| {
        queue.origins.hidden.met(r, key);
        return known;
    }
    if (r) |x| x.open();
    defer queue.origins.hidden.close(r, key);
    const own = try query.front(queue.q, ts, method, args);
    var infer = solving.infer.Table.codegen(queue.scratch, ts);
    defer infer.deinit();
    var solver = solving.solve.Solver(@TypeOf(queue.q)).init(queue.q, &infer, &queue.solve_cache, T.no_args);
    const selected = try @import("dispatch.zig").implementing(queue, &solver, method, own);
    const value = if (selected.def == method) value: {
        _ = try queue.checkedBody(method);
        break :value try queue.normalized(try @import("../body/stored.zig").hides(queue.q, method, def), args);
    } else value: {
        var walk: hidden.Walk(@TypeOf(queue)) = .{ .context = queue, .method = method, .args = args };
        defer walk.found.deinit(queue.scratch);
        const declared = try hidden.output(ts, (try queue.q.signature(method)).sig);
        const returned = try hidden.output(ts, (try queue.q.signature(selected.def)).sig);
        try walk.pair(declared, try queue.normalized(returned, selected.args));
        break :value try walk.behind(def);
    };
    try queue.hidden.put(queue.a, key, value);
    return value;
}
