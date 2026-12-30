//! Evaluate during checking too. An unused function never enters the codegen queue.
const std = @import("std");
const Worker = @import("../items/mod.zig").CrateDatabase.Worker;
const Queue = @import("mod.zig").Queue;
const ids = @import("../ids.zig");
const T = @import("../types/ty.zig").Term;
const Call = @import("../flow/literal.zig").Call;
const Stored = @import("../flow/stored.zig").Stored;

pub fn evaluate(
    q: *Worker,
    owner: ids.Def,
    function: T,
    result: T,
    value: @import("../items/literal.zig").Input,
) anyerror!?ids.Symbol {
    const queue = try Queue.evaluator(q);
    const call = try Call.init(queue.ts, q, function);
    if (call.output != result and !try queue.frozen(call.output)) return error.GapMutableLiteralPromotion;
    var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse q.a);
    defer arena.deinit();
    const a = arena.allocator();
    const place = q.column(owner, .place);
    const body = switch (value) {
        .scalar => |scalar| try call.body(a, queue.ts, owner, result, scalar, .{
            .place = place,
            .token = q.src(owner, place).tree.token(place.node),
        }),
        .list => |list| try @import("../flow/stored.zig").constantList(
            a,
            queue.ts,
            q,
            @ptrCast(@alignCast(list.h)),
            @ptrCast(@alignCast(list.t)),
            list.i,
            call,
        ),
    };
    const stored = try Stored.of(a, a, a, body, &.{});
    const prior = .{ queue.out.fault, queue.out.body, queue.out.flow_site, queue.out.step, queue.out.constant };
    defer {
        queue.out.fault, queue.out.body, queue.out.flow_site, queue.out.step, queue.out.constant = prior;
    }
    queue.out.fault = null;
    queue.out.body = .none;
    queue.out.flow_site = null;
    const asks = queue.mute();
    defer queue.asks = asks;
    var message: ?ids.Symbol = null;
    const image = queue.runWithMessage(&stored, .no_args, 0, &message) catch |err| {
        if (err == error.ConstantPanics and message != null) return message;
        return err;
    };
    _ = try queue.valid(image, try queue.represent(result, .no_args), .constant);
    return null;
}
