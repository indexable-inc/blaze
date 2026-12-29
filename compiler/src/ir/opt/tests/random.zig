//! Random programs do after a pass what they did before it.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../../ssa/mod.zig");
const check = ssa.testing.random.check;
const heap = std.heap;
const testing = std.testing;

/// Runs `pass` on each function by itself.
fn each(
    comptime pass: fn (Allocator, *ssa.Function, Allocator) anyerror!void,
) fn (Allocator, *ssa.Module) anyerror!void {
    return struct {
        fn change(a: Allocator, m: *ssa.Module) !void {
            for (m.functions.items) |*f| {
                var scratch = heap.ArenaAllocator.init(heap.smp_allocator);
                defer scratch.deinit();
                try pass(a, f, scratch.allocator());
            }
        }
    }.change;
}

test "joined blocks and skipped jumps keep what random programs do" {
    try check(testing.allocator, 400, each(struct {
        fn pass(a: Allocator, f: *ssa.Function, scratch: Allocator) !void {
            const cfg = @import("../cfg.zig");
            _ = try cfg.simplify(a, f, scratch, null);
            // Nothing is left for a second time.
            if (try cfg.simplify(a, f, scratch, null)) return error.Different;
        }
    }.pass));
}

test "what is decided from facts keeps what random programs do" {
    try check(testing.allocator, 400, each(struct {
        fn pass(a: Allocator, f: *ssa.Function, scratch: Allocator) !void {
            for (0..4) |_| if (!try @import("../flow.zig").run(a, f, scratch, true)) break;
        }
    }.pass));
}

test "bytes read at once keep what random programs do" {
    try check(testing.allocator, 400, each(struct {
        fn pass(a: Allocator, f: *ssa.Function, scratch: Allocator) !void {
            _ = try @import("../gather.zig").run(a, f, scratch);
        }
    }.pass));
}

test "ways that skip a block keep what random programs do" {
    const Joins = struct {
        var changed: usize = 0;

        fn pass(a: Allocator, f: *ssa.Function, scratch: Allocator) !void {
            for (0..3) |_| {
                const joined = try @import("../joins.zig").run(a, f, scratch);
                _ = try @import("../cfg.zig").simplify(a, f, scratch, null);
                if (!joined) break;
                changed += 1;
            }
        }
    };
    try check(testing.allocator, 400, each(Joins.pass));
    try testing.expect(Joins.changed != 0);
}

test "rotated loops keep what random programs do" {
    try check(testing.allocator, 400, each(struct {
        fn pass(a: Allocator, f: *ssa.Function, scratch: Allocator) !void {
            _ = try @import("../rotate.zig").run(a, f, scratch);
        }
    }.pass));
}

test "unrolled loops keep what random programs do" {
    try check(testing.allocator, 400, each(struct {
        fn pass(a: Allocator, f: *ssa.Function, scratch: Allocator) !void {
            _ = try @import("../loop_unroll.zig").run(a, f, scratch);
        }
    }.pass));
}

test "one function optimized alone keeps what random programs do" {
    try check(testing.allocator, 400, each(struct {
        fn pass(a: Allocator, f: *ssa.Function, _: Allocator) !void {
            _ = try @import("../pipeline.zig").optimizeFunc(a, f);
        }
    }.pass));
}

test "an optimized module keeps what random programs do" {
    try check(testing.allocator, 400, struct {
        fn change(a: Allocator, m: *ssa.Module) !void {
            _ = try @import("../driver.zig").optimizeModule(a, m);
        }
    }.change);
}

test "phis that are always equal are one and keep what random programs do" {
    const Twins = struct {
        var joined: usize = 0;

        fn pass(a: Allocator, f: *ssa.Function, scratch: Allocator) !void {
            _ = try @import("../sroa.zig").runSroa(a, f);
            if (try @import("../twins.zig").run(f, scratch)) joined += 1;
        }
    };
    try check(testing.allocator, 400, each(Twins.pass));
    try testing.expect(Twins.joined > 20);
}

test "a local that calls borrow keeps what random programs do" {
    const Lent = struct {
        var moved: usize = 0;

        fn change(a: Allocator, m: *ssa.Module) !void {
            var scratch = heap.ArenaAllocator.init(heap.smp_allocator);
            defer scratch.deinit();
            const facts = try @import("../effects.zig").infer(scratch.allocator(), m);
            for (m.functions.items) |*f| {
                if (try @import("../lent.zig").run(a, f, facts, scratch.allocator())) moved += 1;
                // The copies are no reason for more of them.
                if (try @import("../lent.zig").run(a, f, facts, scratch.allocator())) return error.Different;
            }
        }
    };
    try check(testing.allocator, 400, Lent.change);
    try testing.expect(Lent.moved != 0);
}

test "a field that a loop changes keeps what random programs do" {
    const Fields = struct {
        var moved: usize = 0;

        fn change(a: Allocator, m: *ssa.Module) !void {
            var scratch = heap.ArenaAllocator.init(heap.smp_allocator);
            defer scratch.deinit();
            const facts = try @import("../effects.zig").infer(scratch.allocator(), m);
            for (m.functions.items) |*f| {
                if (try @import("../loop_fields.zig").run(a, f, facts, m, scratch.allocator())) moved += 1;
                if (try @import("../loop_fields.zig").run(a, f, facts, m, scratch.allocator())) return error.Different;
            }
        }
    };
    try check(testing.allocator, 400, Fields.change);
    try testing.expect(Fields.moved > 20);
}

test "one test in place of several keeps what random programs do" {
    const Tests = struct {
        var joined: usize = 0;

        fn change(a: Allocator, m: *ssa.Module) !void {
            var scratch = heap.ArenaAllocator.init(heap.smp_allocator);
            defer scratch.deinit();
            for (m.functions.items) |*f| {
                if (try @import("../one_test.zig").run(a, f, &.{}, scratch.allocator())) joined += 1;
            }
        }
    };
    try check(testing.allocator, 400, Tests.change);
    try testing.expect(Tests.joined > 0);
}

test "a mask in place of a chain of comparisons keeps what random programs do" {
    const Pass = struct {
        var masks: usize = 0;

        fn pass(a: Allocator, f: *ssa.Function, scratch: Allocator) !void {
            masks += @intFromBool(try @import("../sets.zig").run(a, f, scratch));
        }
    };
    try check(testing.allocator, 400, each(Pass.pass));
    try testing.expect(Pass.masks > 40);
}

test "loops written out keep what random programs do" {
    const Pass = struct {
        var written: usize = 0;

        fn change(a: Allocator, m: *ssa.Module) !void {
            var scratch = heap.ArenaAllocator.init(heap.smp_allocator);
            defer scratch.deinit();
            for (m.functions.items) |*f| {
                for (0..3) |_| {
                    if (!try @import("../short_loops.zig").run(a, f, m, scratch.allocator())) break;
                    written += 1;
                    // What nobody comes to any more is out of the way of the next round.
                    _ = try @import("../cfg.zig").simplify(a, f, scratch.allocator(), null);
                }
            }
        }
    };
    try check(testing.allocator, 400, Pass.change);
    try testing.expect(Pass.written > 40);
}

test "questions asked together keep what random programs do" {
    const Pass = struct {
        var joined: usize = 0;

        fn pass(a: Allocator, f: *ssa.Function, scratch: Allocator) !void {
            // As they are written and as a target gets them, and with more of the second question than a build allows.
            const limits = &@import("../choices.zig").limits;
            const usual = limits.joined;
            defer limits.joined = usual;
            limits.joined = 8;
            joined += @intFromBool(try @import("../joined_branches.zig").run(a, f, scratch, .conditional_compare));
            _ = try @import("../pipeline.zig").optimizeFunc(a, f);
            joined += @intFromBool(try @import("../joined_branches.zig").run(a, f, scratch, .conditional_compare));
        }
    };
    const Collapsed = struct {
        fn pass(a: Allocator, f: *ssa.Function, scratch: Allocator) !void {
            const limits = &@import("../choices.zig").limits;
            const usual = limits.joined;
            defer limits.joined = usual;
            limits.joined = 8;
            _ = try @import("../joined_branches.zig").run(a, f, scratch, .collapsed_only);
            _ = try @import("../pipeline.zig").optimizeFunc(a, f);
            _ = try @import("../joined_branches.zig").run(a, f, scratch, .collapsed_only);
        }
    };
    // Few of them ask two such questions.
    try check(testing.allocator, 1000, each(Pass.pass));
    try testing.expect(Pass.joined > 10);
    try check(testing.allocator, 400, each(Collapsed.pass));
}
