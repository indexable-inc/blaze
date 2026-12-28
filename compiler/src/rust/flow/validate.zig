//! Structural checks independent of type queries. Check pooled operands
//! and projection payloads once, even when many places share the same path.
const std = @import("std");
const g = @import("graph.zig");
const ty = @import("../types/ty.zig");
const Origin = @import("../body/hir.zig").Origin;

pub fn validate(b: *const g.Body) !void {
    if (b.blocks.len == 0 or b.blocks[0].cleanup) return error.InvalidEntry;
    if (b.args >= b.locals.len or (b.spread and b.args == 0)) return error.InvalidArguments;
    if (b.statements.len != b.statement_origins.len) return error.InvalidOrigins;
    for (b.locals) |l| try term(l.ty);
    for (b.annotations) |a| try term(a);
    for (b.projections) |projection| switch (projection) {
        .index => |l| {
            try local(b, l);
            if (b.locals[@backingInt(l)].ty != ty.Ty.usize) return error.InvalidIndex;
        },
        .field => |f| try term(f.ty),
        .constant_index => |i| {
            if (i.from_end) {
                if (i.offset == 0 or i.offset > i.min_len) return error.InvalidIndex;
            } else if (i.offset >= i.min_len) return error.InvalidIndex;
        },
        .subslice => |s| if (!s.from_end and s.from > s.to) return error.InvalidSubslice,
        .deref, .downcast => {},
    };
    for (b.operands) |op| try operand(b, op);
    for (b.statements) |s| try statement(b, s);
    for (b.blocks) |block| {
        try range(block.statements, b.statements.len);
        try terminator(b, block.terminator, block.cleanup);
    }
}

fn term(t: ty.Term) !void {
    if (t == ty.Ty.err or t.isLocal()) return error.UnresolvedTerm;
}

fn range(r: g.Range, len: usize) !void {
    if (r.start > len or r.len > len - r.start) return error.InvalidRange;
}

fn local(b: *const g.Body, l: g.Local) !void {
    if (@backingInt(l) >= b.locals.len) return error.InvalidLocal;
}

fn place(b: *const g.Body, p: g.Place) !void {
    try local(b, p.local);
    try range(p.path, b.projections.len);
    if (p.path.len < 2) return;
    const path = b.projection(p);
    for (path[0 .. path.len - 1]) |step| if (step == .subslice) return error.InvalidSubslice;
}

/// A rest pattern reads or borrows a run. Writes and drops target the binding or individual elements.
fn storage(b: *const g.Body, p: g.Place) !void {
    try place(b, p);
    if (p.path.len != 0 and b.projection(p)[p.path.len - 1] == .subslice) return error.InvalidSubslice;
}

fn operand(b: *const g.Body, op: g.Operand) !void {
    switch (op) {
        .copy, .move => |p| try place(b, p),
        .constant => |c| {
            try term(c.ty);
            switch (c.value) {
                .item => |i| {
                    try term(i.args);
                    if (i.promoted) |index| {
                        if (index >= b.promoted.len) return error.InvalidPromotion;
                        if (b.phase == .lowered and b.promoted[index].phase != .lowered)
                            return error.UnloweredPromotion;
                    }
                },
                .term => |t| try term(t),
                .assembly => |i| if (i >= b.asms.len) return error.InvalidAsm,
                .zero_sized, .static, .bytes => {},
            }
        },
    }
}

fn onlyBuilt(b: *const g.Body) !void {
    if (b.phase != .built) return error.BorrowCheckArtifact;
}

fn statement(b: *const g.Body, s: g.Statement) !void {
    switch (s) {
        .assign => |a| {
            try storage(b, a.place);
            try rvalue(b, a.value);
        },
        .set_discriminant => |d| try storage(b, d.place),
        .storage_live, .storage_dead => |l| {
            try local(b, l);
            if (l == .ret) return error.ReturnStorage;
        },
        .assume => |op| try operand(b, op),
        .copy_nonoverlapping => |c| {
            try operand(b, c.from);
            try operand(b, c.to);
            try operand(b, c.count);
        },
        .fake_read => |f| {
            try onlyBuilt(b);
            try place(b, f.place);
        },
        .ascribe => |a| {
            try onlyBuilt(b);
            try place(b, a.place);
            switch (a.to) {
                .annotation => |i| if (i >= b.annotations.len) return error.InvalidAnnotation,
                .value => |v| try operand(b, v),
            }
        },
        .mention => |p| {
            try onlyBuilt(b);
            try place(b, p);
        },
    }
}

fn rvalue(b: *const g.Body, v: g.Rvalue) !void {
    switch (v) {
        .use => |op| try operand(b, op),
        .repeat => |r| {
            try operand(b, r.value);
            try term(r.len);
        },
        .ref => |r| {
            if (r.kind == .fake or r.kind == .two_phase or r.region != .erased) try onlyBuilt(b);
            try place(b, r.place);
        },
        .raw_ref => |r| try place(b, r.place),
        .cast => |c| {
            try operand(b, c.value);
            try term(c.ty);
        },
        inline .binary, .checked, .unchecked => |op, k| {
            if (k == .checked) switch (op.op) {
                .add, .sub, .mul, .shl, .shr => {},
                .div,
                .rem,
                .bit_xor,
                .bit_and,
                .bit_or,
                .eq,
                .lt,
                .le,
                .ne,
                .ge,
                .gt,
                .cmp,
                .offset,
                => return error.InvalidCheckedOp,
            };
            try operand(b, op.lhs);
            try operand(b, op.rhs);
        },
        .unary => |u| try operand(b, u.value),
        .discriminant => |p| try place(b, p),
        .aggregate => |a| {
            try range(a.fields, b.operands.len);
            switch (a.kind) {
                .array => |t| try term(t),
                .tuple => {},
                .adt => |d| {
                    try term(d.args);
                    if (d.active_field != null and a.fields.len != 1) return error.InvalidUnion;
                },
                inline .closure, .coroutine => |d| try term(d.args),
                .raw_ptr => |p| {
                    try term(p.pointee);
                    if (a.fields.len != 2) return error.InvalidRawPointer;
                },
            }
        },
        .size_of, .align_of => |t| try term(t),
        .thread_local, .runtime_check => {},
    }
}

fn edge(b: *const g.Body, to: g.Block, cleanup: bool) !void {
    const i = @backingInt(to);
    if (i >= b.blocks.len) return error.InvalidBlock;
    if (b.blocks[i].cleanup != cleanup) return error.InvalidCleanupEdge;
}

fn unwind(b: *const g.Body, u: g.Unwind, cleanup: bool) !void {
    switch (u) {
        .cleanup => |to| {
            if (cleanup) return error.NestedUnwind;
            try edge(b, to, true);
        },
        .resume_ => if (cleanup) return error.NestedUnwind,
        .terminate, .unreachable_ => {},
    }
}

fn targets(b: *const g.Body, r: g.Range, cleanup: bool) !void {
    try range(r, b.targets.len);
    for (b.targets[r.start..][0..r.len]) |t| try edge(b, t.block, cleanup);
}

fn terminator(b: *const g.Body, t: g.Terminator, cleanup: bool) !void {
    switch (t) {
        .goto => |to| try edge(b, to, cleanup),
        .switch_int => |s| {
            try operand(b, s.value);
            try term(s.ty);
            try targets(b, s.targets, cleanup);
            if (s.otherwise) |to| {
                try edge(b, to, cleanup);
            } else if (s.targets.len == 0) return error.EmptySwitch;
        },
        .return_ => if (cleanup) return error.CleanupReturn,
        .canceled => if (cleanup or b.phase == .lowered) return error.OutsideCoroutine,
        .unwind_resume, .unwind_terminate => if (!cleanup) return error.OutsideCleanup,
        .unreachable_ => {},
        .drop => |d| {
            try storage(b, d.place);
            if (d.with) |w| if (w == .call) try place(b, w.call.context);
            try edge(b, d.target, cleanup);
            try unwind(b, d.unwind, cleanup);
        },
        .call => |c| {
            try operand(b, c.callee);
            try range(c.args, b.operands.len);
            try storage(b, c.dest);
            if (c.target) |to| try edge(b, to, cleanup);
            try unwind(b, c.unwind, cleanup);
        },
        .tail_call => |c| {
            if (cleanup) return error.CleanupReturn;
            try operand(b, c.callee);
            try range(c.args, b.operands.len);
        },
        .assert => |a| {
            try operand(b, a.cond);
            try edge(b, a.target, cleanup);
            try unwind(b, a.unwind, cleanup);
            switch (a.message) {
                .bounds => |x| {
                    try operand(b, x.len);
                    try operand(b, x.index);
                },
                .misaligned => |x| {
                    try operand(b, x.required);
                    try operand(b, x.found);
                },
                .invalid_enum => |op| try operand(b, op),
                .overflow, .overflow_neg, .div_by_zero, .rem_by_zero, .null_pointer, .resumed => {},
            }
        },
        .yield => |y| {
            if (b.phase == .lowered) return error.UnloweredYield;
            if (cleanup) return error.CleanupYield;
            try operand(b, y.value);
            try storage(b, y.resume_arg);
            try edge(b, y.resume_at, false);
            if (y.on_drop) |to| try edge(b, to, false);
        },
        .false_edge => |f| {
            try onlyBuilt(b);
            try edge(b, f.real, cleanup);
            try edge(b, f.imaginary, cleanup);
        },
        .false_unwind => |f| {
            try onlyBuilt(b);
            try edge(b, f.real, cleanup);
            try unwind(b, f.unwind, cleanup);
        },
    }
}

test "rust.flow graph ranges, phases and cleanup boundaries" {
    const t = std.testing;
    const o: Origin = .{ .place = .{ .buffer = @fromBackingInt(0), .node = .none }, .token = @fromBackingInt(0) };
    const cleanup: g.Block = @fromBackingInt(1);
    const p: g.Place = .of(.ret);
    var blocks = [_]g.BlockInfo{
        .{ .statements = .{ .len = 1 }, .terminator = .return_, .origin = o },
        .{ .statements = .{}, .terminator = .unwind_resume, .origin = o, .cleanup = true },
    };
    var statements = [_]g.Statement{.{ .mention = p }};
    var body: g.Body = .{
        .phase = .built,
        .owner = .none,
        .args = 0,
        .locals = &.{.{ .ty = .bool, .mutable = true, .origin = o }},
        .blocks = &blocks,
        .statements = &statements,
        .statement_origins = &.{o},
        .projections = &.{},
        .operands = &.{},
        .targets = &.{},
        .promoted = &.{},
        .asms = &.{},
        .annotations = &.{},
    };
    try validate(&body);
    body.phase = .checked;
    try t.expectError(error.BorrowCheckArtifact, validate(&body));
    statements[0] = .{ .assume = .{ .copy = p } };
    blocks[0].terminator = .{ .yield = .{
        .value = .{ .copy = p },
        .resume_arg = p,
        .resume_at = .entry,
        .on_drop = null,
    } };
    try validate(&body);
    body.phase = .lowered;
    try t.expectError(error.UnloweredYield, validate(&body));
    blocks[0].terminator = .{ .drop = .{ .place = p, .target = .entry, .unwind = .{ .cleanup = cleanup } } };
    try validate(&body);
    blocks[0].terminator = .{ .goto = cleanup };
    try t.expectError(error.InvalidCleanupEdge, validate(&body));
    blocks[0].terminator = .{ .goto = @fromBackingInt(2) };
    try t.expectError(error.InvalidBlock, validate(&body));
    blocks[0].terminator = .return_;
    blocks[0].statements = .{ .start = 1, .len = std.math.maxInt(u32) };
    try t.expectError(error.InvalidRange, validate(&body));
    blocks[0].statements = .{ .len = 1 };
    statements[0] = .{ .assume = .{ .move = .of(@fromBackingInt(1)) } };
    try t.expectError(error.InvalidLocal, validate(&body));
    statements[0] = .{ .assume = .{ .copy = .{ .local = .ret, .path = .{ .len = 1 } } } };
    try t.expectError(error.InvalidRange, validate(&body));
    statements[0] = .{ .assign = .{
        .place = p,
        .value = .{ .ref = .{ .region = .erased, .kind = .two_phase, .place = p } },
    } };
    try t.expectError(error.BorrowCheckArtifact, validate(&body));
}

test "rust.flow a run of an array can only end an input place" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const ts: ty.Types = .{ .global = try arena.allocator().create(ty.Global) };
    try ts.global.init(arena.allocator());
    const array = try ts.make(.{ .array = .{ .elem = .bool, .len = try g.integerTerm(ts, .usize, 4) } });
    const o: Origin = .{ .place = .{ .buffer = @fromBackingInt(0), .node = .none }, .token = @fromBackingInt(0) };
    const arg: g.Local = @fromBackingInt(1);
    const elem: g.Place = .{ .local = arg, .path = .{ .len = 1 } };
    const run: g.Place = .{ .local = arg, .path = .{ .start = 1, .len = 1 } };
    const indexed: g.Place = .{ .local = arg, .path = .{ .start = 1, .len = 2 } };
    const empty: g.Place = .{ .local = arg, .path = .{ .start = 3, .len = 1 } };
    const projections = [_]g.Projection{
        .{ .constant_index = .{ .offset = 0, .min_len = 4, .from_end = false } },
        .{ .subslice = .{ .from = 1, .to = 3, .from_end = false } },
        .{ .constant_index = .{ .offset = 0, .min_len = 2, .from_end = false } },
        .{ .subslice = .{ .from = 1, .to = 1, .from_end = false } },
    };
    var statements = [_]g.Statement{.{ .assign = .{ .place = .of(.ret), .value = .{ .use = .{ .move = run } } } }};
    var blocks = [_]g.BlockInfo{
        .{
            .statements = .{ .len = 1 },
            .terminator = .{ .drop = .{ .place = elem, .target = @fromBackingInt(1), .unwind = .terminate } },
            .origin = o,
        },
        .{ .statements = .{}, .terminator = .return_, .origin = o },
    };
    const body: g.Body = .{
        .phase = .built,
        .owner = .none,
        .args = 1,
        .locals = &.{
            .{ .ty = try g.stepType(ts, array, projections[1]), .mutable = true, .origin = o },
            .{ .ty = array, .mutable = true, .origin = o },
        },
        .blocks = &blocks,
        .statements = &statements,
        .statement_origins = &.{o},
        .projections = &projections,
        .operands = &.{},
        .targets = &.{},
        .promoted = &.{},
        .asms = &.{},
        .annotations = &.{},
    };
    try validate(&body);
    statements[0].assign.value.use = .{ .copy = run };
    try validate(&body);
    for ([_]g.Place{ run, empty }) |part| {
        blocks[0].terminator.drop.place = part;
        try t.expectError(error.InvalidSubslice, validate(&body));
    }
    blocks[0].terminator.drop.place = elem;
    statements[0].assign.place = run;
    try t.expectError(error.InvalidSubslice, validate(&body));
    statements[0].assign = .{ .place = elem, .value = .{ .use = .{ .move = indexed } } };
    try t.expectError(error.InvalidSubslice, validate(&body));
}
