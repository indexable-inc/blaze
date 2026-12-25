//! A block of inline assembly is a call of the function that its text makes: the inputs are its
//! arguments, and it returns a tuple of the outputs. With labels, a last `u64` in that tuple says
//! where the block left: 0 after its last instruction, `n + 1` at label `n`.
//! So the borrow check, drops and coroutines see a call and need no rule for assembly.
const std = @import("std");
const hir = @import("../../body/hir.zig");
const ty = @import("../../types/ty.zig");
const g = @import("../graph.zig");
const T = ty.Ty;
const ArrayList = std.ArrayList;

pub fn emit(s: anytype, x: *const hir.Asm, d: g.Place, o: @TypeOf(s.h.expr_origins[0])) anyerror!void {
    const ops = try s.a.alloc(g.Asm.Operand, x.operands.len);
    var args: ArrayList(g.Operand) = .empty;
    var params: ArrayList(ty.Arg) = .empty;
    var fields: ArrayList(ty.Arg) = .empty;
    var places: ArrayList(g.Place) = .empty;
    var labels: ArrayList(hir.Expr) = .empty;
    for (x.operands, ops) |op, *out| switch (op) {
        .in => |v| {
            const t = s.result(v.value);
            out.* = .{ .reg = .{
                .reg = v.reg,
                .written = false,
                .late = false,
                .input = @intCast(args.items.len),
                .output = null,
            } };
            try args.append(s.a, try s.operand(v.value));
            try params.append(s.a, .of(.ty, t));
        },
        .out => |v| {
            out.* = .{ .reg = .{ .reg = v.reg, .written = true, .late = v.late, .input = null, .output = null } };
            const p = v.place.unwrap() orelse continue;
            out.reg.output = @intCast(places.items.len);
            try places.append(s.a, try s.place(p));
            try fields.append(s.a, .of(.ty, s.result(p)));
        },
        .in_out => |v| {
            const t = s.result(v.value);
            out.* = .{ .reg = .{
                .reg = v.reg,
                .written = true,
                .late = v.late,
                .input = @intCast(args.items.len),
                .output = null,
            } };
            const to = v.place.unwrap();
            // One place that is read and written is looked up once.
            const same: ?g.Place = if (to != null and to.? == v.value) try s.place(v.value) else null;
            try args.append(s.a, if (same) |p| .{ .copy = p } else try s.operand(v.value));
            try params.append(s.a, .of(.ty, t));
            const p = to orelse continue;
            out.reg.output = @intCast(places.items.len);
            try places.append(s.a, same orelse try s.place(p));
            try fields.append(s.a, .of(.ty, s.result(p)));
        },
        .const_ => |def| out.* = .{ .const_ = s.facts.assembly.get(def) orelse return error.InvalidConstant },
        .sym => |p| out.* = .{ .sym = p.base.res.def },
        .label => |e| {
            out.* = .{ .label = @intCast(labels.items.len) };
            try labels.append(s.a, e);
        },
    };
    const many = labels.items.len != 0;
    if (many) try fields.append(s.a, .of(.ty, .prim(.u64)));
    const never = x.kind != .inline_ or (x.options.noreturn and !many);
    const output: T = if (never)
        .never
    else if (fields.items.len == 0)
        .unit
    else
        try s.ts.make(.{ .tuple = .{ .elems = try s.ts.list(fields.items) } });
    try params.append(s.a, .of(.ty, output));
    const sig = try s.ts.make(.{ .sig = .{ .tys = try s.ts.list(params.items), .flags = .{}, .abi = .empty } });
    const index = std.math.cast(u32, s.asms.items.len) orelse return error.TooManyOperands;
    try s.asms.append(s.a, .{
        .template = x.template,
        .options = x.options,
        .clobber_abis = x.clobber_abis,
        .operands = ops,
    });

    const at = std.math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
    try s.operands.appendSlice(s.a, args.items);
    const made = if (output == T.unit) d else try s.temp(output, o);
    const next = try s.block();
    s.finish(.{ .call = .{
        .callee = .{ .constant = .{
            .ty = try s.ts.make(.{ .fn_ptr = .{ .regions = 0, .sig = sig } }),
            .value = .{ .assembly = index },
        } },
        .args = .{ .start = at, .len = @intCast(args.items.len) },
        .dest = made,
        .target = if (never) null else next,
        .unwind = if (x.options.may_unwind) s.unwind(s.active.items.len) else .unreachable_,
    } }, o);
    s.start(next);
    if (output == T.unit or never) return;
    // An output that a label's block reads is there too.
    for (places.items, 0..) |to, i| {
        const from = try s.project(made, .{ .field = .{ .index = @intCast(i), .ty = fields.items[i].term() } });
        try s.assign(to, .{ .use = .{ .copy = from } }, o);
    }
    if (!many) return s.assign(d, .{ .use = .{ .constant = .{ .ty = .unit, .value = .zero_sized } } }, o);

    const from = try s.project(made, .{ .field = .{ .index = @intCast(places.items.len), .ty = .prim(.u64) } });
    const first = std.math.cast(u32, s.targets.items.len) orelse return error.TooManyTargets;
    const starts = try s.a.alloc(g.Block, labels.items.len);
    for (starts, 1..) |*b, n| {
        b.* = try s.block();
        try s.targets.append(s.a, .{ .value = n, .block = b.* });
    }
    const through = try s.block();
    const join = try s.block();
    s.finish(
        .{ .switch_int = .{
            .value = .{ .copy = from },
            .ty = .prim(.u64),
            .targets = .{ .start = first, .len = @intCast(starts.len) },
            .otherwise = through,
        } },
        o,
    );
    const before = s.active.items.len;
    for (starts, labels.items) |b, e| {
        s.start(b);
        try s.into(e, d);
        try s.end(before, o);
        s.finish(.{ .goto = join }, o);
    }
    s.start(through);
    if (x.options.noreturn) s.finish(.unreachable_, o) else {
        try s.assign(d, .{ .use = .{ .constant = .{ .ty = .unit, .value = .zero_sized } } }, o);
        s.finish(.{ .goto = join }, o);
    }
    s.start(join);
}
