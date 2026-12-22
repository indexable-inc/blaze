//! A block of inline assembly in an instance: its registers are chosen, its text is encoded, and the call
//! that stands for it becomes one of a function of the module. That function takes a pointer to the
//! inputs and one to the outputs, each only if there are any.
const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const ids = @import("../ids.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const code = @import("../code/lower.zig");
const asmr = @import("../../codegen/assembler.zig");
const maker = @import("../../codegen/inline_asm.zig");
const Rewrite = @import("intrinsics.zig").Rewrite;
const T = ty.Ty;
const Item = @FieldType(@FieldType(g.Constant, "value"), "item");

/// The blocks without symbols, by their code and signature.
pub const Known = std.StringHashMapUnmanaged(T);

pub fn call(queue: anytype, r: *Rewrite, index: usize, args: ty.List, depth: u32) !void {
    const block = &r.blocks[index];
    const c = block.terminator.call;
    if (c.callee != .constant or c.callee.constant.value != .assembly) return;
    try r.start();
    const ts = queue.ts;
    const x = r.b.asms[c.callee.constant.value.assembly];
    const a = r.a;
    const target = ssa.convention.host orelse return error.GapAssemblyTarget;
    if (x.options.att_syntax) return error.GapAttSyntax;
    // The function made here has no unwind table.
    if (x.options.may_unwind and queue.panic != .abort) return error.GapUnwindingAssembly;

    const inputs = try a.dupe(g.Operand, try code.range(g.Operand, r.operands.items, c.args));
    const fields = try a.alloc(ty.Arg, inputs.len);
    for (inputs, fields) |op, *f| f.* = .of(.ty, try r.typeOf(op));
    var in: ?T = null;
    if (inputs.len != 0) in = try queue.represent(try ts.make(.{ .tuple = .{ .elems = try ts.list(fields) } }), T.no_args);
    const result = try r.typeOf(.{ .copy = c.dest });
    const out: ?T = if (result == T.unit or result == T.never) null else result;

    var symbols: std.ArrayList(Symbol) = .empty;
    const operands = try a.alloc(maker.Operand, x.operands.len);
    var labels = false;
    for (x.operands, operands) |op, *to| to.* = switch (op) {
        .reg => |v| .{
            .reg = .{
                .name = queue.q.text(v.reg.name),
                .explicit = v.reg.explicit,
                .written = v.written,
                .late = v.late,
                .in = if (v.input) |i| try slot(queue, in.?, i) else null,
                .out = if (v.output) |i| try slot(queue, out.?, i) else null,
            },
        },
        .const_ => |k| blk: {
            const value: g.Constant = switch (k) {
                .item => |item| made: {
                    const key: Item = .{ .def = item.def, .args = try queue.concrete(item.args, args) };
                    try queue.evaluate(key);
                    break :made .{ .ty = queue.pool.items.get(key).?.t, .value = .{ .item = key } };
                },
                .term => |term| made: {
                    const known = try queue.concrete(term, args);
                    if (ts.tag(known) != .ct_int) return error.GapAssemblyConstant;
                    break :made .{ .ty = ts.get(known).ct_int.ty, .value = .{ .term = known } };
                },
            };
            break :blk .{ .text = try digits(a, ts, value.ty, try code.constants.bits(ts, &queue.pool, value)) };
        },
        .sym => |d| blk: {
            try symbols.append(a, try symbol(queue, d, depth));
            break :blk .{ .symbol = @intCast(symbols.items.len - 1) };
        },
        .label => |n| blk: {
            labels = true;
            break :blk .{ .label = n };
        },
    };
    const template = try a.alloc(maker.Piece, x.template.len);
    for (x.template, template) |part, *to| to.* = switch (part) {
        .text => |s| .{ .text = queue.q.text(s) },
        .operand => |o| .{ .operand = .{ .index = o.index, .modifier = o.modifier } },
    };
    const abis = try a.alloc([]const u8, x.clobber_abis.len);
    for (x.clobber_abis, abis) |s, *to| to.* = queue.q.text(s);

    var o: asmr.Output = .{ .a = a };
    const frame = maker.make(&o, target, .{
        .template = template,
        .operands = operands,
        .abis = abis,
        .noreturn_ = x.options.noreturn,
        .exit = if (labels) (try slot(queue, out.?, @intCast((try code.records_api.lookup(&queue.records, out.?)).fields.len - 1))).offset else null,
    }) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        // The text says which instruction or operand the assembler does not know.
        queue.out.fault = try std.fmt.allocPrint(queue.a, "GapAssembly {s}{s}{s}", .{ @errorName(err), if (o.fault.len == 0) "" else ": ", o.fault });
        return error.GapAssembly;
    };

    const refs = try queue.a.alloc(ssa.Machine.Ref, o.refs.items.len);
    for (o.refs.items, refs) |ref, *to| {
        const s = symbols.items[ref.symbol];
        to.* = .{
            .at = ref.at,
            .register = if (ref.kind == .address) ref.kind.address else 0,
            .kind = switch (s) {
                .function => |id| if (ref.kind == .call) .{ .call = id } else .{ .function = id },
                .data => |home| if (ref.kind == .call) return error.GapAssemblySymbol else if (home.global) .{ .global = home.offset } else .{ .rodata = home.offset },
                // Only an address of another image's function has a place in its table.
                .external => |id| if (ref.kind == .call or target == .sysv or target == .win64) return error.GapExternalAssemblySymbol else .{ .external = id },
            },
        };
    }

    // The call.
    var params: [3]ty.Arg = undefined;
    var given: [2]g.Operand = undefined;
    var n: usize = 0;
    if (in) |t| {
        const range: g.Range = .{ .start = std.math.cast(u32, r.operands.items.len) orelse return error.TooManyOperands, .len = @intCast(inputs.len) };
        try r.operands.appendSlice(a, inputs);
        const p = try r.temporary(block, t, .{ .aggregate = .{ .kind = .tuple, .fields = range } });
        try pointer(r, block, p, t, &params, &given, &n);
    }
    if (out) |t| try pointer(r, block, c.dest, t, &params, &given, &n);
    const output: T = if (result == T.never) T.never else T.unit;
    params[n] = .of(.ty, output);
    const sig = try ts.make(.{ .sig = .{ .tys = try ts.list(params[0 .. n + 1]), .flags = .{}, .abi = .empty } });
    const key = try function(queue, o.bytes.items, refs, frame, sig, depth);
    const at = std.math.cast(u32, r.operands.items.len) orelse return error.TooManyOperands;
    try r.operands.appendSlice(a, given[0..n]);
    const call_ = &block.terminator.call;
    call_.callee = .{ .constant = .{ .ty = key, .value = .zero_sized } };
    call_.args = .{ .start = at, .len = @intCast(n) };
    if (out != null) call_.dest = try r.temporary(block, .unit, null);
}

fn pointer(r: *Rewrite, block: *g.BlockInfo, p: g.Place, t: T, params: []ty.Arg, given: []g.Operand, n: *usize) !void {
    const to = try r.ts.make(.{ .ptr = .{ .ty = t, .mutability = .mut } });
    params[n.*] = .of(.ty, to);
    given[n.*] = .{ .copy = try r.temporary(block, to, .{ .raw_ref = .{ .mutability = .mut, .place = p } }) };
    n.* += 1;
}

fn slot(queue: anytype, tuple: T, index: u32) !maker.Slot {
    const rec = try code.records_api.lookup(&queue.records, tuple);
    return .{
        .offset = std.math.cast(u32, rec.info.offsets[index]) orelse return error.GapAssembly,
        .size = std.math.cast(u8, (try queue.layout.get(rec.fields[index])).size) orelse return error.GapAssembly,
    };
}

fn digits(a: std.mem.Allocator, ts: ty.Types, t: T, bits: u128) ![]const u8 {
    if (ts.tag(t) != .prim) return error.GapAssemblyConstant;
    return switch (ts.get(t).prim) {
        .i8 => std.fmt.allocPrint(a, "{d}", .{@as(i8, @bitCast(@as(u8, @truncate(bits))))}),
        .i16 => std.fmt.allocPrint(a, "{d}", .{@as(i16, @bitCast(@as(u16, @truncate(bits))))}),
        .i32 => std.fmt.allocPrint(a, "{d}", .{@as(i32, @bitCast(@as(u32, @truncate(bits))))}),
        .i64, .isize => std.fmt.allocPrint(a, "{d}", .{@as(i64, @bitCast(@as(u64, @truncate(bits))))}),
        .i128 => std.fmt.allocPrint(a, "{d}", .{@as(i128, @bitCast(bits))}),
        .u8, .u16, .u32, .u64, .u128, .usize => std.fmt.allocPrint(a, "{d}", .{bits}),
        else => error.GapAssemblyConstant,
    };
}

const Symbol = union(enum) {
    function: ssa.FnId,
    data: struct { offset: u32, global: bool },
    external: u32,
};

fn symbol(queue: anytype, d: ids.Def, depth: u32) !Symbol {
    if (queue.q.kind(d) == .static) {
        try queue.bind(d, depth);
        const image = queue.pool.image(queue.pool.statics.get(d) orelse return error.GapAssemblySymbol);
        if (image.external) |s| return .{ .external = s };
        const home = image.home orelse return error.GapAssemblySymbol;
        return .{ .data = .{ .offset = home.offset, .global = home.global } };
    }
    const key = try queue.ts.make(.{ .fn_def = .{ .def = d, .args = T.no_args } });
    try queue.demand(key, depth + 1);
    try queue.addressed(key, depth + 1);
    const instance = queue.ids.get(key) orelse return error.GapAssemblySymbol;
    return if (instance.symbol) |s| .{ .external = s } else .{ .function = try instance.pointer() };
}

/// The item that names the function with this code.
fn function(queue: anytype, bytes: []const u8, refs: []ssa.Machine.Ref, frame: u32, sig: T, depth: u32) !T {
    var name: ?[]const u8 = null;
    if (refs.len == 0) {
        name = try std.mem.concat(queue.a, u8, &.{ std.mem.asBytes(&sig), bytes });
        if (queue.assembled.get(name.?)) |known| return known;
    }
    const n = std.math.cast(u32, queue.jobs.items.len) orelse return error.TooManyInstances;
    // Item 0 of the crate past the last is the bounds check. The number of a job is unique too.
    const def = try ids.Def.init(@fromBackingInt(@intCast(queue.q.db.crates.len)), n + 1);
    const key = try queue.ts.make(.{ .fn_def = .{ .def = def, .args = T.no_args } });
    const m = try queue.a.create(ssa.Machine);
    m.* = .{ .code = try queue.a.dupe(u8, bytes), .refs = refs, .frame = frame };
    try queue.ids.put(queue.a, key, .{ .id = n, .signature = sig });
    try queue.jobs.append(queue.a, .{ .key = key, .depth = depth + 1, .machine = m, .c = false });
    queue.out.chain = @max(queue.out.chain, depth + 1);
    if (name) |s| try queue.assembled.put(queue.a, s, key);
    return key;
}

pub fn lower(a: std.mem.Allocator, ts: ty.Types, m: *const ssa.Machine, sig: T) !ssa.Function {
    const tys = ts.items(ts.get(sig).sig.tys);
    var b = try ssa.SsaBuilder.init(a, "", (&[_]ssa.IrType{ .ptr, .ptr })[0 .. tys.len - 1], .void);
    defer b.deinit();
    var f = try b.finish();
    f.machine = m;
    f.attrs.inlining = .never;
    return f;
}
