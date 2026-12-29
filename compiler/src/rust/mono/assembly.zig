//! A block of inline assembly in an instance: its registers are chosen, its text is encoded, and the call
//! that stands for it becomes one of a function of the module. That function takes a pointer to the
//! inputs and one to the outputs, each only if there are any.
//! The text of a naked function or of `global_asm!` is code as it stands, in the convention of its caller.
const std = @import("std");
const dense = @import("../../store/dense.zig");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const ids = @import("../ids.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const code = @import("../code/lower.zig");
const constants = @import("../code/constants.zig");
const Sections = @import("sections.zig").Sections;
const asmr = @import("../../codegen/assembler.zig");
const maker = @import("../../codegen/inline_asm.zig");
const Rewrite = @import("intrinsics.zig").Rewrite;
const T = ty.Ty;
const fmt = std.fmt;
const math = std.math;
const Allocator = std.mem.Allocator;
const ArrayList = std.ArrayList;
const Item = @FieldType(@FieldType(g.Constant, "value"), "item");

/// The blocks without symbols, by their code and signature.
pub const Known = std.StringHashMapUnmanaged(T);

pub fn call(queue: anytype, r: *Rewrite, index: usize, args: ty.List, depth: u32) !void {
    const block = &r.blocks[index];
    const c = block.terminator.call;
    if (c.callee != .constant or c.callee.constant.value != .assembly) return;
    try r.start();
    const x = r.b.asms[c.callee.constant.value.assembly];
    const a = r.a;
    const target = queue.out.target orelse return error.GapAssemblyTarget;
    if (x.options.att_syntax and target != .sysv and target != .win64) return error.GapAttSyntax;
    // The function made here has no unwind table.
    if (x.options.may_unwind and queue.panic != .abort) return error.GapUnwindingAssembly;

    const inputs = try a.dupe(g.Operand, try code.range(g.Operand, r.operands.items, c.args));
    const in = try tuple(queue, r, inputs);
    const result = try r.typeOf(.{ .copy = c.dest });
    const out: ?T = if (result == T.unit or result == T.never) null else result;

    var labels = false;
    for (x.operands) |op| labels = labels or op == .label;
    var text: Block = .{
        .a = a,
        .o = .{ .a = a, .underscore = underscored(target) },
        .template = undefined,
        .operands = undefined,
    };
    try text.read(queue, x, args, in, out);
    const abis = try a.alloc([]const u8, x.clobber_abis.len);
    for (x.clobber_abis, abis) |s, *to| to.* = queue.q.text(s);

    const made = maker.make(&text.o, target, .{
        .template = text.template,
        .operands = text.operands,
        .abis = abis,
        .noreturn_ = x.options.noreturn,
        .att = x.options.att_syntax,
        .exit = if (labels)
            (try slot(
                queue,
                out.?,
                @intCast((try code.records_api.lookup(&queue.records, out.?)).fields.len - 1),
            )).offset
        else
            null,
    }) catch |err| return refuse(queue, &text.o, err);
    const refs = try text.refs(queue, text.o.refs.items, depth);
    const machine: ssa.Machine = .{
        .code = text.o.bytes.items,
        .alignment = text.o.alignment(0, text.o.here()) catch |err| return refuse(queue, &text.o, err),
        .refs = refs,
        .frame = made.frame,
        .text = made.text,
        .touches = if (x.declaredPure()) .declared_pure else .unknown,
    };
    try invoke(queue, r, block, machine, inputs, in, out, depth);
}

/// What the text of a block alone says: its code, and whether that names a function or a static.
pub const Text = struct { code: []const u8, names: bool };

/// The text of a block in a definition, where nobody knows how large the operands are. Null where it needs a value or
/// a target that nobody knows here.
pub fn open(a: Allocator, q: anytype, ts: ty.Types, target: ssa.convention.Target, x: *const g.Asm) !?Text {
    const operands = try a.alloc(maker.Operand, x.operands.len);
    for (x.operands, operands, 0..) |op, *to, i| to.* = switch (op) {
        .reg => |v| .{ .reg = .{
            .name = q.text(v.reg.name),
            .explicit = v.reg.explicit,
            .written = v.written,
            .late = v.late,
        } },
        .const_ => |k| .{ .text = try number(a, q, ts, k) orelse return null },
        .sym => .{ .symbol = @intCast(i) },
        .label => |n| .{ .label = n },
    };
    var o: asmr.Output = .{ .a = a, .underscore = underscored(target), .symbols = @intCast(operands.len) };
    const made = maker.make(&o, target, .{
        .template = try template(a, q, x),
        .operands = operands,
        .noreturn_ = x.options.noreturn,
        .att = x.options.att_syntax,
        .exit = if (for (x.operands) |op| (if (op == .label) break true) else false) 0 else null,
    }) catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else null;
    return .{ .code = o.bytes.items[made.text[0]..made.text[1]], .names = o.refs.items.len != 0 };
}

/// The digits of a `const` operand that names no parameter. Null for any other, which only an instance knows.
fn number(a: Allocator, q: anytype, ts: ty.Types, k: @FieldType(g.Asm.Operand, "const_")) !?[]const u8 {
    if (k == .term) return null;
    const answer = @import("../types/solve/constant.zig").written(q, k.item.def) catch |err|
        return if (err == error.OutOfMemory) error.OutOfMemory else null;
    if (answer != .value or ts.tag(answer.value) != .ct_int) return null;
    const value: g.Constant = .{ .ty = ts.get(answer.value).ct_int.ty, .value = .{ .term = answer.value } };
    return try digits(a, ts, value.ty, try code.constants.bits(ts, null, value));
}

fn template(a: Allocator, q: anytype, x: *const g.Asm) ![]maker.Piece {
    const pieces = try a.alloc(maker.Piece, x.template.len);
    for (x.template, pieces) |part, *to| to.* = switch (part) {
        .text => |s| .{ .text = q.text(s) },
        .operand => |o| .{ .operand = .{ .index = o.index, .modifier = o.modifier } },
    };
    return pieces;
}

/// The type of the inputs that a function made here reads, or null if there are none.
pub fn tuple(queue: anytype, r: *Rewrite, inputs: []const g.Operand) !?T {
    if (inputs.len == 0) return null;
    const list = try r.a.alloc(ty.Arg, inputs.len);
    for (inputs, list) |op, *f| f.* = .of(.ty, try r.typeOf(op));
    return try queue.represent(try queue.ts.make(.{ .tuple = .{ .elems = try queue.ts.list(list) } }), T.no_args);
}

/// The call that ends `block` becomes one of a function with this code. `in` is the `tuple` of the inputs,
/// and `out` the type of the result, or null if there is none.
pub fn invoke(
    queue: anytype,
    r: *Rewrite,
    block: *g.BlockInfo,
    machine: ssa.Machine,
    inputs: []const g.Operand,
    in: ?T,
    out: ?T,
    depth: u32,
) !void {
    const ts = queue.ts;
    const a = r.a;
    const c = block.terminator.call;
    const result = try r.typeOf(.{ .copy = c.dest });
    var params: [3]ty.Arg = undefined;
    var given: [2]g.Operand = undefined;
    var n: usize = 0;
    if (in) |t| {
        const range: g.Range = .{
            .start = math.cast(u32, r.operands.items.len) orelse return error.TooManyOperands,
            .len = @intCast(inputs.len),
        };
        try r.operands.appendSlice(a, inputs);
        const p = try r.temporary(block, t, .{ .aggregate = .{ .kind = .tuple, .fields = range } });
        try pointer(r, block, p, t, &params, &given, &n);
    }
    if (out) |t| try pointer(r, block, c.dest, t, &params, &given, &n);
    const output: T = if (result == T.never) T.never else T.unit;
    params[n] = .of(.ty, output);
    const sig: ty.FnShape = .{ .term = try ts.list(params[0 .. n + 1]) };
    const key = try function(queue, machine, sig, depth);
    const at = math.cast(u32, r.operands.items.len) orelse return error.TooManyOperands;
    try r.operands.appendSlice(a, given[0..n]);
    const call_ = &block.terminator.call;
    call_.callee = .{ .constant = .{ .ty = key, .value = .zero_sized } };
    call_.args = .{ .start = at, .len = @intCast(n) };
    if (out != null) call_.dest = try r.temporary(block, .unit, null);
}

/// Whether the system that the code is for writes `_f` for the `f` of the source.
pub fn underscored(target: ssa.convention.Target) bool {
    return if (target == ssa.convention.host) @import("builtin").os.tag.isDarwin() else target == .apple_arm64;
}

/// What the text of a block names, found in the instance.
pub const Block = struct {
    a: Allocator,
    o: asmr.Output,
    symbols: ArrayList(Symbol) = .empty,
    template: []maker.Piece,
    operands: []maker.Operand,

    /// `args`: of the instance that the block is in. `in` and `out`: the tuples of its inputs and outputs.
    fn read(b: *Block, queue: anytype, x: g.Asm, args: ty.List, in: ?T, out: ?T) !void {
        const ts = queue.ts;
        b.operands = try b.a.alloc(maker.Operand, x.operands.len);
        for (x.operands, b.operands) |op, *to| to.* = switch (op) {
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
                break :blk .{ .text = try digits(b.a, ts, value.ty, try code.constants.bits(ts, &queue.pool, value)) };
            },
            .sym => |d| blk: {
                try b.symbols.append(b.a, .{ .item = d });
                break :blk .{ .symbol = @intCast(b.symbols.items.len - 1) };
            },
            .label => |n| .{ .label = n },
        };
        b.o.symbols = @intCast(b.symbols.items.len);
        b.template = try template(b.a, queue.q, &x);
    }

    fn refs(b: *Block, queue: anytype, list: []const asmr.Ref, depth: u32) ![]ssa.Machine.Ref {
        const target = queue.out.target.?;
        const result = try queue.a.alloc(ssa.Machine.Ref, list.len);
        for (list, result) |ref, *to| {
            const s: Symbol = if (ref.symbol < b.symbols.items.len)
                try symbol(queue, b.symbols.items[ref.symbol].item, depth)
            else outside: {
                const name = b.o.outside.items[ref.symbol - b.o.symbols];
                break :outside try provided(queue, name, depth) orelse {
                    queue.out.fault = try fmt.allocPrint(queue.a, "GapExternalAssemblySymbol {s}", .{name});
                    return error.GapExternalAssemblySymbol;
                };
            };
            to.* = .{
                .at = ref.at,
                .register = if (ref.kind == .address) ref.kind.address else 0,
                .kind = switch (s) {
                    .item => unreachable,
                    .function => |id| if (ref.kind == .call) .{ .call = id } else .{ .function = id },
                    .data => |home| if (ref.kind == .call)
                        return error.GapAssemblySymbol
                    else if (home.global)
                        .{ .global = home.offset }
                    else
                        .{ .rodata = home.offset },
                    // Only an address of another image's function has a place in its table.
                    .external => |id| if (ref.kind == .call or target == .sysv or target == .win64)
                        return error.GapExternalAssemblySymbol
                    else
                        .{ .external = id },
                },
            };
        }
        return result;
    }
};

/// The text says which instruction or operand the assembler does not know.
pub fn refuse(queue: anytype, o: *const asmr.Output, err: anyerror) anyerror {
    if (err == error.OutOfMemory) return error.OutOfMemory;
    queue.out.fault = try fmt.allocPrint(queue.a, "GapAssembly {s}{s}{s}", .{
        @errorName(err),
        if (o.fault.len == 0) "" else ": ",
        o.fault,
    });
    return error.GapAssembly;
}

/// The code of a naked function: its text.
pub fn naked(queue: anytype, body: *const g.Head, args: ty.List, depth: u32) !*ssa.Machine {
    // The rules of the body leave one block.
    if (body.asms.len != 1) return error.InvalidAsm;
    var b = try plain(queue, queue.a, body.asms[0], args, false);
    const m = try queue.a.create(ssa.Machine);
    m.* = .{
        .code = b.o.bytes.items,
        .alignment = b.o.alignment(0, b.o.here()) catch |err| return refuse(queue, &b.o, err),
        .refs = try b.refs(queue, b.o.refs.items, depth),
        .cfi = try sliceCfi(queue.a, b.o.cfi.items, 0, b.o.here()),
        .frame = 0,
    };
    return m;
}

fn sliceCfi(a: Allocator, list: []const asmr.Cfi, start: u32, end: u32) ![]const ssa.Machine.Cfi {
    var out: ArrayList(ssa.Machine.Cfi) = .empty;
    for (list) |proc| {
        if (proc.start >= start and proc.end <= end and proc.end > proc.start) {
            try out.append(a, .{
                .start = proc.start - start,
                .end = proc.end - start,
                .simple = proc.simple,
                .cfa = proc.cfa,
            });
        }
    }
    return out.items;
}

fn plain(queue: anytype, a: Allocator, x: g.Asm, args: ty.List, global: bool) !Block {
    const target = queue.out.target orelse return error.GapAssemblyTarget;
    if (x.options.att_syntax and target != .sysv and target != .win64) return error.GapAttSyntax;
    var b: Block = .{
        .a = a,
        .o = .{ .a = a, .underscore = underscored(target) },
        .template = undefined,
        .operands = undefined,
    };
    if (global) b.o.global = .empty;
    try b.read(queue, x, args, null, null);
    maker.assembleText(&b.o, target, .{
        .template = b.template,
        .operands = b.operands,
        .att = x.options.att_syntax,
    }) catch |err| return refuse(queue, &b.o, err);
    return b;
}

/// The memory of what a module's text puts in a section, which `Sections` keeps as it keeps a static.
pub fn piece(queue: anytype, b: *const Block, x: *const asmr.Output.Data, depth: u32) !constants.ImageId {
    const links = try queue.a.alloc(constants.Image.Link, x.refs.len);
    for (x.refs, links) |ref, *to| {
        const d = b.symbols.items[ref.symbol].item;
        to.* = .{ .offset = ref.at, .target = if (queue.q.kind(d) == .static) blk: {
            try queue.bind(d, depth);
            break :blk queue.pool.statics.get(d) orelse return error.GapAssemblySymbol;
        } else try queue.pool.code(try queue.ts.make(.{ .fn_def = .{ .def = d, .args = T.no_args } })) };
    }
    return queue.pool.holding(x.bytes, x.alignment, links);
}

/// The functions that `global_asm!` defines in every crate of the program. One that nothing names is left out.
pub const Globals = struct {
    const Home = struct { block: u32, part: u32 };
    blocks: ArrayList(struct { def: ids.Def, block: Block }) = .empty,
    names: std.StringHashMapUnmanaged(Home) = .empty,
    made: std.AutoHashMapUnmanaged(Home, ssa.FnId) = .empty,

    /// Reads the text of one item. No linker sees it, so anything but functions is refused.
    pub fn add(self: *Globals, queue: anytype, d: ids.Def) !void {
        const body = &(try queue.graph(.{ .def = d, .args = T.no_args })).body.head;
        if (body.asms.len != 1) return error.InvalidAsm;
        const b = try plain(queue, queue.a, body.asms[0], T.no_args, true);
        // A symbol that nothing defines is null then. Code here never asks for one, except for the ends of a section.
        for (b.o.weak.items) |name| {
            if (!Sections.bounds(queue.q.db.crates.inReuseKey()[d.crate], name)) {
                queue.out.fault = try fmt.allocPrint(queue.a, "GapAssembly .weak {s}", .{name});
                return error.GapAssembly;
            }
        }
        const n: u32 = @intCast(self.blocks.items.len);
        try self.blocks.append(queue.a, .{ .def = d, .block = b });
        for (b.o.parts.items, 0..) |part, i| {
            for (part.names.items) |name| {
                const slot_ = try self.names.getOrPut(queue.a, name);
                if (slot_.found_existing or try queue.dispatch.routine(queue, name) != null) {
                    return duplicate(queue, name);
                }
                slot_.value_ptr.* = .{ .block = n, .part = @intCast(i) };
            }
        }
    }

    fn duplicate(queue: anytype, name: []const u8) anyerror {
        queue.out.fault = try fmt.allocPrint(queue.a, "DuplicateAssemblySymbol {s}", .{name});
        return error.DuplicateAssemblySymbol;
    }

    pub fn demand(self: *Globals, queue: anytype, name: []const u8, depth: u32) anyerror!?ssa.FnId {
        const home = self.names.get(@import("dispatch.zig").normalize(queue.out.target, name)) orelse return null;
        if (self.made.get(home)) |id| return id;
        const b = &self.blocks.items[home.block].block;
        const part = b.o.parts.items[home.part];
        const sig: ty.FnShape = .{ .term = try queue.ts.list(&.{.of(.ty, .unit)}) };
        const m = try queue.a.create(ssa.Machine);
        m.* = .{
            .code = b.o.bytes.items[part.start..part.end],
            .alignment = part.alignment,
            .refs = &.{},
            .cfi = try sliceCfi(queue.a, b.o.cfi.items, part.start, part.end),
            .frame = 0,
        };
        const key = try register(queue, m, sig, depth);
        const id = queue.ids.get(key).?.id;
        // Its functions can name each other.
        try self.made.put(queue.a, home, id);
        var list: ArrayList(asmr.Ref) = .empty;
        for (b.o.refs.items) |ref| {
            if (ref.at >= part.start and ref.at < part.end) {
                try list.append(queue.a, .{ .at = ref.at - part.start, .symbol = ref.symbol, .kind = ref.kind });
            }
        }
        m.refs = try b.refs(queue, list.items, depth + 1);
        return id;
    }
};

fn pointer(r: *Rewrite, block: *g.BlockInfo, p: g.Place, t: T, params: []ty.Arg, given: []g.Operand, n: *usize) !void {
    const to = try r.ts.make(.{ .ptr = .{ .ty = t, .mutability = .mut } });
    params[n.*] = .of(.ty, to);
    given[n.*] = .{ .copy = try r.temporary(block, to, .{ .raw_ref = .{ .mutability = .mut, .place = p } }) };
    n.* += 1;
}

pub fn slot(queue: anytype, all: T, index: u32) !maker.Slot {
    const rec = try code.records_api.lookup(&queue.records, all);
    return .{
        .offset = math.cast(u32, rec.info.offsets[index]) orelse return error.GapAssembly,
        .size = math.cast(u8, (try queue.layout.get(rec.fields[index])).size) orelse return error.GapAssembly,
    };
}

fn digits(a: Allocator, ts: ty.Types, t: T, bits: u128) ![]const u8 {
    if (ts.tag(t) != .prim) return error.GapAssemblyConstant;
    return switch (ts.get(t).prim) {
        .i8 => fmt.allocPrint(a, "{d}", .{@as(i8, @bitCast(@as(u8, @truncate(bits))))}),
        .i16 => fmt.allocPrint(a, "{d}", .{@as(i16, @bitCast(@as(u16, @truncate(bits))))}),
        .i32 => fmt.allocPrint(a, "{d}", .{@as(i32, @bitCast(@as(u32, @truncate(bits))))}),
        .i64, .isize => fmt.allocPrint(a, "{d}", .{@as(i64, @bitCast(@as(u64, @truncate(bits))))}),
        .i128 => fmt.allocPrint(a, "{d}", .{@as(i128, @bitCast(bits))}),
        .u8, .u16, .u32, .u64, .u128, .usize => fmt.allocPrint(a, "{d}", .{bits}),
        else => error.GapAssemblyConstant,
    };
}

const Symbol = union(enum) {
    /// Not looked up yet.
    item: ids.Def,
    function: ssa.FnId,
    data: struct { offset: u32, global: bool },
    external: u32,
};

/// What the program itself defines under a name that a linker would see.
pub fn provided(queue: anytype, name: []const u8, depth: u32) !?Symbol {
    if (try queue.globals.demand(queue, name, depth)) |id| return .{ .function = id };
    return try symbol(queue, try queue.dispatch.routine(queue, name) orelse return null, depth);
}

fn symbol(queue: anytype, d: ids.Def, depth: u32) !Symbol {
    if (queue.q.kind(d) == .static) {
        try queue.bind(d, depth);
        const image = queue.pool.image(queue.pool.statics.get(d) orelse return error.GapAssemblySymbol);
        if (queue.pool.abroad(image)) |s| return .{ .external = s.symbol };
        const home = try image.placement();
        return .{ .data = .{ .offset = home.offset, .global = home.global } };
    }
    const key = try queue.ts.make(.{ .fn_def = .{ .def = d, .args = T.no_args } });
    try queue.demand(key, depth + 1);
    try queue.addressed(key, depth + 1);
    const instance = queue.ids.get(key) orelse return error.GapAssemblySymbol;
    return if (instance.symbol()) |s| .{ .external = s } else .{ .function = try instance.pointer() };
}

/// The item that names the function with this code.
pub fn function(queue: anytype, machine: ssa.Machine, sig: ty.FnShape, depth: u32) !T {
    var name: ?[]const u8 = null;
    if (machine.refs.len == 0 and machine.cfi.len == 0) {
        name = try std.mem.concat(
            queue.a,
            u8,
            &.{
                dense.one(&sig),            dense.one(&machine.alignment),
                dense.one(&machine.vendor), dense.one(&machine.touches),
                dense.one(&machine.text),   &.{@intFromBool(machine.one != null)},
                machine.code,
            },
        );
        if (queue.assembled.get(name.?)) |known| {
            if (queue.asks) |asks| try asks.add(.{ .machine = known });
            return known;
        }
    }
    const m = try queue.a.create(ssa.Machine);
    m.* = machine;
    m.code = try queue.a.dupe(u8, machine.code);
    if (machine.cfi.len != 0) {
        const cfi = try queue.a.alloc(ssa.Machine.Cfi, machine.cfi.len);
        for (machine.cfi, cfi) |proc, *to| {
            to.* = .{
                .start = proc.start,
                .end = proc.end,
                .simple = proc.simple,
                .cfa = try queue.a.dupe(u8, proc.cfa),
            };
        }
        m.cfi = cfi;
    }
    const key = try register(queue, m, sig, depth);
    if (name) |s| try queue.assembled.put(queue.a, s, key);
    if (queue.asks) |asks| try asks.add(.{ .machine = key });
    return key;
}

pub fn register(queue: anytype, m: *const ssa.Machine, sig: ty.FnShape, depth: u32) !T {
    return registerMade(queue, .{ .machine = m }, sig, depth);
}

/// A new job for code that no item stands for.
pub fn registerMade(queue: anytype, made: @import("mod.zig").Job.Made, sig: ty.FnShape, depth: u32) !T {
    const n = math.cast(u32, queue.jobs.items.len) orelse return error.TooManyInstances;
    // Item 0 is the bounds check. The number of a job is unique too.
    const def = try ids.Def.init(.made, n + 1);
    const key = try queue.ts.make(.{ .fn_def = .{ .def = def, .args = T.no_args } });
    try queue.ids.put(queue.a, key, .{ .id = n, .signature = sig });
    try queue.append(.{ .key = key, .depth = depth + 1, .made = try queue.ownOf(made) });
    return key;
}

/// A function that does the one instruction on values, which every caller takes into its own body.
fn operation(a: Allocator, x: ssa.Machine.One) !ssa.Function {
    const Home = @import("../code/places.zig").Home;
    var b = try ssa.SsaBuilder.init(a, "", &.{ .ptr, .ptr }, .void);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const from = try b.param(0);
    const to = try b.param(1);
    if (x.out.size == 32 and x.count == 2 and x.in[0].size == 32 and x.in[1].size == 32) {
        var args256: [4]ssa.ValueId = undefined;
        for (x.in[0..2], 0..) |part, j| {
            args256[2 * j] = try b.load128(.u8x16, from, part.offset);
            args256[2 * j + 1] = try b.load128(.u8x16, from, part.offset + 16);
        }
        var lo_code = x.code;
        lo_code.onto = false;
        var hi_code = x.code;
        hi_code.onto = true;
        const v_lo = try b.encoded(lo_code, .u8x16, &args256);
        const v_hi = try b.encoded(hi_code, .u8x16, &args256);
        try b.store128(to, v_lo, x.out.offset);
        try b.store128(to, v_hi, x.out.offset + 16);
        try b.ret(null);
        var f = try b.finish();
        f.attrs.inlining = .always;
        return f;
    }
    var all: [ssa.Encoded.most]ssa.ValueId = undefined;
    for (x.in[0..x.count], all[0..x.count]) |part, *v| {
        const home: Home = .{ .base = from, .offset = part.offset, .size = part.size };
        // An operand of less than a register is in its low end. The instruction does not look at the rest.
        v.* = if (part.size == 16)
            try b.load128(.u8x16, from, part.offset)
        else if (x.words)
            try home.load(&b)
        else
            try b.v128(.vsplat64, try home.load(&b), ssa.NONE);
    }
    const v = try @import("vendor.zig").instruction(&b, x, all[0..x.count]);
    if (x.out.size == 16) try b.store128(to, v, x.out.offset) else {
        const home: Home = .{ .base = to, .offset = x.out.offset, .size = x.out.size };
        try home.store(&b, if (x.words) v else try b.v128(.vword0, v, ssa.NONE));
    }
    try b.ret(null);
    var f = try b.finish();
    f.attrs.inlining = .always;
    return f;
}

/// `sig` is null where only the text knows it.
pub fn lower(a: Allocator, ts: ty.Types, m: *const ssa.Machine, sig: ?ty.FnShape) !ssa.Function {
    const count = if (sig) |s| s.items(ts).len - 1 else 0;
    if (m.one) |x| return operation(a, x);
    var b = try ssa.SsaBuilder.init(a, "", (&[_]ssa.IrType{ .ptr, .ptr })[0..count], .void);
    defer b.deinit();
    var f = try b.finish();
    f.machine = m;
    f.attrs.inlining = .never;
    return f;
}
