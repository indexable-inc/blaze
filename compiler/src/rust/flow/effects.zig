//! Only real control flow counts, including unwinding and coroutine cancellation.
const std = @import("std");
const g = @import("graph.zig");
const ty = @import("../types/ty.zig");

pub fn global(op: g.Operand) bool {
    return op == .constant and op.constant.value == .static;
}

pub fn globals(b: *const g.Body, r: g.Range) bool {
    for (b.operands[r.start..][0..r.len]) |op| if (global(op)) return true;
    return false;
}

/// Whether an operand is the address of memory that the program may write to. A static that nobody can write to is a
/// constant: the tables of `char::is_whitespace`.
fn changing(sink: anytype, op: g.Operand) error{OutOfMemory}!bool {
    if (!global(op)) return false;
    if (comptime @TypeOf(sink) == @TypeOf(null)) return true;
    return !try all(sink, try sink.unwritten(op.constant.value.static) orelse return true, .still);
}

fn anyChanging(sink: anytype, b: *const g.Body, r: g.Range) error{OutOfMemory}!bool {
    for (b.operands[r.start..][0..r.len]) |op| if (try changing(sink, op)) return true;
    return false;
}

/// A cast of pointers must preserve read-only access. It may keep the same pointee,
/// go between plain values or erase the pointee to compare addresses.
/// A transparent, packed or SIMD struct holding one field shows what that field does, even for an unaligned read.
/// Cells are reached by others: `UnsafeCell::get` makes a writer from a reader.
/// New bits for a value that holds no address lead nowhere: `AtomicBool::new` makes its cell from a `bool`.
fn harmless(sink: anytype, b: *const g.Body, c: @FieldType(g.Rvalue, "cast")) error{OutOfMemory}!bool {
    const value = try sink.whole(g.operandType(sink.ts(), b.locals, b.projections, c.value) catch return false) orelse
        return false;
    return try shows(sink, value, try sink.whole(c.ty) orelse return false);
}

pub fn shows(sink: anytype, value: ty.Ty, made: ty.Ty) error{OutOfMemory}!bool {
    const ts = sink.ts();
    const from = pointee(sink, value) orelse return try addressless(sink, value) and try addressless(sink, made);
    const to = pointee(sink, made) orelse return false;
    if (to.writes and !from.writes) return false;
    const a = unwrapped(sink, from.ty);
    const b = unwrapped(sink, to.ty);
    if (element(ts, a) == element(ts, b)) return true;
    const reading = !from.writes and !to.writes;
    // A *const () reads no bytes. Keep () out of plain so the reverse cast still requires state.
    if (reading and to.ty == ty.Ty.unit and ts.tag(value) == .ptr and ts.tag(made) == .ptr) return true;
    return try plain(sink, a, reading) and try plain(sink, b, reading);
}

/// What a pointer shows. `NonNull<T>` has the bytes and the rights of `*mut T`; no other wrapper says what it holds.
fn pointee(sink: anytype, t: ty.Ty) ?struct { ty: ty.Ty, writes: bool } {
    const ts = sink.ts();
    return switch (ts.get(ts.bare(t))) {
        inline .ref, .ptr => |p| .{ .ty = p.ty, .writes = p.mutability == .mut },
        .adt => |x| if (sink.isNonNull(x.def)) .{ .ty = ts.items(x.args)[0].term(), .writes = true } else null,
        else => null,
    };
}

fn addressless(sink: anytype, whole: ty.Ty) error{OutOfMemory}!bool {
    return all(sink, whole, .addressless);
}

const types_max = 512;

/// Whether no value of the type holds a pointer, a reference or a function (`addressless`), or whether nothing can be
/// written through a shared reference to one, however deep (`still`). False where nobody can say.
fn all(sink: anytype, whole: ty.Ty, comptime what: enum { addressless, still }) error{OutOfMemory}!bool {
    const ts = sink.ts();
    const a = sink.scratch();
    var seen: @import("../map.zig").Map(ty.Ty, void) = .empty;
    var open: std.ArrayList(ty.Ty) = .empty;
    try open.append(a, whole);
    while (open.pop()) |t| {
        if ((try seen.getOrPut(a, t)).found_existing) continue;
        if (seen.count() > types_max) return false;
        switch (ts.get(t)) {
            .prim, .arbitrary_int => {},
            .pattern => |x| try open.append(a, x.ty),
            inline .array, .slice => |x| try open.append(a, x.elem),
            .tuple => |x| for (ts.items(x.elems)) |e| try open.append(a, e.term()),
            .adt => |x| if (what == .still and sink.isCell(x.def) or !try sink.fields(t, &open)) return false,
            .ref => |x| if (what == .still and x.mutability == .not) try open.append(a, x.ty) else return false,
            else => return false,
        }
    }
    return true;
}

fn unwrapped(sink: anytype, t: ty.Ty) ty.Ty {
    const ts = sink.ts();
    var x = t;
    while (ts.tag(x) == .adt and sink.isWrapper(ts.get(x).adt.def)) x = ts.items(ts.get(x).adt.args)[0].term();
    return x;
}

fn element(ts: ty.Types, t: ty.Ty) ty.Ty {
    return switch (ts.get(t)) {
        inline .slice, .array => |x| x.elem,
        else => t,
    };
}

/// A borrowed view must lead only to plain data. A cell can have the
/// same layout as its field and still permit writes through a shared view.
fn plain(sink: anytype, t: ty.Ty, reading: bool) error{OutOfMemory}!bool {
    const ts = sink.ts();
    var x = t;
    var inside: std.ArrayList(ty.Ty) = .empty;
    for (0..types_max) |_| switch (ts.get(x)) {
        .prim => return true,
        inline .slice, .array => |s| x = s.elem,
        .adt => |adt| {
            if (!reading or sink.isCell(adt.def) or !try sink.showsField(adt.def)) return false;
            inside.clearRetainingCapacity();
            if (!try sink.fields(x, &inside) or inside.items.len != 1) return false;
            x = inside.items[0];
        },
        else => return false,
    };
    return false;
}

pub fn state(sink: anytype, b: *const g.Body, st: g.Statement) !bool {
    return switch (st) {
        .assign => |x| switch (x.value) {
            .thread_local => true,
            .use => |op| try changing(sink, op),
            .cast => |c| try changing(sink, c.value) or switch (c.kind) {
                .with_exposed_provenance => true,
                .transmute, .ptr_to_ptr => if (comptime @TypeOf(sink) == @TypeOf(null))
                    true
                else
                    !try harmless(sink, b, c),
                .unsize => if (comptime @TypeOf(sink) == @TypeOf(null)) true else try sink.rebuilds(c.ty),
                else => false,
            },
            inline .binary, .checked, .unchecked => |v| try changing(sink, v.lhs) or try changing(sink, v.rhs),
            inline .repeat, .unary => |v| try changing(sink, v.value),
            .aggregate => |v| try anyChanging(sink, b, v.fields),
            .ref, .raw_ref, .discriminant, .size_of, .align_of, .runtime_check => false,
        },
        .assume => |op| try changing(sink, op),
        .copy_nonoverlapping => true,
        .set_discriminant, .storage_live, .storage_dead, .fake_read, .ascribe, .mention => false,
    };
}

pub const Filter = @import("../map.zig").Map(@import("../body/hir.zig").Origin, void);

/// Memory that the compiler filled can hold functions. Nobody else makes them.
fn constant(sink: anytype, op: g.Operand) !void {
    if (op == .constant) try sink.constant(op.constant);
}

/// Whether a value made from bits can be a function that nobody made: `to` has a pointer to one or a `dyn`, and `from`
/// has none, not even behind a pointer. An address of a place is none, since who filled the place made what is there.
pub fn conjures(ts: ty.Types, from: ty.Ty, to: ty.Ty) bool {
    return hides(ts, to, false) and !hides(ts, from, true);
}

fn hides(ts: ty.Types, t: ty.Ty, places: bool) bool {
    return switch (ts.get(t)) {
        .fn_ptr, .dynamic => true,
        inline .ref, .ptr => |x| if (places) hides(ts, x.ty, places) else ts.tag(x.ty) == .dynamic,
        inline .array, .slice => |x| hides(ts, x.elem, places),
        .tuple => |x| for (ts.items(x.elems)) |e| {
            if (hides(ts, e.term(), places)) break true;
        } else false,
        .adt => |x| for (ts.items(x.args)) |e| {
            if (e.sort == .ty and hides(ts, e.term(), places)) break true;
        } else false,
        else => false,
    };
}

/// Gives the only way on, where constants decide it. The other ways are in the graph for the optimizer to drop.
fn visit(b: *const g.Body, id: usize, sink: anytype, filter: ?Filter) !?g.Block {
    const block = b.blocks[id];
    const r = block.statements;
    // Stored flow retains terminator origins only. An unattributed state access
    // may belong to the selected part, so it must prevent reordering.
    for (b.statements[r.start..][0..r.len], r.start..) |st, i| {
        if (filter) |f| if (b.statement_origins.len != 0 and !f.contains(b.statement_origins[i])) continue;
        if (try state(sink, b, st)) sink.seed(.state);
        if (st == .assign) {
            if (st.assign.value == .cast) try sink.cast(b, st.assign.value.cast);
            switch (st.assign.value) {
                .use => |op| try constant(sink, op),
                inline .repeat, .cast, .unary => |v| try constant(sink, v.value),
                inline .binary, .checked, .unchecked => |v| for ([_]g.Operand{ v.lhs, v.rhs }) |op|
                    try constant(sink, op),
                .aggregate => |v| for (b.operands[v.fields.start..][0..v.fields.len]) |op| try constant(sink, op),
                .ref, .raw_ref, .thread_local, .discriminant, .size_of, .align_of, .runtime_check => {},
            }
        }
    }
    const on: ?g.Block = switch (block.terminator) {
        .assert => |c| if (try sink.holds(b, id, c)) c.target else null,
        .switch_int => |sw| try sink.taken(b, id, sw),
        else => null,
    };
    if (filter) |f| if (!f.contains(block.origin)) return on;
    switch (block.terminator) {
        inline .call, .tail_call => |c| {
            if (try anyChanging(sink, b, c.args)) sink.seed(.state);
            for (b.operands[c.args.start..][0..c.args.len]) |op| try constant(sink, op);
            try constant(sink, c.callee);
            try sink.invoke(b, c);
        },
        .assert => |c| {
            if (try changing(sink, c.cond)) sink.seed(.state);
            if (on == null) {
                sink.seed(.panic);
                try sink.asserted(id, c.message);
            }
        },
        .yield => |y| {
            if (try changing(sink, y.value)) sink.seed(.state);
            try constant(sink, y.value);
            sink.seed(.@"suspend");
        },
        .switch_int => |sw| if (try changing(sink, sw.value)) sink.seed(.state),
        .drop => |d| try sink.drop(b, d),
        .goto, .return_, .unwind_resume, .unwind_terminate, .unreachable_, .canceled, .false_edge, .false_unwind => {},
    }
    return on;
}

fn cleanup(u: g.Unwind) ?g.Block {
    return if (u == .cleanup) u.cleanup else null;
}

fn successor(b: *const g.Body, t: g.Terminator, i: usize) ?g.Block {
    return switch (t) {
        .goto => |dest| if (i == 0) dest else null,
        inline .false_edge, .false_unwind => |x| if (i == 0) x.real else null,
        .switch_int => |x| if (i < x.targets.len)
            b.targets[x.targets.start + i].block
        else if (i == x.targets.len)
            x.otherwise
        else
            null,
        .call => |c| if (i == 0 and c.target != null)
            c.target
        else if (i == @intFromBool(c.target != null))
            cleanup(c.unwind)
        else
            null,
        inline .assert, .drop => |x| switch (i) {
            0 => x.target,
            1 => cleanup(x.unwind),
            else => null,
        },
        .yield => |y| switch (i) {
            0 => y.resume_at,
            1 => y.on_drop,
            else => null,
        },
        .return_, .unwind_resume, .unwind_terminate, .unreachable_, .canceled, .tail_call => null,
    };
}

pub fn scan(a: std.mem.Allocator, b: *const g.Body, sink: anytype) !void {
    return scanFiltered(a, b, sink, null);
}

/// Keep reachability through the entire body, counting only effects in the selected expression.
pub fn scanFiltered(a: std.mem.Allocator, b: *const g.Body, sink: anytype, filter: ?Filter) !void {
    const Color = enum { unseen, active, done };
    const Frame = struct { block: g.Block, edge: usize = 0, on: ?g.Block = null };
    const color = try a.alloc(Color, b.blocks.len);
    @memset(color, .unseen);
    const stack = try a.alloc(Frame, b.blocks.len);
    stack[0] = .{ .block = .entry };
    var depth: usize = 1;
    while (depth != 0) {
        const top = &stack[depth - 1];
        const id = @backingInt(top.block);
        const info = b.blocks[id];
        if (top.edge == 0) {
            color[id] = .active;
            top.on = try visit(b, id, sink, filter);
        }
        const dest = (if (top.on) |on|
            if (top.edge == 0) on else null
        else
            successor(b, info.terminator, top.edge)) orelse {
            color[id] = .done;
            depth -= 1;
            continue;
        };
        top.edge += 1;
        switch (color[@backingInt(dest)]) {
            .unseen => {
                stack[depth] = .{ .block = dest };
                depth += 1;
            },
            .active => {
                if (filter) |f| {
                    if (!f.contains(info.origin) and !f.contains(b.blocks[@backingInt(dest)].origin)) continue;
                }
                sink.seed(.diverge);
                sink.seed(.unbounded);
            },
            .done => {},
        }
    }
}
