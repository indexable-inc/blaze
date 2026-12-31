//! Check effect rows against the generic function’s own code. The instance summary
//! also includes effects of calling or dropping values supplied by the caller.
const std = @import("std");
const code = @import("../../code/lower.zig");
const ends = @import("../../code/dispatch.zig");
const g = @import("../../flow/graph.zig");
const row = @import("../../effect.zig");
const graph = @import("graph.zig");
const symbols = @import("symbols.zig");
const items = @import("../../items/effects.zig");
const Certain = @import("certain.zig").Certain;
const choice = @import("chosen.zig");
const Def = @import("../../ids.zig").Def;
const ty = @import("../../types/ty.zig");
const dispatch = @import("../dispatch.zig");
const ssa = @import("../../../ir/ssa/mod.zig");
const Machine = ssa.Machine;
const Target = ssa.convention.Target;
const processor = @import("../../../codegen/x86_64/processor.zig");
const ArrayList = std.ArrayList;
const Sink = struct {
    q: @FieldType(Certain, "q"),
    a: std.mem.Allocator,
    ids: *const code.calls.Instances,
    intrinsics: *const code.calls.intrinsics.Table,
    types: ty.Types,
    drops: *const ends.Table,
    non_null: ?Def,
    wrappers: [2]?Def,
    pool: *const code.constants.Pool,
    vtables: *const @import("../../code/virtual.zig").Registry,
    edges: ArrayList(u32) = .empty,
    // Taking an address constrains its target without making it a call edge.
    pure: ArrayList(u32) = .empty,
    jobs: u32,
    bits: row.Row = 0,
    /// Whether to list what `body` makes pointers and objects of. A record has it in its needs.
    hands: bool = true,
    records: *const code.records_api.Table,
    /// The functions behind the assertions of the body at hand.
    hooks: ?*const ends.Assertions = null,
    /// What the body at hand passes to its calls, which begin at edge `first`, and what is taken as given to it.
    first: usize = 0,
    passes: ArrayList(choice.Pass) = .empty,
    values: ?choice.Body = null,
    chosen: choice.Chosen = .none,
    asked: u8 = 0,

    fn of(queue: anytype) Sink {
        return .{
            .q = queue.q,
            .a = queue.scratch,
            .ids = &queue.ids,
            .intrinsics = &queue.dispatch.intrinsics,
            .types = queue.ts,
            .drops = &queue.drops,
            .non_null = queue.q.lang(.non_null),
            .wrappers = .{ queue.q.lang(.maybe_uninit), queue.q.lang(.manually_drop) },
            .pool = &queue.pool,
            .vtables = &queue.dispatch.vtables,
            .records = &queue.records,
            .jobs = @intCast(queue.jobs.items.len),
        };
    }

    fn body(self: *Sink, queue: anytype, i: usize) !choice.Function {
        const work = queue.workOf(i);
        const job_key = queue.jobs.items[i].key;
        const f = self.types.get(job_key).fn_def;
        if (!f.def.isMade() and queue.made.contains(job_key) and queue.q.kind(f.def) == .fn_) {
            if (try @import("../intrinsics.zig").find(queue.q, f.def)) |rule| {
                // F and unused words need not have jobs. Keep their effects even on a record hit.
                if (rule == .code_run) self.bits |= try @import("reach.zig").instanceRow(queue, f.def, f.args);
            }
        }
        self.hooks = work.assertions;
        self.values = .{ .a = self.a, .ts = self.types, .body = work.body.? };
        self.first = self.edges.items.len;
        self.chosen = .none;
        self.asked = 0;
        self.passes = .empty;
        const before = self.bits;
        try flow.scan(self.a, work.body.?, self);
        const passes = self.passes.items;
        if (self.asked == 0) return .{ .passes = passes };
        // Once more for each value that a caller can choose.
        const edges = self.edges;
        const pure = self.pure;
        const bits = self.bits;
        const calls = edges.items[self.first..];
        defer {
            self.edges = edges;
            self.pure = pure;
            self.bits = bits;
        }
        self.first = 0;
        var list: ArrayList(choice.Way) = .empty;
        var ways = try self.values.?.ways(self.q, self.asked) orelse return .{ .passes = passes };
        while (ways.next()) |chosen| {
            self.chosen = chosen;
            self.edges = .empty;
            self.pure = .empty;
            self.passes = .empty;
            self.bits = before;
            try flow.scan(self.a, work.body.?, self);
            if (self.bits == bits and std.mem.eql(u32, self.edges.items, calls)) continue;
            try list.append(self.a, .{
                .chosen = chosen,
                .calls = self.edges.items,
                .passes = self.passes.items,
                .effects = self.bits,
            });
        }
        return .{ .passes = passes, .ways = list.items };
    }

    fn certain(self: *const Sink, b: *const g.Body) Certain {
        return .{ .q = self.q, .ts = self.types, .body = b };
    }

    pub fn holds(self: *const Sink, b: *const g.Body, n: usize, x: @FieldType(g.Terminator, "assert")) !bool {
        return self.certain(b).holds(n, x);
    }

    pub fn taken(self: *Sink, b: *const g.Body, n: usize, x: @FieldType(g.Terminator, "switch_int")) !?g.Block {
        return try self.certain(b).taken(n, x) orelse self.values.?.taken(self.q, n, x, self.chosen, &self.asked);
    }

    pub fn ts(self: *const Sink) ty.Types {
        return self.types;
    }

    /// The code of an instance has the parts already.
    pub fn rebuilds(_: *const Sink, _: ty.Ty) !bool {
        return false;
    }

    pub fn isNonNull(self: *const Sink, d: Def) bool {
        return self.non_null == d;
    }

    pub fn isWrapper(self: *const Sink, d: Def) bool {
        return self.wrappers[0] == d or self.wrappers[1] == d;
    }

    pub fn showsField(self: *const Sink, d: Def) error{OutOfMemory}!bool {
        return singleView(self.q, d);
    }

    pub fn isCell(self: *const Sink, d: Def) bool {
        return self.q.langOf(d) == .unsafe_cell;
    }

    pub fn unwritten(self: *const Sink, d: Def) error{OutOfMemory}!?ty.Ty {
        return unwrittenStatic(self.q, d);
    }

    pub fn scratch(self: *const Sink) std.mem.Allocator {
        return self.a;
    }

    /// Adds the types of the fields of a struct, union or enum. False where it has no layout.
    pub fn fields(self: *const Sink, t: ty.Ty, out: *ArrayList(ty.Ty)) error{OutOfMemory}!bool {
        const record = self.records.get(t) orelse return false;
        if (record.refused != null) return false;
        try out.appendSlice(self.a, record.fields);
        if (record.enumeration) |e| for (e.variants) |types| try out.appendSlice(self.a, types);
        return true;
    }

    pub fn whole(_: *const Sink, t: ty.Ty) error{OutOfMemory}!?ty.Ty {
        return t;
    }

    pub fn seed(self: *Sink, e: row.Effect) void {
        self.bits |= row.bit(e);
    }

    pub fn unknown(self: *Sink) void {
        self.bits = row.all;
    }

    pub fn asserted(self: *Sink, n: usize, _: @FieldType(@FieldType(g.Terminator, "assert"), "message")) !void {
        const hooks = self.hooks orelse return error.GapAssertInstance;
        const key = hooks.get(@fromBackingInt(@as(u32, @intCast(n)))) orelse return error.GapAssertInstance;
        const target = self.ids.get(key) orelse return error.GapAssertInstance;
        try self.edges.append(self.a, if (target.symbol() != null) self.jobs + target.id else target.id);
    }

    pub fn drop(self: *Sink, b: *const g.Body, d: @FieldType(g.Terminator, "drop")) !void {
        switch (try ends.resolve(self.drops, try g.placeType(self.types, b.locals, b.projections, d.place), d)) {
            .trivial => {},
            .item => |t| try self.call(.{ .constant = .{ .ty = t, .value = .zero_sized } }),
        }
    }

    fn purePointer(self: *Sink, t: ty.Ty) bool {
        return self.types.tag(t) == .fn_ptr and self.types.field(self.types.field(t, .fn_ptr, .sig), .sig, .flags).pure;
    }

    /// Whoever makes a pointer or an object answers for all that a call through it can do.
    pub fn cast(self: *Sink, b: *const g.Body, c: @FieldType(g.Rvalue, "cast")) !void {
        switch (c.kind) {
            .reify_fn, .unsize, .transmute => {},
            else => return,
        }
        const from = try g.operandType(self.types, b.locals, b.projections, c.value);
        switch (c.kind) {
            .reify_fn => {
                if (self.purePointer(c.ty)) try self.requirePure(from);
                if (self.hands) try self.hand(from);
            },
            .unsize => if (self.hands) {
                const places = @import("../../code/places.zig");
                const ends_ = try code.records_api.unsized(
                    self.types,
                    self.records,
                    try places.pointee(self.types, from),
                    try places.pointee(self.types, c.ty),
                );
                if (self.types.tag(ends_.to) == .dynamic and self.types.tag(ends_.from) != .dynamic) {
                    try self.object(.{ .source = ends_.from, .interface = ends_.to });
                }
            },
            // Bits that were no function before: nobody made this one.
            .transmute => if (flow.conjures(self.types, from, c.ty)) self.unknown(),
            else => unreachable,
        }
    }

    fn hand(self: *Sink, key: ty.Ty) !void {
        const target = self.ids.get(key) orelse return self.unknown();
        try self.edges.append(self.a, if (target.symbol() != null) self.jobs + target.id else target.id);
    }

    fn object(self: *Sink, key: @import("../../code/virtual.zig").Key) !void {
        const table = self.vtables.tables.get(key) orelse return self.unknown();
        for (table.entries) |entry| try self.hand(entry);
    }

    pub fn constant(self: *Sink, k: g.Constant) !void {
        if (!self.hands) return;
        switch (k.value) {
            .static => |d| if (self.pool.statics.get(d)) |id| try self.memory(id),
            .item, .term => if (try code.constants.find(self.pool, k)) |found| try self.memory(found.image),
            .zero_sized, .bytes, .assembly => {},
        }
    }

    /// The functions that an image leads to.
    fn memory(self: *Sink, root: code.constants.ImageId) !void {
        if (self.pool.image(root).pointers.len == 0 and self.pool.image(root).is == .data) return;
        var seen: std.array_hash_map.Auto(code.constants.ImageId, void) = .empty;
        try seen.put(self.a, root, {});
        var i: usize = 0;
        while (i < seen.count()) : (i += 1) {
            const image = self.pool.image(seen.keys()[i]);
            if (image.function()) |key| {
                try self.hand(key);
            } else if (self.pool.view(image)) |view| {
                try self.object(view.table.key);
            } else for (image.pointers) |p| try seen.put(self.a, p.target, {});
        }
    }

    /// What the code of a record takes the address of.
    fn needs(self: *Sink, linked: anytype) !void {
        for (linked.code.?.needs, linked.numbers) |need, number| switch (need) {
            .address => try self.edges.append(self.a, number.number),
            .table => |t| try self.object(.{ .source = t.source, .interface = t.interface }),
            .static => |s| if (self.pool.statics.get(s.def)) |id| try self.memory(id),
            else => {},
        };
    }

    /// The vertex of what a record names.
    fn vertex(self: *const Sink, p: anytype) u32 {
        return if (p.foreign) self.jobs + p.number else p.number;
    }

    fn requirePure(self: *Sink, key: ty.Ty) !void {
        const target = self.ids.get(key) orelse return error.GapPureFunctionInstance;
        try self.pure.append(self.a, if (target.symbol() != null) self.jobs + target.id else target.id);
    }

    pub fn invoke(self: *Sink, b: *const g.Body, invocation: anytype) !void {
        const op = invocation.callee;
        if (self.purePointer(try g.operandType(self.types, b.locals, b.projections, op))) return;
        const n = self.edges.items.len;
        try self.call(if (self.named(b, op)) |key| .{ .constant = .{ .ty = key, .value = .zero_sized } } else op);
        if (self.edges.items.len != n) {
            try self.values.?.passes(self.q, invocation.args, @intCast(n - self.first), &self.passes);
        }
    }

    /// The function behind a pointer that is a constant: `(const { pick::<T>() })(x)`, as `core` sorts. Null where the
    /// pointer may come from elsewhere.
    fn named(self: *const Sink, b: *const g.Body, callee: g.Operand) ?ty.Ty {
        var op = callee;
        // Each step goes to the only assignment of a local. The bound ends a circle, which no value starts.
        for (0..8) |_| {
            const place = switch (op) {
                inline .copy, .move => |p| p,
                .constant => |k| {
                    if (k.value != .item) return null;
                    const value = self.pool.items.get(k.value.item) orelse return null;
                    const link = self.pool.image(value.image).link(0) orelse return null;
                    const key = self.pool.image(link).function() orelse return null;
                    // A record names these by their table.
                    return if (self.vtables.methods.contains(key)) null else key;
                },
            };
            if (place.path.len != 0) return null;
            op = only(b, place.local) orelse return null;
        }
        return null;
    }

    /// What `local` always holds: its only assignment, where nothing else can write to it.
    fn only(b: *const g.Body, local: g.Local) ?g.Operand {
        const n = @backingInt(local);
        if (n != 0 and n <= b.args) return null;
        var found: ?g.Operand = null;
        for (b.statements) |st| switch (st) {
            .assign => |x| {
                switch (x.value) {
                    inline .ref, .raw_ref => |r| if (r.place.local == local) return null,
                    else => {},
                }
                if (x.place.local != local) continue;
                if (found != null or x.place.path.len != 0 or x.value != .use) return null;
                found = x.value.use;
            },
            else => {},
        };
        for (b.blocks) |block| switch (block.terminator) {
            .call => |c| if (c.dest.local == local) return null,
            .yield => |y| if (y.resume_arg.local == local) return null,
            else => {},
        };
        return found;
    }

    pub fn call(self: *Sink, op: g.Operand) !void {
        if (op != .constant) return self.seed(.given);
        if (self.vtables.methods.contains(op.constant.ty)) return self.seed(.given);
        if (self.intrinsics.native(op.constant.ty)) |intrinsic| return switch (intrinsic) {
            .simple => |simple| switch (simple) {
                .rotate_left,
                .rotate_right,
                .caller_location,
                .pointer_distance,
                .pointer_equal,
                .raw_equal,
                .square_root,
                .value_size,
                .value_alignment,
                .vtable_size,
                .vtable_alignment,
                => {},
                .volatile_load,
                .volatile_store,
                .unaligned_volatile_load,
                .unaligned_volatile_store,
                => self.seed(.state),
                .catch_panic => self.seed(.given),
                .va_arg => {},
                .widen_add_pairs, .byte_sign_mask => error.GapIntrinsicAbi,
            },
            .vector => {},
            .atomic, .transfer, .barrier => self.seed(.state),
            .heap, .float, .reflection => unreachable,
        };
        const target = self.ids.get(op.constant.ty) orelse return self.unknown();
        try self.edges.append(self.a, if (target.symbol() != null) self.jobs + target.id else target.id);
    }
};

/// Keep the wrapper when markers make the field carrying the bytes ambiguous.
/// A SIMD vector exposes one array. Its padding adds no address or interior mutability.
/// The read still needs the usual checks on size and alignment.
pub fn singleView(q: anytype, d: Def) error{OutOfMemory}!bool {
    const info = q.adt(d) catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else false;
    return info.kind == .struct_ and (info.repr.transparent or info.repr.pack != null or info.repr.simd) and
        info.variants.len == 1 and info.variants[0].fields.len == 1;
}

/// The type of a static whose value is known here and that is not `mut`. What is in it may still have a cell.
pub fn unwrittenStatic(q: anytype, d: Def) error{OutOfMemory}!?ty.Ty {
    const node = q.node(d);
    const has = @import("../../items/data.zig").hasAttribute;
    if (node != .item_static or
        node.item_static.flags.is_mut or
        node.item_static.value == .none or
        has(q, d, .linkage))
    {
        return null;
    }
    return q.typeOf(d) catch |err| if (err == error.OutOfMemory) error.OutOfMemory else null;
}

pub fn allocator(q: anytype, d: Def) bool {
    const attrs = q.asked(d);
    return attrs.contains(.rustc_allocator) or
        attrs.contains(.rustc_reallocator) or
        attrs.contains(.rustc_allocator_zeroed);
}

/// What machine code does. `unchecked`: nothing, as its author says.
pub const Does = union(enum) { row: row.Row, unchecked, unknown };

fn does(target: ?Target, machine: *const Machine) Does {
    return switch (machine.touches) {
        .registers => .{ .row = 0 },
        .state => .{ .row = row.bit(.state) },
        .storage => .{ .row = row.bit(.state) | row.bit(.alloc) },
        // What the compiler puts around the text only moves the operands.
        .unknown, .declared_pure => textDoes(target, .{
            .code = machine.code[machine.text[0]..machine.text[1]],
            .names = machine.refs.len != 0,
        }, machine.touches == .declared_pure),
    };
}

/// What a block of assembly does. Its code comes before the word of its author. What the processor says of itself is
/// not in the arguments, but it is no io. A function that the text names has effects of its own.
pub fn textDoes(target: ?Target, text: @import("../assembly.zig").Text, declared_pure: bool) Does {
    if (text.names) return .unknown;
    if (target == .sysv or target == .win64) if (processor.reads(text.code)) |what| return .{ .row = switch (what) {
        .registers => 0,
        .processor => row.bit(.state),
    } };
    return if (declared_pure) .unchecked else .unknown;
}

/// What the declaration of a function says, the same for each of its instances.
const Declaration = struct { allowed: row.Row, trusted: row.Row, seeds: row.Row = 0 };

pub fn declaration(q: anytype, d: Def, foreign: bool) !Declaration {
    // A function of the C library behind an intrinsic, such as `memcmp` for `compare_bytes`, has no row of its own.
    if (foreign) if (try @import("../intrinsics.zig").find(q, d)) |rule| if (rule == .symbol)
        if (symbols.of(rule.symbol)) |known| return .{ .allowed = symbolRow(known), .trusted = 0 };
    const contract = try items.contract(q, d, foreign);
    var out: Declaration = .{ .allowed = contract.allowed, .trusted = contract.trusted };
    const has = @import("../../items/data.zig").hasAttribute;
    const panics = has(q, d, .panic_handler) or if (q.langOf(d)) |lang| switch (lang) {
        .panic,
        .panic_fmt,
        .panic_nounwind,
        .panic_bounds_check,
        .panic_misaligned_pointer_dereference,
        .panic_null_pointer_dereference,
        .panic_const_add_overflow,
        .panic_const_sub_overflow,
        .panic_const_mul_overflow,
        .panic_const_div_overflow,
        .panic_const_rem_overflow,
        .panic_const_neg_overflow,
        .panic_const_shr_overflow,
        .panic_const_shl_overflow,
        .panic_const_div_by_zero,
        .panic_const_rem_by_zero,
        .panic_const_async_fn_resumed,
        .panic_const_async_fn_resumed_panic,
        .panic_const_gen_fn_none_panic,
        .panic_cannot_unwind,
        .panic_in_cleanup,
        .panic_impl,
        .begin_panic,
        => true,
        else => false,
    } else false;
    // To run out of memory ends the program, and the row said that it allocates.
    const allocates = allocator(q, d) or
        (has(q, d, .rustc_std_internal_symbol) and std.mem.eql(u8, q.text(q.name(d)), "__rust_alloc_error_handler"));
    if (panics) out.seeds |= row.bit(.panic);
    if (allocates) out.seeds |= row.bit(.alloc);
    // Without a row of its own, a function of the C library does what is known of its name, as `reach.zig` has it, and
    // what its declaration says: the handler for no memory ends the program, and counts as an allocation.
    if (foreign and q.node(d) == .item_fn and q.node(d).item_fn.effects.start == q.node(d).item_fn.effects.end) {
        const name = dispatch.normalizeFor(dispatch.crateUnderscored(q, d), try dispatch.linkName(q, d));
        if (symbols.of(name)) |known| {
            out.allowed &= symbolRow(known) | out.seeds;
        }
    }
    // What a panic does on its way, such as printing under a lock, and how an allocator works are not the caller's
    // business. `caps` sees both.
    if (panics or allocates or has(q, d, .rustc_deallocator)) out.trusted |= ~out.seeds;
    // `Arguments` keeps the text it was given behind a `NonNull`, which could write. Nobody else sees that field, and
    // the functions of the type itself only read it. What an impl of a trait does, such as to print, still counts.
    if (!foreign and q.kind(d) == .assoc_fn) {
        if (q.parent(d)) |impl| {
            if (q.kind(impl) == .impl and q.node(impl).item_impl.trait == .none) {
                const named = q.types.get(try q.typeOf(impl));
                if (named == .adt and q.langOf(named.adt.def) == .format_arguments) out.trusted |= row.bit(.state);
            }
        }
    }
    return out;
}

/// What the prepared body of job `i` calls and does by itself. An edge past the jobs is a foreign function.
pub fn own(
    queue: anytype,
    i: usize,
    pure_constants: []const ty.Ty,
) !struct { edges: []const u32, pure: []const u32, bits: row.Row, function: choice.Function } {
    var sink = Sink.of(queue);
    sink.hands = false;
    const function = try sink.body(queue, i);
    for (pure_constants) |key| try sink.requirePure(key);
    return .{ .edges = sink.edges.items, .pure = sink.pure.items, .bits = sink.bits, .function = function };
}

fn symbolRow(known: symbols.Known) row.Row {
    const said = @import("reach.zig").Signature.from(
        .{ .yes = known.yes.bits.mask, .perhaps = known.perhaps.bits.mask },
        0,
    );
    return if (said.unknown) row.all else said.bits;
}

/// The step from a call of a value to its code. No source names it, so a path leaves it out.
const step = "<call>";

/// What a message calls the function `d`. A closure goes by the function that has it.
pub fn label(queue: anytype, d: Def) ![]const u8 {
    const q = queue.q;
    if (d.isMade()) return "<bounds>";
    if (q.langOf(d) == .drop_glue) return "<drop>";
    if (q.kind(d) == .assoc_fn) {
        if (q.parent(d)) |p| {
            if (q.langOf(p)) |lang| if (lang == .@"fn" or lang == .fn_mut or lang == .fn_once) return step;
        }
    }
    if (q.kind(d) != .closure) return q.text(q.name(d));
    var owner = d;
    while (q.kind(owner) == .closure) owner = q.parent(owner) orelse return "<closure>";
    return std.fmt.allocPrint(queue.a, "<closure in {s}>", .{q.text(q.name(owner))});
}

fn follows(queue: anytype, msg: *ArrayList(u8), name: []const u8) !void {
    if (name.len != 0 and name.ptr != step.ptr) try msg.print(queue.a, " -> {s}", .{name});
}

/// What a call chose, after the name of the function: `load(Release)`.
fn values(queue: anytype, msg: *ArrayList(u8), pair: choice.Pair) !void {
    const q = queue.q;
    const ts = queue.ts;
    const f = ts.get(queue.jobs.items[pair.f].key).fn_def;
    const inputs = ts.items(ts.get((try q.signature(f.def)).sig).sig.tys);
    var first = true;
    for (pair.chosen.at, 0..) |value, i| {
        if (value != choice.Chosen.open and i + 1 < inputs.len) {
            const t = try @import("../../types/fold.zig").substErase(ts, inputs[i].term(), f.args);
            const name = if (t == ty.Ty.bool) (if (value == 0) "false" else "true") else if (ts.tag(t) == .adt) name: {
                const variants = (try q.adt(ts.get(t).adt.def)).variants;
                break :name if (value < variants.len) q.text(q.name(variants[value].def)) else continue;
            } else continue;
            try msg.print(queue.a, "{s}{s}", .{ if (first) "(" else ", ", name });
            first = false;
        }
    }
    if (!first) try msg.append(queue.a, ')');
}

/// The calls of the program with one vertex more for each function whose source is trusted and which calls what its
/// caller gave it. Trust is about the function's own code: that vertex has the calls of before, and the function has it
/// and what was given. Null where there is none.
const Split = struct {
    starts: []const usize,
    edges: []const u32,
    local: []row.Row,
    trusted: []row.Row,
    names: []const []const u8,
};

fn split(queue: anytype, defs: *Definitions, all_calls: choice.Graph) !?Split {
    const a = queue.scratch;
    const starts = all_calls.starts;
    const edges = all_calls.edges;
    const local = all_calls.local;
    const trusted = all_calls.trusted;
    const names = all_calls.names;
    const jobs = queue.jobs.items;
    var given: std.array_hash_map.Auto(u32, []const u32) = .empty;
    var all: ?[]const row.Row = null;
    const pairs = trusted.len - all_calls.pairs.len;
    for (trusted, 0..) |*mask, i| {
        if (mask.* == 0) continue;
        const job = if (i < pairs) i else all_calls.pairs[i - pairs].f;
        if (job >= jobs.len) continue;
        const f = queue.ts.get(jobs[job].key).fn_def;
        if (!try defs.open(f.def)) continue;
        // What a panic and an allocator do on their way counts for nobody.
        if ((try declaration(queue.q, f.def, false)).seeds != 0) continue;
        if (all == null) all = try graph.settle(row.Row, a, starts, edges, local, row.cycle);
        if (all.?[i] & mask.* == 0) continue;
        const targets = (try defs.givenTo(@intCast(job))).vertices orelse {
            mask.* = 0;
            continue;
        };
        if (targets.len != 0) try given.put(a, @intCast(i), targets);
    }
    if (given.count() == 0) return null;
    const n = local.len;
    const more = n + given.count();
    var to: Split = .{
        .starts = undefined,
        .edges = undefined,
        .local = try a.alloc(row.Row, more),
        .trusted = try a.alloc(row.Row, more),
        .names = undefined,
    };
    const to_starts = try a.alloc(usize, more + 1);
    const to_names = try a.alloc([]const u8, more);
    var to_edges: ArrayList(u32) = .empty;
    for (0..n) |i| {
        to_starts[i] = to_edges.items.len;
        to_names[i] = names[i];
        if (given.getIndex(@intCast(i))) |at| {
            try to_edges.append(a, @intCast(n + at));
            try to_edges.appendSlice(a, given.values()[at]);
            to.local[i] = 0;
            to.trusted[i] = 0;
        } else {
            try to_edges.appendSlice(a, edges[starts[i]..starts[i + 1]]);
            to.local[i] = local[i];
            to.trusted[i] = trusted[i];
        }
    }
    for (given.keys(), n..) |i, at| {
        to_starts[at] = to_edges.items.len;
        // The function before it on every path has the name.
        to_names[at] = "";
        try to_edges.appendSlice(a, edges[starts[i]..starts[i + 1]]);
        to.local[at] = local[i];
        to.trusted[at] = trusted[i];
    }
    to_starts[more] = to_edges.items.len;
    to.starts = to_starts;
    to.edges = to_edges.items;
    to.names = to_names;
    return to;
}

const Definitions = @import("own.zig").Definitions;
/// Nobody knows or has checked what runs.
pub const opaque_call: u16 = 1 << 15;
/// A pointer or an object ran. Whoever made it has what it can do.
pub const given_call: u16 = 1 << 14;
const flow = @import("../../flow/effects.zig");

fn externalCaps(queue: anytype, d: Def) !u16 {
    // Match Queue.demand: a compiler intrinsic can name a different C function.
    const name = try queue.dispatch.symbol(queue, d) orelse
        dispatch.normalize(queue.out.target, try dispatch.linkName(queue.q, d));
    const known = symbols.of(name) orelse return opaque_call;
    const mask = comptime symbols.Set.initMany(&symbols.capabilities).bits.mask;
    return (known.yes.bits.mask | known.perhaps.bits.mask) & mask;
}

/// Only program records survive an edit. The linker may pick different targets
/// for the same record, so compare their portable keys, never job numbers.
fn settle(queue: anytype, calls: Split) ![]row.Row {
    const a = queue.scratch;
    const kept = queue.out.kept orelse
        return graph.settleMasked(row.Row, a, calls.starts, calls.edges, calls.local, row.cycle, calls.trusted);
    const jobs = queue.jobs.items;
    const old = try a.alloc(?graph.Previous, calls.local.len);
    @memset(old, null);
    next: for (jobs, 0..) |job, i| {
        const slot = kept.summaries.getPtr(job.key) orelse continue;
        slot.* = null;
        const linked = queue.workOf(i).linked orelse continue;
        const code_record = linked.code orelse continue;
        const edges = calls.edges[calls.starts[i]..calls.starts[i + 1]];
        for (edges) |target| {
            if (target >= jobs.len or !kept.summaries.contains(jobs[target].key)) continue :next;
        }
        const keys = try kept.allocator.alloc(@TypeOf(job.key), edges.len);
        for (edges, keys) |target, *key| key.* = jobs[target].key;
        const local = calls.local[i];
        const trust = calls.trusted[i];
        if (code_record.summary) |prior| {
            if (prior.local == local and prior.trusted == trust and std.mem.eql(@TypeOf(job.key), prior.callees, keys))
                old[i] = prior.previous;
        }
        slot.* = .{ .callees = keys, .local = local, .trusted = trust, .previous = .{ .row = 0, .recursive = 0 } };
    }
    const rows = try graph.solve(row.Row, a, calls.starts, calls.edges, calls.local, row.cycle, calls.trusted, old);
    for (jobs, 0..) |job, i| {
        const slot = kept.summaries.getPtr(job.key) orelse continue;
        if (slot.*) |*summary| summary.previous = .{ .row = rows[i], .recursive = calls.local[i] & ~summary.local };
    }
    return rows;
}

pub fn check(queue: anytype) !void {
    const jobs = queue.jobs.items;
    const a = queue.scratch;
    // Foreign functions follow the jobs.
    const n = jobs.len + queue.foreign.items.len;
    const allowed = try a.alloc(row.Row, n);
    const trusted = try a.alloc(row.Row, n);
    @memset(trusted, 0);
    const local = try a.alloc(row.Row, n);
    const caps = if (queue.out.audit_caps) try a.alloc(u16, n) else null;
    const starts = try a.alloc(usize, n + 1);
    const names = try a.alloc([]const u8, n);
    const functions = try a.alloc(choice.Function, jobs.len);
    @memset(functions, .{});
    var sink = Sink.of(queue);
    var declarations: @import("../../map.zig").Map(Def, Declaration) = .empty;
    for (jobs, 0..) |job, i| {
        starts[i] = sink.edges.items.len;
        sink.bits = 0;
        const d = queue.ts.get(job.key).fn_def.def;
        const made = queue.howOf(job);
        // Its row is the word of somebody whom nobody checked.
        var unchecked = false;
        queue.out.at = d;
        if (made.bounds != null or
            made.machine != null or
            made.shim != null or
            (if (queue.workOf(i).linked) |l| l.code.?.made else queue.made.contains(job.key)))
        {
            names[i] = if (made.bounds != null)
                "<bounds>"
            else if (made.machine != null)
                "<assembly>"
            else if (made.shim != null)
                "<fn pointer>"
            else
                try label(queue, d);
            allowed[i] = row.all;
        } else {
            names[i] = queue.q.text(queue.q.name(d));
            const said = try declarations.getOrPut(a, d);
            if (!said.found_existing) said.value_ptr.* = try declaration(queue.q, d, made.external != null);
            allowed[i] = said.value_ptr.allowed;
            trusted[i] = said.value_ptr.trusted;
            sink.bits |= said.value_ptr.seeds;
        }
        if (made.forward) |to| {
            if (to) |target| {
                const instance = queue.ids.get(target).?;
                try sink.edges.append(a, if (instance.symbol() != null) sink.jobs + instance.id else instance.id);
            }
        } else if (made.machine) |machine| {
            switch (does(queue.out.target, machine)) {
                .row => |bits_| sink.bits |= bits_,
                .unchecked => unchecked = true,
                .unknown => sink.unknown(),
            }
        } else if (made.external != null) {
            sink.bits |= allowed[i];
        } else if (made.bounds) |target| {
            sink.seed(.panic);
            try sink.edges.append(a, target);
        } else if (made.shim) |target| {
            try sink.edges.append(a, target);
        } else if (queue.workOf(i).linked) |linked| {
            const seeds = sink.bits;
            sink.bits |= linked.code.?.effects;
            for (linked.code.?.pure) |need| {
                try sink.pure.append(a, sink.vertex(linked.numbers[need]));
            }
            for (linked.code.?.calls) |need| try sink.edges.append(a, sink.vertex(linked.numbers[need]));
            const calls = sink.edges.items.len;
            try sink.needs(linked);
            // What it takes the address of counts whatever the call chose.
            const ways = try a.dupe(choice.Way, linked.code.?.ways);
            for (ways) |*way| {
                const edges = try a.alloc(u32, way.calls.len + sink.edges.items.len - calls);
                for (edges[0..way.calls.len], way.calls) |*to, need| to.* = sink.vertex(linked.numbers[need]);
                @memcpy(edges[way.calls.len..], sink.edges.items[calls..]);
                way.calls = edges;
                way.effects |= seeds;
                if (sink.bits == row.all and linked.code.?.effects != row.all) way.effects = row.all;
            }
            functions[i] = .{ .passes = linked.code.?.passes, .ways = ways };
        } else functions[i] = try sink.body(queue, i);

        local[i] = sink.bits;
        if (caps) |bits| {
            // Sink.unknown writes row.all for what nobody made, also stored by own() in cached bodies.
            // An external declaration's allowed effects are no evidence of its authority.
            bits[i] = if (made.external != null)
                try externalCaps(queue, d)
            else if (sink.bits == row.all or unchecked)
                opaque_call
            else if (sink.bits & row.bit(.given) != 0)
                given_call
            else
                0;
        }
    }
    for (queue.foreign.items, jobs.len..) |d, i| {
        queue.out.at = d;
        starts[i] = sink.edges.items.len;
        names[i] = queue.q.text(queue.q.name(d));
        const said = try declaration(queue.q, d, true);
        allowed[i] = said.allowed;
        const given = if (queue.out.loads == null)
            null
        else
            @import("../module.zig").givenRow(dispatch.normalize(queue.out.target, try dispatch.linkName(queue.q, d)));
        local[i] = given orelse said.allowed;
        if (caps) |bits| bits[i] = try externalCaps(queue, d);
    }
    starts[n] = sink.edges.items.len;
    var images = queue.pool.pure.keyIterator();
    while (images.next()) |id| {
        const image = queue.pool.image(id.*);
        if (image.state == .placed) try sink.requirePure(image.function() orelse return error.GapPureFunctionInstance);
    }
    // The type of a pure pointer speaks of all that a call does.
    const pure = try a.alloc(bool, n);
    @memset(pure, false);
    for (sink.pure.items) |target| pure[target] = true;
    if (queue.out.loads != null) try @import("../module.zig").closed(queue, starts, sink.edges.items, names);
    const plain: choice.Graph = .{
        .starts = starts,
        .edges = sink.edges.items,
        .local = local,
        .trusted = trusted,
        .names = names,
    };
    const by_value = try choice.expand(a, plain, functions) orelse plain;
    var defs: Definitions = .init(queue, starts, sink.edges.items, &by_value);
    const calls: Split = try split(queue, &defs, by_value) orelse
        .{
            .starts = by_value.starts,
            .edges = by_value.edges,
            .local = by_value.local,
            .trusted = by_value.trusted,
            .names = by_value.names,
        };
    const rows = try settle(queue, calls);
    queue.out.effects = rows[0..jobs.len];
    if (caps) |bits| {
        const settled = try graph.settle(u16, a, starts, sink.edges.items, bits, 0);
        queue.out.capabilities = settled[0..jobs.len];
    }
    if (queue.out.audit_rows) try defs.audit(rows, trusted);
    // A generic function may go beyond its row through what it was given. Its definition says what it does by itself.
    const suspect = try a.alloc(bool, n);
    for (rows[0..n], allowed, pure, suspect, 0..) |actual, limit, whole, *to, i| {
        to.* = i < jobs.len and !whole and actual & ~limit != 0 and try defs.open(queue.ts.get(jobs[i].key).fn_def.def);
        if (to.*) try defs.add(queue.ts.get(jobs[i].key).fn_def.def);
    }
    if (defs.roots.count() != 0) try defs.settle(rows);
    for (rows[0..n], allowed, pure, suspect, 0..) |actual, limit, whole, generic, i| {
        const d = if (i < jobs.len) queue.ts.get(jobs[i].key).fn_def.def else queue.foreign.items[i - jobs.len];
        var forbidden = actual & (if (whole) row.all else ~limit) & (if (generic) defs.of(defs.whole, d) else row.all);
        if (forbidden == 0) continue;
        var seen = defs.whole;
        if (generic) {
            seen = try defs.instance(@intCast(i), rows);
            forbidden &= defs.of(seen, d);
            if (forbidden == 0) continue;
        }
        queue.out.at = d;
        const effect: row.Effect = @fromBackingInt(@intCast(@ctz(forbidden)));
        var msg: ArrayList(u8) = .empty;
        try msg.print(queue.a, "Forbidden effect {s} in {s}", .{ row.word(effect), names[i] });
        const path = if (generic) blk: {
            const way = try defs.witness(seen, d, row.bit(effect), calls, rows);
            for (way.defs[1..]) |x| try follows(queue, &msg, try label(queue, x));
            break :blk way.vertices;
        } else (try graph.witness(a, calls.starts, calls.edges, calls.local, rows, @intCast(i), row.bit(effect)))[1..];
        for (path) |x| {
            try follows(queue, &msg, calls.names[x]);
            if (x >= n and x - n < by_value.pairs.len) try values(queue, &msg, by_value.pairs[x - n]);
        }
        if (!whole and !d.isMade()) try items.describeLimit(queue.q, d, row.bit(effect), &msg, queue.a);
        queue.out.said.fault = msg.items;
        return error.EffectViolation;
    }
}
