//! Emit the input while IDs still name SSA objects. The only byte storage is
//! Module's. Gaps include alignment, runtime state and native object data.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const Explanation = @import("../ir/explain.zig").Explanation;
const Target = @import("executable.zig").Target;
const common = @import("common.zig");
const Span = Explanation.Span;
const A = std.mem.Allocator;
const W = std.Io.Writer;
const S = []const u8;
const Module = ssa.Module;
const mismatch = error.GlobalLayoutMismatch;
const ArrayList = std.ArrayList;
const math = std.math;
const mem = std.mem;

fn line(w: *W, value: anytype) !void {
    try std.json.Stringify.value(value, .{}, w);
    try w.writeByte('\n');
}

pub fn write(a: A, w: *W, ex: *const Explanation, m: *const Module, target: Target) !void {
    if (ex.entry >= m.functions.items.len) return error.InvalidEntry;
    try line(w, .{
        .version = 2,
        .revision = @import("sources").revision,
        .target = target.triple(),
        .rodata_size = m.rodata.items.len,
        .globals_size = m.globals.items.len,
        .rodata_alignment = m.rodata_alignment,
        .globals_alignment = m.globals_alignment,
        .threads = m.threads,
        .sections = m.sections.items,
    });
    const spans = try layout(a, m, ex.spans);
    const slots = try a.dupe(ssa.VtableEntry, m.vtable_entries.items);
    mem.sortUnstable(ssa.VtableEntry, slots, {}, struct {
        fn less(_: void, l: ssa.VtableEntry, r: ssa.VtableEntry) bool {
            return l.rodata_offset < r.rodata_offset;
        }
    }.less);
    try globals(a, w, m, spans, slots);
    const linked = m.extern_syms.items.len - m.definitions.items.len;
    const start: S = switch (target) {
        .aarch64_macos => "LC_MAIN",
        .aarch64_linux, .x86_64_linux => if (linked != 0)
            "__libc_start_main"
        else if (m.threads.offsets.len != 0)
            "tls_main_exit_group"
        else
            "main_exit_group",
        .x86_64_windows => "main_exit",
        .wasm32 => return error.GapExplainTarget,
    };
    try line(w, .{ .entry = ex.entry, .startup = start });
    try calls(a, w, m, spans, slots, target, ex.libraries);
}

fn layout(a: A, m: *const Module, input: []const Span) ![]const Span {
    const sorted = try a.dupe(Span, input);
    mem.sort(Span, sorted, {}, Span.less);
    var all: ArrayList(Span) = .empty;
    for ([_]bool{ false, true }) |global| {
        const tls = global and m.threads.offsets.len != 0;
        const len = if (global) m.globals.items.len else m.rodata.items.len;
        const end = if (tls)
            try math.add(u32, m.threads.at, m.threads.size)
        else
            math.cast(u32, len) orelse return mismatch;
        var pos: u32 = 0;
        for (sorted) |s| {
            if (s.global != global) continue;
            if (s.at > end or
                s.len > end - s.at or
                !Module.validGlobalAlignment(s.alignment) or
                s.at % s.alignment != 0)
            {
                return mismatch;
            }
            if (s.at < pos and s.len != 0) {
                // Interned literals can have many users but have one home.
                const prev = all.items[all.items.len - 1];
                if (prev.at != s.at or
                    prev.len != s.len or
                    prev.alignment != s.alignment or
                    prev.kind == .shared or
                    s.kind == .shared)
                {
                    return mismatch;
                }
                continue;
            }
            if (pos < s.at) try gap(a, &all, m, global, pos, s.at);
            try all.append(a, s);
            pos = @max(pos, s.at + s.len);
        }
        if (pos < end) try gap(a, &all, m, global, pos, end);
    }
    return all.items;
}

fn gap(a: A, all: *ArrayList(Span), m: *const Module, global: bool, from: u32, to: u32) !void {
    const tls = global and m.threads.offsets.len != 0;
    var at = from;
    for ([_]u32{ if (tls) m.threads.at else to, to }) |end| {
        if (end <= at or end > to) continue;
        const thread = tls and at >= m.threads.at;
        const alignment = if (global) m.globals_alignment else m.rodata_alignment;
        try all.append(a, .{
            .at = at,
            .len = end - at,
            .global = global,
            .alignment = if (at == 0) alignment else @min(alignment, at & (0 -% at)),
            .kind = if (thread) .thread else if (global) .shared else .data,
            .thread_writable = thread,
        });
        at = end;
    }
}

// Last start no higher than the address. A pointer may name the end.
fn owner(spans: []const Span, global: bool, at: u32) ?usize {
    const n = std.sort.partitionPoint(Span, spans, @as(struct { bool, u32 }, .{ global, at }), struct {
        fn before(key: struct { bool, u32 }, s: Span) bool {
            return if (key[0] != s.global) key[0] else s.at <= key[1];
        }
    }.before);
    if (n == 0) return null;
    const s = spans[n - 1];
    return if (s.global == global and at - s.at <= s.len) n - 1 else null;
}

const Relocation = struct {
    offset: u32,
    target: enum { function, global, import, absolute, thread, tls_index },
    id: u64,
    addend: i64 = 0,
    width: u32 = 8,
    kind: S = "pointer",

    fn less(_: void, l: Relocation, r: Relocation) bool {
        return l.offset < r.offset;
    }

    fn data(r: *Relocation, spans: []const Span, global: bool, at: u32) !void {
        const id = owner(spans, global, at) orelse return mismatch;
        r.target = .global;
        r.id = id;
        r.addend += at - spans[id].at;
    }
};

fn pointer(m: *const Module, spans: []const Span, s: Span, p: ssa.DataPointer) !Relocation {
    var r: Relocation = .{ .offset = p.at - s.at, .target = .function, .id = 0 };
    switch (p.target) {
        .function => |id| r.id = id,
        .external => |to| {
            r.target = .import;
            r.id = to.sym;
            r.addend = to.distance;
        },
        .global, .rodata => |at| {
            // Pool.finish folded the in-object displacement into the address.
            // Recover the base even for an end pointer beside the next static.
            const word = mem.readInt(u64, m.globals.items[p.at..][0..8], .little);
            const delta = if (p.tables.len != 0) at - p.tables.offset else math.cast(u32, word) orelse return mismatch;
            if (delta > at) return mismatch;
            r.addend = delta;
            try r.data(spans, p.target == .global, at - delta);
        },
    }
    return r;
}

fn nativeField(spans: []const Span, id: usize, field: ssa.Machine.Field) !Relocation {
    var r: Relocation = .{
        .offset = field.at,
        .width = field.width(),
        .kind = @tagName(field.kind),
        .target = .function,
        .id = id,
        .addend = field.addend,
    };
    switch (field.target) {
        .code => |at| r.addend += at,
        .global => |at| try r.data(spans, true, at),
        .symbol => |sym| {
            r.target = .import;
            r.id = sym;
        },
        .absolute => |addr| {
            r.target = .absolute;
            r.id = addr;
        },
        .thread => |t| {
            r.target = .thread;
            r.id = t.number;
            r.addend += t.offset;
        },
        .tls_index => {
            r.target = .tls_index;
            r.id = 0;
        },
    }
    return r;
}

fn globals(a: A, w: *W, m: *const Module, spans: []const Span, slots: []const ssa.VtableEntry) !void {
    var fields: ArrayList(Relocation) = .empty;
    for (m.functions.items, 0..) |f, id| {
        if (f.machine) |body| {
            for (body.fields) |field| {
                if (field.data) {
                    try fields.append(a, try nativeField(spans, id, field));
                }
            }
        }
    }
    mem.sortUnstable(Relocation, fields.items, {}, Relocation.less);
    var pending = fields.items;
    var pointers = m.data_pointers.items;
    var entries = slots;
    var relocs: ArrayList(Relocation) = .empty;
    for (spans, 0..) |s, i| {
        relocs.clearRetainingCapacity();
        const end = s.at + s.len;
        if (s.global) {
            while (pointers.len != 0 and pointers[0].at < end) : (pointers = pointers[1..]) {
                if (pointers[0].at < s.at or end - pointers[0].at < 8) return mismatch;
                try relocs.append(a, try pointer(m, spans, s, pointers[0]));
            }
            while (pending.len != 0 and pending[0].offset < end) : (pending = pending[1..]) {
                var r = pending[0];
                if (r.offset < s.at or end - r.offset < r.width) return mismatch;
                r.offset -= s.at;
                try relocs.append(a, r);
            }
            if (fields.items.len != 0) mem.sortUnstable(Relocation, relocs.items, {}, Relocation.less);
        } else {
            while (entries.len != 0 and entries[0].rodata_offset < end) : (entries = entries[1..]) {
                const slot = entries[0];
                if (slot.rodata_offset < s.at or end - slot.rodata_offset < 4) return mismatch;
                try relocs.append(a, .{
                    .offset = slot.rodata_offset - s.at,
                    .target = .function,
                    .id = slot.callee,
                    .width = 4,
                    .kind = "pc32",
                });
            }
        }
        const bytes = if (s.global) m.globals.items else m.rodata.items;
        const init = mem.trimEnd(u8, bytes[@min(s.at, bytes.len)..@min(end, bytes.len)], "\x00");
        const section: S = if (s.global) "globals" else "rodata";
        const name = if (s.def.len != 0) s.def else try std.fmt.allocPrint(a, "{s}.{d}", .{ section, s.at });
        try line(w, .{
            .global = i,
            .name = name,
            .section = section,
            .at = s.at,
            .bytes = try std.fmt.allocPrint(a, "{x}", .{init}),
            .zeros = s.len - init.len,
            .size = s.len,
            .alignment = s.alignment,
            .writable = s.kind == .shared or s.thread_writable,
            .tls = s.kind == .thread,
            .relocations = relocs.items,
        });
    }
    if (pointers.len != 0 or entries.len != 0 or pending.len != 0) return mismatch;
}

// Check the actual handoff to the linker, including the slots already
// resolved by code generation. Never publish evidence for different data.
pub fn check(a: A, m: *const Module, image: anytype) !void {
    if (!mem.eql(u8, m.globals.items, image.globals) or m.globals_alignment != image.globals_alignment or
        m.threads.at != image.threads.at or m.threads.size != image.threads.size or m.threads.alignment !=
        image.threads.alignment or
        !mem.eql(u32, m.threads.offsets, image.threads.offsets)) return mismatch;
    const base = if (@hasField(@TypeOf(image), "words")) image.code_words * 4 else image.code_len;
    const bytes = image.asBytes();
    const offsets = image.fn_byte_offsets.items;
    const literal = try a.dupe(u8, m.rodata.items);
    for (m.vtable_entries.items) |slot| {
        const delta = @as(i64, offsets[slot.callee]) - base - slot.rodata_offset;
        mem.writeInt(i32, literal[slot.rodata_offset..][0..4], @intCast(delta), .little);
    }
    if (base > bytes.len or literal.len > bytes.len - base or !mem.eql(u8, literal, bytes[base..][0..literal.len])) {
        return mismatch;
    }
    if (m.data_pointers.items.len != image.data_pointers.len) return mismatch;
    var syms: ArrayList([]u8) = .empty;
    for (m.extern_syms.items) |name| try syms.append(a, try a.dupe(u8, name));
    const settled = try common.Settled.init(a, m.definitions.items, &syms, offsets);
    if (syms.items.len != image.extern_syms.items.len) return mismatch;
    for (syms.items, image.extern_syms.items) |x, y| if (!mem.eql(u8, x, y)) return mismatch;
    for (m.data_pointers.items, image.data_pointers) |p, actual| {
        var expected = [1]common.DataPointer{.{ .at = p.at, .target = switch (p.target) {
            .global => |at| .{ .global = at },
            .function => |id| .{ .image = offsets[id] },
            .rodata => |at| .{ .image = base + at },
            .external => |to| .{ .external = to },
        } }};
        settled.pointers(&expected);
        if (!std.meta.eql(expected[0], actual)) return mismatch;
    }
}

const Candidate = struct { target: enum { function, import }, id: u32, signature: ssa.Signature };

fn calls(
    a: A,
    w: *W,
    m: *const Module,
    spans: []const Span,
    slots: []const ssa.VtableEntry,
    target: Target,
    libraries: []const S,
) !void {
    const signatures = try a.alloc(ArrayList(ssa.Signature), m.extern_syms.items.len);
    @memset(signatures, .empty);
    var targets: ArrayList(Candidate) = .empty;
    for (m.functions.items, 0..) |*f, caller| {
        for (f.insts.items(.op), 0..) |op, site| {
            if (op != .call_indirect) continue;
            const v = f.insts.get(site);
            const args = f.physicalArgs(site);
            const params = try a.alloc(ssa.IrType, args.len);
            for (params, args) |*p, arg| p.* = f.insts.items(.ty)[arg];
            const sig: ssa.Signature = .{
                .params = params,
                .result = v.ty,
                .convention = f.callConvention(site),
                .variadic = f.insts.items(.ty)[v.aux] == .variadic_ptr,
            };
            targets.clearRetainingCapacity();
            var d: Domain = .{
                .a = a,
                .m = m,
                .f = f,
                .spans = spans,
                .slots = slots,
                .targets = &targets,
                .sig = sig,
            };
            const known = try d.visit(v.aux, .callee, 0);
            for (targets.items) |t| {
                if (t.target == .import) {
                    const list = &signatures[t.id];
                    for (list.items) |prev| {
                        if (prev.result == sig.result and
                            prev.convention == sig.convention and
                            prev.variadic == sig.variadic and
                            mem.eql(ssa.IrType, prev.params, sig.params))
                        {
                            break;
                        }
                    } else try list.append(a, sig);
                }
            }
            try line(w, .{
                .indirect = site,
                .caller = caller,
                .signature = sig,
                .unknown = !known,
                .targets = targets.items,
            });
        }
    }
    const definitions = try a.alloc(?@FieldType(ssa.Definition, "at"), signatures.len);
    @memset(definitions, null);
    for (m.definitions.items) |def| definitions[def.sym] = def.at;
    for (m.extern_syms.items, signatures, definitions, 0..) |text, list, def, id| {
        const sym = try ssa.Import.parse(text);
        const library: ?S = if (def != null or sym.library != null) sym.library else switch (target) {
            .aarch64_macos => if (libraries.len == 0) @import("macho_layout.zig").LIBSYSTEM_PATH else null,
            .x86_64_windows => (try @import("pe_coff.zig").Import.of(sym)).library,
            .aarch64_linux, .x86_64_linux, .wasm32 => null,
        };
        try line(w, .{
            .import = id,
            .name = sym.name,
            .library = library,
            .weak = sym.weak,
            .signatures = list.items,
            .definition = def,
        });
    }
}

// Follow only demonstrable origins. A partial set is never a closed world.
// Fuel bounds both the depth and the total work through phi cycles.
const Domain = struct {
    a: A,
    m: *const Module,
    f: *const ssa.Function,
    spans: []const Span,
    slots: []const ssa.VtableEntry,
    targets: *ArrayList(Candidate),
    sig: ssa.Signature,
    fuel: u32 = 128,
    const Use = enum { callee, pointer, relative };

    fn add(d: *Domain, kind: @FieldType(Candidate, "target"), id: u32) !bool {
        for (d.targets.items) |prev| if (prev.target == kind and prev.id == id) return true;
        try d.targets.append(d.a, .{
            .target = kind,
            .id = id,
            .signature = if (kind == .function) d.m.functions.items[id].signature() else d.sig,
        });
        return true;
    }

    fn number(d: *Domain, id: u32) ?u32 {
        const v = d.f.insts.get(id);
        return if (v.op == .const_u64 and v.rhs == 0) v.lhs else null;
    }

    fn visit(d: *Domain, id: u32, use: Use, offset: u64) A.Error!bool {
        if (d.fuel == 0 or offset > ssa.NONE) return false;
        d.fuel -= 1;
        const v = d.f.insts.get(id);
        switch (v.op) {
            .copy, .reinterpret => return d.visit(v.lhs, use, offset),
            .fn_ptr => return use == .callee and offset == 0 and try d.add(.function, v.aux),
            .extern_addr => return use == .callee and offset == 0 and try d.add(.import, v.lhs),
            .select => {
                const l = try d.visit(v.rhs, use, offset);
                return try d.visit(v.aux, use, offset) and l;
            },
            .phi => {
                var known = v.rhs != 0;
                for (d.f.phiArgsOf(id)) |incoming| {
                    if (d.fuel == 0) return false;
                    known = try d.visit(incoming.value, use, offset) and known;
                }
                return known;
            },
            .add => {
                if (d.number(v.rhs)) |n| return d.visit(v.lhs, use, offset + n);
                if (d.number(v.lhs)) |n| return d.visit(v.rhs, use, offset + n);
                const product = d.f.insts.get(v.rhs);
                if (product.op == .mul) {
                    if (d.number(product.rhs)) |scale| return d.indexed(v.lhs, product.lhs, scale, use, offset);
                    if (d.number(product.lhs)) |scale| return d.indexed(v.lhs, product.rhs, scale, use, offset);
                }
                // virtual.target adds a signed, slot-relative i32.
                if (use != .callee or offset != 0) return false;
                const right = d.f.insts.get(v.rhs);
                if (right.op != .asr or d.number(right.rhs) != 32) return false;
                const left = d.f.insts.get(right.lhs);
                if (left.op != .shl or d.number(left.rhs) != 32) return false;
                const load = d.f.insts.get(left.lhs);
                if (load.op != .load32 or load.lhs != v.lhs or load.rhs != 0) return false;
                return d.visit(v.lhs, .relative, 0);
            },
            .gep => return d.indexed(v.lhs, v.rhs, v.aux, use, offset),
            .load64 => {
                if (use == .callee and offset == 0) return d.visit(v.lhs, .pointer, v.rhs);
                if (use == .relative) return d.table(v.lhs, v.rhs, offset);
                return false;
            },
            .global_addr => return use == .pointer and try d.slot(v.lhs + offset, use, 0),
            .str_ptr => return use == .relative and try d.relative(v.lhs + offset),
            else => return false,
        }
    }

    // Lowering uses add(base, mul(index, size)). Admit only indices whose
    // full domain can be enumerated. The allocation's size alone is no proof.
    fn indexed(d: *Domain, base: u32, index: u32, scale: u32, use: Use, offset: u64) A.Error!bool {
        if (d.number(index)) |n| return d.visit(base, use, offset + @as(u64, n) * scale);
        const idx = d.f.insts.get(index);
        if (idx.op != .bit_and and idx.op != .urem) return false;
        const n = d.number(idx.rhs) orelse return false;
        const count = if (idx.op == .bit_and) @as(u64, n) + 1 else n;
        if (count == 0 or count > d.fuel) return false;
        for (0..count) |i| {
            if (idx.op == .bit_and and i & n != i) continue;
            if (!try d.visit(base, use, offset + i * scale)) return false;
        }
        return true;
    }

    fn table(d: *Domain, id: u32, at: u32, offset: u64) A.Error!bool {
        const v = d.f.insts.get(id);
        return v.op == .global_addr and try d.slot(@as(u64, v.lhs) + at, .relative, offset);
    }

    fn slot(d: *Domain, address: u64, use: Use, offset: u64) !bool {
        const at = math.cast(u32, address) orelse return false;
        const s = d.spans[owner(d.spans, true, at) orelse return false];
        if (s.kind == .shared or s.thread_writable or at == s.at + s.len) return false;
        const list = d.m.data_pointers.items;
        const i = std.sort.partitionPoint(ssa.DataPointer, list, at, struct {
            fn before(key: u32, p: ssa.DataPointer) bool {
                return p.at < key;
            }
        }.before);
        if (i == list.len or list[i].at != at) return false;
        return switch (list[i].target) {
            .function => |id| use == .pointer and try d.add(.function, id),
            .external => |ext| use == .pointer and ext.distance == 0 and try d.add(.import, ext.sym),
            .rodata => |base| use == .relative and try d.relative(base + offset),
            .global => false,
        };
    }

    fn relative(d: *Domain, address: u64) !bool {
        const i = std.sort.partitionPoint(ssa.VtableEntry, d.slots, address, struct {
            fn before(key: u64, v: ssa.VtableEntry) bool {
                return v.rodata_offset < key;
            }
        }.before);
        return i < d.slots.len and d.slots[i].rodata_offset == address and try d.add(.function, d.slots[i].callee);
    }
};
