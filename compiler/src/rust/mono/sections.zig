//! The statics that attributes keep in a program or place in it: `#[used]` and `#[link_section]`.
//! The statics of one section lie together, and symbols name where they start and end. What the system's loader runs
//! before `main` the program's own entry calls, so a program works the same from a file and in memory.
const std = @import("std");
const ids = @import("../ids.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const data = @import("../items/data.zig");
const Place = @import("../names/defs.zig").Place;
const constants = @import("../code/constants.zig");
const Coverage = @import("mod.zig").Coverage;
const S = []const u8;
const Def = ids.Def;
const Kind = ssa.Section.Kind;

const Os = enum {
    macos,
    linux,
    windows,

    /// Not the convention, which two systems share, decides, but what the crates were told.
    fn of(queue: anytype) !Os {
        const target = queue.out.target orelse return error.GapLinkSection;
        for (queue.q.db.crates[0].options.cfg.values) |v| {
            if (std.mem.eql(u8, v.key, "target_os")) return std.meta.stringToEnum(Os, v.value) orelse error.GapLinkSection;
        }
        return switch (target) {
            .apple_arm64 => .macos,
            .aapcs64 => .linux,
            // A test without a cfg, which runs here.
            .sysv => if (@import("builtin").os.tag.isDarwin()) .macos else .linux,
            .win64 => .windows,
        };
    }
};

/// What a section's name asks for.
const Spec = union(enum) {
    /// Functions to call before `main`, lowest first.
    start: Order,
    data: struct { segment: S = "", name: S, order: Order = .{}, kind: Kind = .regular },

    /// By number, then by text, then by where the static stands.
    const Order = struct { number: u32 = 0, text: S = "" };
};

/// GNU's linker script puts the functions without a priority behind all that have one. The highest is 65535.
const unordered = 1 << 16;

fn parse(os: Os, text: S) !Spec {
    switch (os) {
        .macos => {
            var parts = std.mem.splitScalar(u8, text, ',');
            const segment = trim(parts.first());
            const name = trim(parts.next() orelse return error.GapLinkSection);
            const kind = trim(parts.next() orelse "");
            const flags = trim(parts.next() orelse "");
            if (parts.next() != null or segment.len == 0 or segment.len > 16 or name.len == 0 or name.len > 16) return error.GapLinkSection;
            if (flags.len != 0 and !std.mem.eql(u8, flags, "no_dead_strip")) return error.GapLinkSection;
            if (std.mem.eql(u8, name, "__mod_init_func")) {
                if (!std.mem.startsWith(u8, segment, "__DATA") or (kind.len != 0 and !std.mem.eql(u8, kind, "mod_init_funcs"))) return error.GapLinkSection;
                return .{ .start = .{} };
            }
            const text_segment = std.mem.eql(u8, segment, "__TEXT");
            if (!text_segment and !std.mem.eql(u8, segment, "__DATA")) return error.GapLinkSection;
            // Sections that the compiler or the loader fills, and code.
            for ([_]S{ "__text", "__data", "__bss", "__got", "__mod_term_func", "__thread_vars", "__thread_data", "__thread_bss", "__unwind_info", "__eh_frame" }) |own| if (std.mem.eql(u8, name, own)) return error.GapLinkSection;
            return .{ .data = .{ .segment = segment, .name = name, .kind = if (kind.len == 0) .regular else std.meta.stringToEnum(Kind, kind) orelse return error.GapLinkSection } };
        },
        .linux => {
            const init = ".init_array";
            if (std.mem.startsWith(u8, text, init)) {
                if (text.len == init.len) return .{ .start = .{ .number = unordered } };
                if (text[init.len] == '.') return .{ .start = .{ .number = std.fmt.parseUnsigned(u16, text[init.len + 1 ..], 10) catch return error.GapLinkSection } };
            }
            // Run by the loader too, or code.
            for ([_]S{ ".preinit_array", ".init", ".fini", ".ctors", ".dtors", ".text", ".tdata", ".tbss" }) |own| if (std.mem.startsWith(u8, text, own)) return error.GapLinkSection;
            return .{ .data = .{ .name = text } };
        },
        .windows => {
            // The linker sorts the pieces of a section by what follows the `$`, and drops it.
            const at = std.mem.findScalar(u8, text, '$') orelse text.len;
            const name = text[0..at];
            const order = text[@min(at + 1, text.len)..];
            if (std.mem.eql(u8, name, ".CRT")) {
                // The runtime's own marks are A and Z.
                if (order.len < 3 or !std.mem.startsWith(u8, order, "XC") or order[2] == 'A' or order[2] == 'Z') return error.GapLinkSection;
                return .{ .start = .{ .text = order } };
            }
            for ([_]S{ ".text", ".tls", ".reloc", ".idata", ".pdata", ".xdata" }) |own| if (std.mem.eql(u8, name, own)) return error.GapLinkSection;
            return .{ .data = .{ .name = name, .order = .{ .text = order } } };
        },
    }
}

fn trim(s: S) S {
    return std.mem.trim(u8, s, " ");
}

/// Refuses a section that a static cannot be placed in.
pub fn check(queue: anytype, text: S) !void {
    _ = try parse(try .of(queue), text);
}

/// Whether a function in this section runs like any other: only what lies among the rest of the code does.
pub fn plainCode(queue: anytype, text: S) !bool {
    return switch (try Os.of(queue)) {
        .macos => std.mem.startsWith(u8, text, "__TEXT,__text"),
        .linux, .windows => std.mem.startsWith(u8, text, ".text"),
    };
}

/// The section whose first or last address a foreign static of this name stands for.
const Bound = struct {
    segment: S = "",
    name: S,
    end: bool,

    fn parse(os: Os, symbol: S) ?Bound {
        switch (os) {
            .macos => for ([_]S{ "\x01section$start$", "\x01section$end$" }, 0..) |prefix, end| {
                if (!std.mem.startsWith(u8, symbol, prefix)) continue;
                const rest = symbol[prefix.len..];
                const at = std.mem.findScalar(u8, rest, '$') orelse return null;
                return .{ .segment = rest[0..at], .name = rest[at + 1 ..], .end = end == 1 };
            },
            .linux => for ([_]S{ "__start_", "__stop_" }, 0..) |prefix, end| {
                if (std.mem.startsWith(u8, symbol, prefix)) return .{ .name = symbol[prefix.len..], .end = end == 1 };
            },
            .windows => {},
        }
        return null;
    }
};

const Static = struct {
    def: Def,
    spec: Spec,

    fn less(_: void, x: Static, y: Static) bool {
        const p, const q = .{ order(x.spec), order(y.spec) };
        return if (p.number != q.number) p.number < q.number else std.mem.lessThan(u8, p.text, q.text);
    }
    fn order(spec: Spec) Spec.Order {
        return switch (spec) {
            .start => |o| o,
            .data => |d| d.order,
        };
    }
};

pub const Sections = struct {
    /// Where the statics of the program with a section of their own will lie. Each is there before any code needs it.
    reserved: std.AutoHashMapUnmanaged(Def, constants.Image.Home) = .empty,
    /// The statics that hold the functions to call before `main`, in their order.
    starts: []const Static = &.{},
    placed: bool = false,

    /// Reserves the sections of all crates of the program and evaluates what they and `#[used]` keep. A program's own
    /// queue calls this before it prepares a body. One that fails names itself in `coverage`, if there is one.
    pub fn place(self: *Sections, queue: anytype, coverage: ?*Coverage) !void {
        if (self.placed) return error.DuplicateSections;
        self.placed = true;
        const a = queue.a;
        var kept: std.ArrayList(Def) = .empty;
        var starts: std.ArrayList(Static) = .empty;
        var groups: std.StringArrayHashMapUnmanaged(std.ArrayList(Static)) = .empty;
        // A linker meets the program's own code first and what it needs after it.
        var n = queue.q.db.crates.len;
        while (n != 0) {
            n -= 1;
            const crate = queue.q.db.crates[n];
            const from = kept.items.len;
            for (crate.rows.items(.kind), 0..) |kind, i| {
                if (kind != .static) continue;
                const d = try Def.init(crate.options.id, @intCast(i));
                const section = crate.metadata.items[i].link_section;
                if (section == null and !data.hasAttribute(queue.q, d, "used")) continue;
                if (queue.q.node(d) != .item_static or queue.q.node(d).item_static.value == .none) continue;
                try kept.append(a, d);
            }
            // The rows of what a body holds come after those of its module.
            std.mem.sort(Def, kept.items[from..], crate.rows.items(.place), earlier);
            for (kept.items[from..]) |d| {
                const text = queue.q.text(crate.metadata.items[d.index].link_section orelse continue);
                // `bind` names the fault.
                const spec = parse(Os.of(queue) catch continue, text) catch continue;
                switch (spec) {
                    .start => try starts.append(a, .{ .def = d, .spec = spec }),
                    .data => |to| {
                        const slot = try groups.getOrPut(a, try std.fmt.allocPrint(a, "{s},{s}", .{ to.segment, to.name }));
                        if (!slot.found_existing) slot.value_ptr.* = .empty;
                        try slot.value_ptr.append(a, .{ .def = d, .spec = spec });
                    },
                }
            }
        }
        std.mem.sort(Static, starts.items, {}, Static.less);
        self.starts = starts.items;
        for (groups.values()) |*group| {
            std.mem.sort(Static, group.items, {}, Static.less);
            self.reserve(queue, group.items, coverage) catch |err| try failed(queue, coverage, group.items[0].def, err);
        }
        for (kept.items) |d| {
            queue.out.at = d;
            const prior = queue.q.faults.items.len;
            queue.bind(d, 1) catch |err| {
                try failedSince(queue, coverage, prior, d, err);
                continue;
            };
            queue.placed(1) catch |err| try failedSince(queue, coverage, prior, d, err);
        }
        for (self.starts) |s| _ = self.functions(queue, s.def) catch |err| try failed(queue, coverage, s.def, err);
    }

    fn earlier(places: []const Place, x: Def, y: Def) bool {
        const p, const q = .{ places[x.index], places[y.index] };
        return if (p.buffer != q.buffer) @backingInt(p.buffer) < @backingInt(q.buffer) else @backingInt(p.node) < @backingInt(q.node);
    }

    fn failed(queue: anytype, coverage: ?*Coverage, d: Def, err: anyerror) !void {
        return failedSince(queue, coverage, queue.q.faults.items.len, d, err);
    }
    fn failedSince(queue: anytype, coverage: ?*Coverage, prior: usize, d: Def, err: anyerror) !void {
        const c = coverage orelse return err;
        try c.failed(queue, prior, d, err);
    }

    fn reserve(self: *Sections, queue: anytype, group: []const Static, coverage: ?*Coverage) !void {
        const to = group[0].spec.data;
        var size: u64 = 0;
        var alignment: u32 = 1;
        const offsets = try queue.a.alloc(?u32, group.len);
        for (group, offsets) |s, *offset| {
            if (s.spec.data.kind != to.kind) return error.GapLinkSection;
            queue.out.at = s.def;
            const shape = queue.staticLayout(s.def) catch |err| {
                offset.* = null;
                try failed(queue, coverage, s.def, err);
                continue;
            };
            alignment = @max(alignment, shape.alignment);
            size = std.mem.alignForward(u64, size, shape.alignment);
            offset.* = std.math.cast(u32, size) orelse return error.GlobalsTooLarge;
            size += shape.size;
        }
        const len = std.math.cast(u32, size) orelse return error.GlobalsTooLarge;
        const module = &queue.out.module;
        const global = !std.mem.eql(u8, to.segment, "__TEXT");
        if (!ssa.Module.validGlobalAlignment(alignment) or (!global and alignment > 16)) return error.GapStaticAlignment;
        const at = try module.reserveSection(queue.a, .{ .segment = to.segment, .name = to.name, .kind = to.kind, .global = global, .at = 0, .len = len, .alignment = alignment });
        for (group, offsets) |s, offset| if (offset) |o| try self.reserved.put(queue.a, s.def, .{ .global = global, .offset = at + o });
    }

    /// What the foreign static called `symbol` stands for, if it bounds a section.
    pub fn bound(queue: anytype, symbol: S) !?constants.Image.Home {
        if (queue.out.target == null) return null;
        const os = try Os.of(queue);
        const b = Bound.parse(os, symbol) orelse return null;
        // A record cannot say what else is in the section.
        queue.outside = true;
        const module = &queue.out.module;
        for (module.sections.items) |s| {
            if (std.mem.eql(u8, s.segment, b.segment) and std.mem.eql(u8, s.name, b.name)) return .{ .global = s.global, .offset = s.at + if (b.end) s.len else 0 };
        }
        // Apple's linker makes the section it does not find. GNU's leaves the symbol without a definition.
        if (os != .macos and queue.sections.placed) return error.GapLinkSection;
        return .{ .global = true, .offset = try module.reserveSection(queue.a, .{ .segment = b.segment, .name = b.name, .global = true, .at = 0, .len = 0, .alignment = 16 }) };
    }

    /// The function items in a static that the loader would call.
    fn functions(_: *const Sections, queue: anytype, d: Def) ![]const constants.Image.Link {
        const image = queue.pool.image(queue.pool.statics.get(d) orelse return &.{});
        // Each word is one.
        if (image.pointers.len * 8 != image.bytes.len) return error.GapLinkSection;
        for (image.pointers) |p| {
            const key = queue.pool.image(p.target).function orelse return error.GapLinkSection;
            const instance = queue.ids.get(key) orelse return error.GapInstance;
            const sig = queue.ts.get(instance.signature).sig;
            if (sig.flags.variadic or queue.ts.items(sig.tys).len - 1 > arguments) return error.GapLinkSection;
        }
        return image.pointers;
    }

    /// argc, argv and the environment, which Apple's and GNU's loaders pass.
    pub const arguments = 3;

    /// Calls what runs before `main`, with the arguments that the program's entry got.
    pub fn enter(self: *const Sections, queue: anytype, b: *ssa.SsaBuilder, argc: ssa.ValueId, argv: ssa.ValueId) !void {
        if (self.starts.len == 0) return;
        // The environment follows the arguments and their null.
        const environment = try b.add(argv, try b.shl(try b.add(argc, try b.constU64(1)), try b.constU64(3)));
        const all = [arguments]ssa.ValueId{ argc, argv, environment };
        for (self.starts) |s| for (try self.functions(queue, s.def)) |p| {
            const instance = queue.ids.get(queue.pool.image(p.target).function.?) orelse return error.GapInstance;
            const count = queue.ts.items(queue.ts.get(instance.signature).sig.tys).len - 1;
            // Windows passes none.
            if (count != 0 and try Os.of(queue) == .windows) return error.GapLinkSection;
            _ = try b.callIndirect(try b.fnPtr(try instance.pointer()), .void, all[0..count]);
        };
    }
};

test "rust.mono sections are read as each system's linker reads them" {
    const t = std.testing;
    const Case = struct { os: Os, text: S, name: ?S, order: Spec.Order = .{} };
    for ([_]Case{
        .{ .os = .macos, .text = "__DATA,__mod_init_func,mod_init_funcs", .name = "" },
        .{ .os = .macos, .text = "__DATA, __list , regular , no_dead_strip", .name = "__list" },
        .{ .os = .macos, .text = "__DATA,__list,mod_init_funcs", .name = null },
        .{ .os = .macos, .text = "__DATA,__mod_term_func", .name = null },
        .{ .os = .macos, .text = "__DATA,a_name_with_17_ch", .name = null },
        .{ .os = .macos, .text = "__TEXT,__text", .name = null },
        .{ .os = .macos, .text = ".init_array", .name = null },
        .{ .os = .linux, .text = ".init_array", .name = "", .order = .{ .number = unordered } },
        .{ .os = .linux, .text = ".init_array.00099", .name = "", .order = .{ .number = 99 } },
        .{ .os = .linux, .text = ".init_array.late", .name = null },
        .{ .os = .linux, .text = ".fini_array", .name = null },
        .{ .os = .linux, .text = "linkme_X", .name = "linkme_X" },
        .{ .os = .windows, .text = ".CRT$XCU", .name = "", .order = .{ .text = "XCU" } },
        .{ .os = .windows, .text = ".CRT$XLB", .name = null },
        .{ .os = .windows, .text = ".linkme_X$b", .name = ".linkme_X", .order = .{ .text = "b" } },
    }) |case| {
        errdefer std.debug.print("{t} {s}\n", .{ case.os, case.text });
        const spec = parse(case.os, case.text) catch {
            try t.expectEqual(null, case.name);
            continue;
        };
        const order = Static.order(spec);
        try t.expectEqualStrings(case.name orelse return error.NotRefused, if (spec == .data) spec.data.name else "");
        try t.expectEqual(case.order.number, order.number);
        try t.expectEqualStrings(case.order.text, order.text);
    }
}
