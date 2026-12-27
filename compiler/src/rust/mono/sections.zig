//! The statics that attributes keep in a program or place in it: `#[used]` and `#[link_section]`. The statics of one
//! section lie together, and symbols name where they start and end. What the system's loader runs before `main` the
//! program's own entry calls, and what it runs at the end the entry registers, so a program works the same from a file
//! and in memory.
const std = @import("std");
const ids = @import("../ids.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const data = @import("../items/data.zig");
const Place = @import("../names/defs.zig").Place;
const constants = @import("../code/constants.zig");
const assembly = @import("assembly.zig");
const Data = @import("../../codegen/assembler.zig").Output.Data;
const Coverage = @import("mod.zig").Coverage;
const S = []const u8;
const Def = ids.Def;
const Kind = ssa.Section.Kind;
const ArrayList = std.ArrayList;
const mem = std.mem;

const Os = enum {
    macos,
    linux,
    windows,

    /// The system that the crate's cfg names. A crate without one is a test's, and runs here.
    fn of(crate: anytype) error{GapLinkSection}!Os {
        if (crate.options.os) |os| return std.meta.stringToEnum(Os, os) orelse error.GapLinkSection;
        return switch (@import("builtin").os.tag) {
            .windows => .windows,
            .linux => .linux,
            else => .macos,
        };
    }
};

/// What a section's name asks for.
const Spec = union(enum) {
    /// Functions to call before `main`, lowest first.
    start: Order,
    /// Functions to call after `main`, highest first.
    stop: Order,
    data: struct { segment: S = "", name: S, order: Order = .{}, kind: Kind = .regular },

    /// By number, then by text, then by where the static stands.
    const Order = struct { number: u32 = 0, text: S = "" };
};

/// GNU's linker script puts the functions without a priority behind all that have one. The highest is 65535.
const unordered = 1 << 16;

fn parse(os: Os, text: S) error{GapLinkSection}!Spec {
    switch (os) {
        .macos => {
            var parts = mem.splitScalar(u8, text, ',');
            const segment = trim(parts.first());
            const name = trim(parts.next() orelse return error.GapLinkSection);
            const kind = trim(parts.next() orelse "");
            const flags = trim(parts.next() orelse "");
            if (parts.next() != null or segment.len == 0 or segment.len > 16 or name.len == 0 or name.len > 16) {
                return error.GapLinkSection;
            }
            if (flags.len != 0 and !mem.eql(u8, flags, "no_dead_strip")) return error.GapLinkSection;
            if (mem.eql(u8, name, "__mod_init_func")) {
                if (!mem.startsWith(u8, segment, "__DATA") or
                    (kind.len != 0 and !mem.eql(u8, kind, "mod_init_funcs")))
                {
                    return error.GapLinkSection;
                }
                return .{ .start = .{} };
            }
            const text_segment = mem.eql(u8, segment, "__TEXT");
            // The other segments with such names are the system's.
            if (!text_segment and !mem.eql(u8, segment, "__DATA") and mem.startsWith(u8, segment, "__")) {
                return error.GapLinkSection;
            }
            // Sections that the compiler or the loader fills, and code.
            for ([_]S{
                "__text",       "__data",        "__bss",      "__got", "__thread_vars", "__thread_data",
                "__thread_bss", "__unwind_info", "__eh_frame",
            }) |own| {
                if (mem.eql(u8, name, own)) return error.GapLinkSection;
            }
            // The loader of macOS 27 calls none of these on arm64, also for rustc's programs: they are data.
            const usual: Kind = if (mem.eql(u8, name, "__mod_term_func")) .mod_term_funcs else .regular;
            return .{ .data = .{
                .segment = segment,
                .name = name,
                .kind = if (kind.len == 0)
                    usual
                else
                    std.meta.stringToEnum(Kind, kind) orelse return error.GapLinkSection,
            } };
        },
        .linux => {
            for ([_]S{ ".init_array", ".fini_array" }, 0..) |array, stop| {
                if (mem.startsWith(u8, text, array) and (text.len == array.len or text[array.len] == '.')) {
                    const order: Spec.Order = .{
                        .number = if (text.len == array.len)
                            unordered
                        else
                            std.fmt.parseUnsigned(u16, text[array.len + 1 ..], 10) catch return error.GapLinkSection,
                    };
                    return if (stop == 0) .{ .start = order } else .{ .stop = order };
                }
            }
            // Run by the loader too, or code. GNU's linker moves .ctors into .init_array, and LLVM's leaves them where
            // nothing calls them.
            for ([_]S{ ".preinit_array", ".init", ".fini", ".ctors", ".dtors", ".text", ".tdata", ".tbss" }) |own| {
                if (mem.startsWith(u8, text, own)) return error.GapLinkSection;
            }
            return .{ .data = .{ .name = text } };
        },
        .windows => {
            // The linker sorts the pieces of a section by what follows the `$`, and drops it.
            const at = mem.findScalar(u8, text, '$') orelse text.len;
            const name = text[0..at];
            const order = text[@min(at + 1, text.len)..];
            if (mem.eql(u8, name, ".CRT")) {
                // The runtime's own marks are A and Z.
                if (order.len < 3 or !mem.startsWith(u8, order, "XC") or order[2] == 'A' or order[2] == 'Z') {
                    return error.GapLinkSection;
                }
                return .{ .start = .{ .text = order } };
            }
            for ([_]S{ ".text", ".tls", ".reloc", ".idata", ".pdata", ".xdata" }) |own| {
                if (mem.eql(u8, name, own)) return error.GapLinkSection;
            }
            return .{ .data = .{ .name = name, .order = .{ .text = order } } };
        },
    }
}

fn trim(s: S) S {
    return mem.trim(u8, s, " ");
}

/// Refuses a section that a static cannot be placed in.
pub fn check(crate: anytype, text: S) !void {
    _ = try parse(try .of(crate), text);
}

/// Whether a function in this section runs like any other: only what lies among the rest of the code does.
pub fn plainCode(crate: anytype, text: S) !bool {
    return switch (try Os.of(crate)) {
        .macos => mem.startsWith(u8, text, "__TEXT,__text"),
        .linux, .windows => mem.startsWith(u8, text, ".text"),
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
                if (!mem.startsWith(u8, symbol, prefix)) continue;
                const rest = symbol[prefix.len..];
                const at = mem.findScalar(u8, rest, '$') orelse return null;
                const segment = rest[0..at];
                const name = rest[at + 1 ..];
                if (segment.len == 0 or segment.len > 16 or name.len == 0 or name.len > 16) return null;
                return .{ .segment = segment, .name = name, .end = end == 1 };
            },
            .linux => {
                const name = mem.cutPrefix(u8, symbol, "\x01") orelse symbol;
                for ([_]S{ "__start_", "__stop_" }, 0..) |prefix, end| {
                    if (mem.startsWith(u8, name, prefix) and name.len > prefix.len) {
                        return .{ .name = name[prefix.len..], .end = end == 1 };
                    }
                }
            },
            .windows => {},
        }
        return null;
    }
};

/// A static, or what a `global_asm!` puts beside the statics of its crate.
const Static = struct {
    def: Def,
    spec: Spec,
    piece: ?*const Data = null,

    fn less(_: void, x: Static, y: Static) bool {
        const p, const q = .{ order(x.spec), order(y.spec) };
        return if (p.number != q.number) p.number < q.number else mem.lessThan(u8, p.text, q.text);
    }

    fn order(spec: Spec) Spec.Order {
        return switch (spec) {
            .start, .stop => |o| o,
            .data => |d| d.order,
        };
    }
};

const Piece = struct { def: Def, block: *const assembly.Block, data: *const Data };

/// The section that `.pushsection` names. Its flags have to be those that the statics of a section get.
fn pushed(os: Os, text: S) error{GapLinkSection}!Spec {
    const end = if (os == .macos) text.len else mem.findScalar(u8, text, ',') orelse text.len;
    const spec = try parse(os, trim(text[0..end]));
    if (spec != .data) return error.GapLinkSection;
    if (end == text.len) return spec;
    var parts = mem.splitScalar(u8, text[end + 1 ..], ',');
    const flags = trim(parts.first());
    if (flags.len < 2 or
        flags[0] != '"' or
        flags[flags.len - 1] != '"' or
        mem.findNone(u8, flags[1 .. flags.len - 1], "awR") != null)
    {
        return error.GapLinkSection;
    }
    const kind = trim(parts.next() orelse return spec);
    if (kind.len == 0 or !mem.eql(u8, kind[1..], "progbits")) return error.GapLinkSection;
    // The linker joins what one file keeps apart.
    if (!mem.eql(u8, trim(parts.next() orelse return spec), "unique")) return error.GapLinkSection;
    _ = parts.next();
    return if (parts.next() == null) spec else error.GapLinkSection;
}

pub const Sections = struct {
    /// Where the statics of the program with a section of their own will lie. Each is there before any code needs it.
    reserved: std.AutoHashMapUnmanaged(Def, constants.Image.Home) = .empty,
    pieces: std.AutoHashMapUnmanaged(*const Data, constants.Image.Home) = .empty,
    /// The statics that hold the functions to call before or after `main`, in their order.
    starts: []const Static = &.{},
    /// The same of the archives, as addresses in the globals. They come after those of the program, as for a linker.
    natives: ArrayList(Native) = .empty,
    placed: bool = false,
    pub const Native = struct {
        at: u32,
        count: u32,
        priority: u32,
        /// Run at the exit, from the last to the first.
        stop: bool = false,

        pub fn less(_: void, x: Native, y: Native) bool {
            return x.priority < y.priority;
        }
    };

    /// Reserves the sections of all crates of the program and evaluates what they and `#[used]` keep. A program's own
    /// queue calls this before it prepares a body. One that fails names itself in `coverage`, if there is one.
    pub fn place(self: *Sections, queue: anytype, coverage: ?*Coverage) !void {
        if (self.placed) return error.DuplicateSections;
        self.placed = true;
        const a = queue.a;
        var kept: ArrayList(Def) = .empty;
        var texts: ArrayList(Piece) = .empty;
        var starts: ArrayList(Static) = .empty;
        var groups: Groups = .empty;
        // A linker meets the program's own code first and what it needs after it.
        var n = queue.q.db.offsets.len;
        while (n != 0) {
            n -= 1;
            const crate = queue.q.db.crates.unkept[n];
            if (!queue.holds(crate)) continue;
            // In an object file they stand before the statics.
            for (queue.globals.blocks.items) |*x| {
                if (x.def.crate == @backingInt(crate.options.id)) {
                    for (x.block.o.data.items) |*piece| {
                        const spec = (if (Os.of(crate)) |os| pushed(os, piece.section) else |err| err) catch |err| {
                            try failed(queue, coverage, x.def, err);
                            continue;
                        };
                        try member(a, &groups, .{ .def = x.def, .spec = spec, .piece = piece });
                        try texts.append(a, .{ .def = x.def, .block = &x.block, .data = piece });
                    }
                }
            }
            const from = kept.items.len;
            for (crate.rows.items(.kind), 0..) |kind, i| {
                if (kind != .static) continue;
                const d = try Def.init(crate.options.id, @intCast(i));
                const section = crate.metadata.items[i].link_section;
                // Nobody looks into a module for what only `#[used]` keeps, and std keeps its panics so.
                if (section == null and (queue.out.loads != null or !data.hasAttribute(queue.q, d, .used))) continue;
                if (queue.q.node(d) != .item_static or queue.q.node(d).item_static.value == .none) continue;
                try kept.append(a, d);
            }
            // The rows of what a body holds come after those of its module.
            mem.sort(Def, kept.items[from..], crate.rows.items(.place), earlier);
            for (kept.items[from..]) |d| {
                const text = queue.q.text(crate.metadata.items[d.index].link_section orelse continue);
                // `bind` names the fault.
                const spec = parse(Os.of(crate) catch continue, text) catch continue;
                switch (spec) {
                    .start, .stop => try starts.append(a, .{ .def = d, .spec = spec }),
                    .data => try member(a, &groups, .{ .def = d, .spec = spec }),
                }
            }
        }
        mem.sort(Static, starts.items, {}, Static.less);
        self.starts = starts.items;
        // A segment of the program's own has pages to itself, before all other data.
        var own = false;
        for (groups.keys(), groups.values()) |segment, *names| {
            if (isOwn(segment)) {
                own = true;
                try queue.out.module.startSegment(a);
                for (names.values()) |group| try self.join(queue, group, coverage);
            }
        }
        if (own) try queue.out.module.startSegment(a);
        for (groups.keys(), groups.values()) |segment, *names| {
            if (!isOwn(segment)) {
                for (names.values()) |group| try self.join(queue, group, coverage);
            }
        }
        for (texts.items) |x| {
            queue.out.at = x.def;
            self.fill(queue, x) catch |err| try failed(queue, coverage, x.def, err);
        }
        for (kept.items) |d| {
            queue.out.at = d;
            queue.bind(d, 1) catch |err| {
                try failed(queue, coverage, d, err);
                continue;
            };
            queue.placed(1) catch |err| {
                try failed(queue, coverage, d, err);
                continue;
            };
            if (data.linkerKeeps(queue.q, d)) try queue.pool.keep(d);
        }
        for (self.starts) |s| _ = self.functions(queue, s.def) catch |err| try failed(queue, coverage, s.def, err);
    }

    fn join(self: *Sections, queue: anytype, group: ArrayList(Static), coverage: ?*Coverage) !void {
        mem.sort(Static, group.items, {}, Static.less);
        self.reserve(queue, group.items, coverage) catch |err| try failed(queue, coverage, group.items[0].def, err);
    }

    fn isOwn(segment: S) bool {
        return segment.len != 0 and !mem.eql(u8, segment, "__TEXT") and !mem.eql(u8, segment, "__DATA");
    }

    /// By segment, then by name.
    const Groups = std.StringArrayHashMapUnmanaged(std.StringArrayHashMapUnmanaged(ArrayList(Static)));

    fn member(a: mem.Allocator, groups: *Groups, s: Static) !void {
        const to = s.spec.data;
        const segment = try groups.getOrPutValue(a, to.segment, .empty);
        const slot = try segment.value_ptr.getOrPutValue(a, to.name, .empty);
        try slot.value_ptr.append(a, s);
    }

    fn fill(self: *const Sections, queue: anytype, x: Piece) !void {
        if (x.data.bytes.len == 0) return;
        // Its section has a fault.
        const home = self.pieces.get(x.data) orelse return;
        const id = try assembly.piece(queue, x.block, x.data, 1);
        queue.pool.images.items[@backingInt(id)].static = true;
        try queue.pool.rooms.put(queue.a, id, home);
        try queue.pool.place(id, false);
        try queue.placed(1);
    }

    fn earlier(places: []const Place, x: Def, y: Def) bool {
        const p, const q = .{ places[x.index], places[y.index] };
        return if (p.buffer != q.buffer)
            @backingInt(p.buffer) < @backingInt(q.buffer)
        else
            @backingInt(p.node) < @backingInt(q.node);
    }

    fn failed(queue: anytype, coverage: ?*Coverage, d: Def, err: anyerror) !void {
        const c = coverage orelse return err;
        try c.failed(queue, d, err);
    }

    fn reserve(self: *Sections, queue: anytype, group: []const Static, coverage: ?*Coverage) !void {
        const to = group[0].spec.data;
        var size: u64 = 0;
        var alignment: u32 = 1;
        const offsets = try queue.a.alloc(?u32, group.len);
        for (group, offsets) |s, *offset| {
            if (s.spec.data.kind != to.kind) return error.GapLinkSection;
            queue.out.at = s.def;
            const shape: @import("mod.zig").Shape = if (s.piece) |x|
                .{ .size = x.bytes.len, .alignment = x.alignment }
            else
                queue.staticLayout(s.def) catch |err| {
                    offset.* = null;
                    try failed(queue, coverage, s.def, err);
                    continue;
                };
            alignment = @max(alignment, shape.alignment);
            size = mem.alignForward(u64, size, shape.alignment);
            offset.* = std.math.cast(u32, size) orelse return error.GlobalsTooLarge;
            size += shape.size;
        }
        const len = std.math.cast(u32, size) orelse return error.GlobalsTooLarge;
        const module = &queue.out.module;
        const global = !mem.eql(u8, to.segment, "__TEXT");
        if (!ssa.Module.validGlobalAlignment(alignment) or (!global and alignment > 16)) {
            return error.GapStaticAlignment;
        }
        const at = try module.reserveSection(queue.a, .{
            .segment = to.segment,
            .name = to.name,
            .kind = to.kind,
            .global = global,
            .at = 0,
            .len = len,
            .alignment = alignment,
        });
        for (group, offsets) |s, offset| {
            if (offset) |o| {
                const home: constants.Image.Home = .{ .global = global, .offset = at + o };
                if (s.piece) |x| try self.pieces.put(queue.a, x, home) else try self.reserved.put(queue.a, s.def, home);
            }
        }
    }

    /// Whether `symbol` names an end of a section.
    pub fn bounds(crate: anytype, symbol: S) bool {
        return Bound.parse(Os.of(crate) catch return false, symbol) != null;
    }

    /// What the foreign static called `symbol` stands for, if it bounds a section.
    pub fn bound(queue: anytype, crate: u32, symbol: S) !?constants.Image.Home {
        const os = Os.of(queue.q.db.crates.inReuseKey()[crate]) catch return null;
        const b = Bound.parse(os, symbol) orelse return null;
        // A record cannot say what else is in the section.
        queue.outside = true;
        const module = &queue.out.module;
        for (module.sections.items) |s| {
            if (mem.eql(u8, s.segment, b.segment) and mem.eql(u8, s.name, b.name)) {
                return .{ .global = s.global, .offset = s.at + if (b.end) s.len else 0 };
            }
        }
        // Apple's linker makes the section it does not find. GNU's leaves the symbol without a definition.
        if (os != .macos and queue.sections.placed) return error.GapLinkSection;
        return .{
            .global = true,
            .offset = try module.reserveSection(queue.a, .{
                .segment = b.segment,
                .name = b.name,
                .global = true,
                .at = 0,
                .len = 0,
                .alignment = 16,
            }),
        };
    }

    /// The function items in a static that the loader would call.
    fn functions(_: *const Sections, queue: anytype, d: Def) ![]const constants.Image.Link {
        const image = queue.pool.image(queue.pool.statics.get(d) orelse return &.{});
        // Each word is one.
        if (image.pointers.len * 8 != image.bytes.len) return error.GapLinkSection;
        for (image.pointers) |p| {
            const key = queue.pool.image(p.target).function() orelse return error.GapLinkSection;
            const instance = queue.ids.get(key) orelse return error.GapInstance;
            const sig = instance.signature.get(queue.ts);
            if (sig.flags.variadic or queue.ts.items(sig.tys).len - 1 > arguments) return error.GapLinkSection;
        }
        return image.pointers;
    }

    /// argc, argv and the environment, which Apple's and GNU's loaders pass.
    pub const arguments = 3;

    /// Whether anything runs before or after `main`.
    pub fn begins(self: *const Sections) bool {
        return self.starts.len != 0 or self.natives.items.len != 0;
    }

    /// Calls what runs before `main`, with the arguments that the program's entry got. Has `exit` call what runs after
    /// it: the loader's own part of `exit` comes last too, as it was the first to register.
    pub fn enter(
        self: *const Sections,
        queue: anytype,
        b: *ssa.SsaBuilder,
        argc: ssa.ValueId,
        argv: ssa.ValueId,
    ) !void {
        if (!self.begins()) return;
        // The environment follows the arguments and their null.
        const environment = try b.add(argv, try b.shl(try b.add(argc, try b.constU64(1)), try b.constU64(3)));
        const all = [arguments]ssa.ValueId{ argc, argv, environment };
        for (self.starts) |s| {
            if (s.spec == .stop) {
                for (try self.functions(queue, s.def)) |p| {
                    const instance = queue.ids.get(queue.pool.image(p.target).function().?) orelse
                        return error.GapInstance;
                    if (instance.signature.items(queue.ts).len != 1) return error.GapLinkSection;
                    const register = try b.externAddr(try queue.out.module.internExternSym(queue.a, "__cxa_atexit"));
                    const none = try b.constU64(0);
                    _ = try b.callIndirect(register, .u64, &.{ try b.fnPtr(try instance.pointer()), none, none });
                }
            }
        }
        for (self.natives.items) |s| {
            if (s.stop) {
                for (0..s.count) |i| {
                    const register = try b.externAddr(try queue.out.module.internExternSym(queue.a, "__cxa_atexit"));
                    const none = try b.constU64(0);
                    _ = try b.callIndirect(
                        register,
                        .u64,
                        &.{ try b.load64(try b.globalAddr(s.at + @as(u32, @intCast(i)) * 8), 0), none, none },
                    );
                }
            }
        }
        for (self.starts) |s| {
            if (s.spec == .start) {
                for (try self.functions(queue, s.def)) |p| {
                    const instance = queue.ids.get(queue.pool.image(p.target).function().?) orelse
                        return error.GapInstance;
                    const count = instance.signature.items(queue.ts).len - 1;
                    // Windows passes none.
                    if (count != 0 and try Os.of(queue.q.db.crates.inReuseKey()[s.def.crate]) == .windows) {
                        return error.GapLinkSection;
                    }
                    _ = try b.callIndirect(try b.fnPtr(try instance.pointer()), .void, all[0..count]);
                }
            }
        }
        for (self.natives.items) |s| {
            if (!s.stop) {
                for (0..s.count) |i| {
                    _ = try b.callIndirect(
                        try b.load64(try b.globalAddr(s.at + @as(u32, @intCast(i)) * 8), 0),
                        .void,
                        if (queue.out.target == .win64) &.{} else &all,
                    );
                }
            }
        }
    }
};

test "rust.mono sections are read as each system's linker reads them" {
    const t = std.testing;
    const Case = struct { os: Os, text: S, name: ?S, order: Spec.Order = .{} };
    for ([_]Case{
        .{ .os = .macos, .text = "__DATA,__mod_init_func,mod_init_funcs", .name = "" },
        .{ .os = .macos, .text = "__DATA, __list , regular , no_dead_strip", .name = "__list" },
        .{ .os = .macos, .text = "__DATA,__list,mod_init_funcs", .name = null },
        .{ .os = .macos, .text = "__DATA,__mod_term_func", .name = "__mod_term_func" },
        .{ .os = .macos, .text = ".defmt,end.VERSION", .name = "end.VERSION" },
        .{ .os = .macos, .text = "__DATA_CONST,__list", .name = null },
        .{ .os = .macos, .text = "__DATA,a_name_with_17_ch", .name = null },
        .{ .os = .macos, .text = "__TEXT,__text", .name = null },
        .{ .os = .macos, .text = ".init_array", .name = null },
        .{ .os = .linux, .text = ".init_array", .name = "", .order = .{ .number = unordered } },
        .{ .os = .linux, .text = ".init_array.00099", .name = "", .order = .{ .number = 99 } },
        .{ .os = .linux, .text = ".init_array.late", .name = null },
        .{ .os = .linux, .text = ".fini_array.7", .name = "", .order = .{ .number = 7 } },
        .{ .os = .linux, .text = ".fini_arrays", .name = null },
        .{ .os = .linux, .text = ".ctors", .name = null },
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
    try t.expectEqual(null, Bound.parse(.macos, "\x01section$start$__DATA$"));
    try t.expectEqual(null, Bound.parse(.macos, "\x01section$start$$__list"));
    try t.expectEqual(null, Bound.parse(.macos, "\x01section$start$__DATA$a_name_with_17_ch"));
    try t.expectEqual(null, Bound.parse(.linux, "\x01__start_"));
    try t.expectEqualStrings("items", Bound.parse(.linux, "\x01__start_items").?.name);
    try t.expectEqualStrings("__list", Bound.parse(.macos, "\x01section$start$__DATA$__list").?.name);
}

test "rust.mono text puts data only in sections whose flags its statics have too" {
    const Case = struct { Os, S, ?S };
    for ([_]Case{
        .{ .macos, "__DATA,__force,regular,no_dead_strip", "__force" },
        .{ .macos, "__DATA,__mod_init_func", null },
        // Of the crate link-section, so that the symbols at the ends of an empty section exist.
        .{ .linux, "_data_link_section_X,\"aR\",%progbits,unique,4026531840", "_data_link_section_X" },
        .{ .linux, "words", "words" },
        .{ .linux, "words, \"aw\", @progbits", "words" },
        .{ .linux, "words,\"ax\",@progbits", null },
        .{ .linux, "words,\"aG\",@progbits,words,comdat", null },
        .{ .linux, ".note.stapsdt,\"\",\"note\"", null },
        .{ .linux, ".init_array,\"aw\"", null },
    }) |case| {
        errdefer std.debug.print("{t} {s}\n", .{ case[0], case[1] });
        const spec = pushed(case[0], case[1]) catch {
            try std.testing.expectEqual(null, case[2]);
            continue;
        };
        try std.testing.expectEqualStrings(case[2] orelse return error.NotRefused, spec.data.name);
    }
}
