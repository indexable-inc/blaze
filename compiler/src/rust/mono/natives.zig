//! Links the archives that build scripts made. The members that the program needs, and those that these need, become
//! one function of machine code with their constants behind it, and globals. No other linker runs, so whatever
//! would have needed one is refused by the name of the member and the symbol.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const object = @import("../../codegen/object.zig");
const enc = @import("../../codegen/aarch64/enc.zig");
const assembly = @import("assembly.zig");
const linked = @import("linked.zig");
const ty = @import("../types/mod.zig");
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const math = std.math;
const mem = std.mem;

/// The first to define a name gives it, and a library before what it needs is as good as one after it.
pub const Archive = struct {
    /// As `#[link]` names it.
    name: S,
    bytes: S,
    /// Every member is in the program, whether something names it or not.
    whole: bool = false,
    /// The crate whose build script requested this archive, or `ssa.NONE` when unspecified.
    crate: u32 = ssa.NONE,
};

const Member = struct { archive: u32, name: S, bytes: S, taken: bool = false };
const Place = union(enum) {
    code: u32,
    global: u32,
    function: ssa.FnId,
    import: u32,
    absolute: u64,
    thread: struct { number: u32, offset: u32 },
    tls_index,
};
const Loaded = struct {
    member: u32,
    object: object.Object,
    /// Of each section.
    homes: []Home,
    const Home = union(enum) {
        none,
        discarded,
        code: u32,
        global: u32,
        thread: u32,
        /// Of Mach-O: the number of each thread-local, in the order of the descriptors.
        descriptors: []const u32,
        /// Its bytes are in the thread-locals that the descriptors made.
        described,
    };
};
const Defined = union(enum) {
    symbol: struct { loaded: u32, index: u32, weak: bool },
    common: struct { size: u64, alignment: u32, at: u32 = 0 },
};
const Outside = union(enum) { function: ssa.FnId, global: u32, import: u32 };

const page = 4096;

pub const Natives = struct {
    a: A,
    members: ArrayList(Member) = .empty,
    /// What each member defines for others, by its spelling in the file. The first to define a name has it.
    index: std.StringHashMapUnmanaged(u32) = .empty,
    groups: std.StringHashMapUnmanaged(struct { owner: u32, size: u64 }) = .empty,
    loaded: ArrayList(Loaded) = .empty,
    /// Members whose undefined names are looked up.
    settled: usize = 0,
    imports: usize = 0,
    defined: std.StringArrayHashMapUnmanaged(Defined) = .empty,
    outside: std.StringArrayHashMapUnmanaged(Outside) = .empty,
    /// The imports of the program that a member defines.
    given: ArrayList(struct { sym: u32, name: S }) = .empty,
    /// What each descriptor of a Mach-O file made of a section.
    parts: ArrayList(Part) = .empty,
    fault: object.Fault,

    const Part = struct { member: u32, section: u32, begin: u64, end: u64, number: u32 };

    pub fn init(queue: anytype) !Natives {
        var n: Natives = .{ .a = queue.a, .fault = .{ .a = queue.a } };
        for (queue.out.archives, 0..) |archive, i| {
            var files = object.Archive.init(archive.bytes) orelse
                return n.refuse(queue, error.GapObjectFormat, archive.name, "no archive");
            while (files.next() catch |err| return n.refuse(queue, err, archive.name, "")) |file| {
                if (!object.isObject(file.bytes)) {
                    return n.refuse(queue, error.GapObjectFormat, file.name, "no object file");
                }
                const id: u32 = @intCast(n.members.items.len);
                try n.members.append(n.a, .{ .archive = @intCast(i), .name = file.name, .bytes = file.bytes });
                const o = object.read(n.a, file.bytes, false, &n.fault) catch |err|
                    return n.refuse(queue, err, file.name, n.fault.text);
                for (o.symbols) |s| {
                    if (s.global and s.place != .undefined) {
                        const slot = try n.index.getOrPut(n.a, s.name);
                        if (!slot.found_existing) slot.value_ptr.* = id;
                    }
                }
            }
        }
        for (0..n.members.items.len) |i| {
            if (queue.out.archives[n.members.items[i].archive].whole) try n.take(queue, @intCast(i));
        }
        return n;
    }

    fn refuse(_: *Natives, queue: anytype, err: anyerror, name: S, text: S) anyerror {
        if (err == error.OutOfMemory) return err;
        queue.out.said.fault = try std.fmt.allocPrint(queue.a, "{t} {s}{s}{s}", .{
            err,  name, if (text.len == 0) "" else ": ",
            text,
        });
        return err;
    }

    fn take(n: *Natives, queue: anytype, id: u32) anyerror!void {
        const m = &n.members.items[id];
        if (m.taken) return;
        m.taken = true;
        const o = object.read(n.a, m.bytes, true, &n.fault) catch |err|
            return n.refuse(queue, err, m.name, n.fault.text);
        // The rest of the program is for one machine, and the archive says for which it is.
        const abi = queue.out.target.?;
        const intel = abi == .sysv or abi == .win64;
        if ((o.machine == .x86_64) != intel) {
            return n.refuse(queue, error.GapObjectMachine, m.name, @tagName(o.machine));
        }
        const format: object.Format = switch (abi) {
            .sysv, .aapcs64 => .elf,
            .win64 => .coff,
            .apple_arm64 => .macho,
            .wasm32 => return n.refuse(queue, error.GapObjectFormat, m.name, "for another system"),
        };
        if (o.format != format) return n.refuse(queue, error.GapObjectFormat, m.name, "for another system");
        const number: u32 = @intCast(n.loaded.items.len);
        const homes = try n.a.alloc(Loaded.Home, o.sections.len);
        @memset(homes, .none);
        try n.loaded.append(n.a, .{ .member = id, .object = o, .homes = homes });
        // All members of an ELF group, including local data and constructors, win together.
        for (o.sections, homes) |sec, *home| {
            if (sec.group) |key| {
                const slot = try n.groups.getOrPut(n.a, key);
                if (!slot.found_existing) slot.value_ptr.* = .{ .owner = number, .size = sec.size };
                if (slot.value_ptr.owner != number) {
                    if (sec.selection == 3 and sec.size != slot.value_ptr.size) {
                        return n.refuse(queue, error.DuplicateObjectSymbol, m.name, key);
                    }
                    home.* = .discarded;
                }
            }
        }
        for (o.symbols, 0..) |s, i| {
            if (s.place == .section and homes[s.place.section.index] == .discarded) continue;
            if (!s.global) continue;
            const new: Defined = switch (s.place) {
                .undefined => continue,
                .common => |c| .{ .common = .{ .size = c.size, .alignment = c.alignment } },
                .section, .absolute => .{ .symbol = .{ .loaded = number, .index = @intCast(i), .weak = s.weak } },
            };
            const slot = try n.defined.getOrPut(n.a, s.name);
            if (!slot.found_existing) {
                slot.value_ptr.* = new;
                continue;
            }
            switch (slot.value_ptr.*) {
                .common => |*old| switch (new) {
                    .common => |c| {
                        old.size = @max(old.size, c.size);
                        old.alignment = @max(old.alignment, c.alignment);
                    },
                    .symbol => slot.value_ptr.* = new,
                },
                .symbol => |old| if (new == .symbol and !new.symbol.weak) {
                    if (!old.weak) return n.refuse(queue, error.DuplicateObjectSymbol, m.name, s.name);
                    slot.value_ptr.* = new;
                },
            }
        }
    }

    /// How the object files spell the C name.
    fn spelled(n: *Natives, queue: anytype, name: S) !S {
        if (mem.cutPrefix(u8, name, "\x01")) |verbatim| return verbatim;
        return if (queue.out.target.? == .apple_arm64) mem.concat(n.a, u8, &.{ "_", name }) else name;
    }

    /// Whether the import can come from an archive: it names none, or this one.
    fn from(queue: anytype, library: ?S, archive: Archive) !bool {
        const wanted = library orelse return true;
        if (mem.eql(u8, wanted, archive.name)) return true;
        return mem.eql(
            u8,
            wanted,
            try linked.installed(queue.a, archive.name, false, queue.out.target.?) orelse return false,
        );
    }

    /// Finds everything that is named and not yet found. The program can have more to compile after it, and
    /// that can name more.
    pub fn settle(n: *Natives, queue: anytype) anyerror!void {
        const module = &queue.out.module;
        while (n.imports < module.extern_syms.items.len or n.settled < n.loaded.items.len) {
            while (n.imports < module.extern_syms.items.len) : (n.imports += 1) {
                const import = try ssa.Import.parse(module.extern_syms.items[n.imports]);
                if (import.fromHost()) continue;
                const name = try n.spelled(queue, import.name);
                if (!n.defined.contains(name)) {
                    const id = n.index.get(name) orelse continue;
                    if (!try from(queue, import.library, queue.out.archives[n.members.items[id].archive])) continue;
                    try n.take(queue, id);
                }
                try n.given.append(n.a, .{ .sym = @intCast(n.imports), .name = name });
            }
            while (n.settled < n.loaded.items.len) : (n.settled += 1) {
                const x = n.loaded.items[n.settled];
                // Discarded groups and debug sections cannot pull other members into the program.
                if (x.object.machine == .x86_64) {
                    for (x.object.sections, x.homes) |sec, home| {
                        if (home == .discarded) continue;
                        for (sec.relocations) |r| {
                            const s = x.object.symbols[r.target.symbol];
                            if (s.place == .undefined and s.name.len != 0) {
                                try n.find(queue, x, s.name, s.place.undefined.weak);
                            }
                        }
                    }
                    continue;
                }
                for (x.object.symbols) |s| switch (s.place) {
                    .undefined => |u| if (s.name.len != 0) try n.find(queue, x, s.name, u.weak),
                    else => {},
                };
            }
        }
    }

    fn find(n: *Natives, queue: anytype, x: Loaded, name: S, weak: bool) anyerror!void {
        if (n.defined.contains(name) or n.outside.contains(name)) return;
        if (x.object.format == .coff and mem.eql(u8, name, "_tls_index")) return;
        if (x.object.format == .elf and x.object.machine == .x86_64 and mem.eql(u8, name, "__tls_get_addr")) return;
        // In every descriptor. The image writes its own (`codegen/macho_threads.zig`).
        if (x.object.format == .macho and mem.eql(u8, name, "__tlv_bootstrap")) return;
        const apple = queue.out.target.? == .apple_arm64;
        const plain: ?S = if (apple) (if (name.len > 1 and name[0] == '_') name[1..] else null) else name;
        // Rust's own files come first for a linker.
        const own = plain orelse try mem.concat(n.a, u8, &.{ "\x01", name });
        if (try assembly.provided(queue, own, 1)) |s| return n.outside.put(n.a, name, switch (s) {
            .function => |id| .{ .function = id },
            .data => |home| if (home.global)
                .{ .global = home.offset }
            else
                return n.refuse(queue, error.GapObjectSymbol, n.members.items[x.member].name, name),
            .external => |sym| .{ .import = sym },
            .item => unreachable,
        });
        if (n.index.get(name)) |id| return n.take(queue, id);
        // C++'s ABI asks only for an address that no other image has. Its content is nobody's.
        if (mem.eql(u8, name, if (apple) "___dso_handle" else "__dso_handle")) {
            return n.defined.put(n.a, name, .{ .common = .{ .size = 8, .alignment = 8 } });
        }
        // A linker makes these up.
        for ([_]S{ "_GLOBAL_OFFSET_TABLE_", "__mh_execute_header" }) |made| {
            if (mem.eql(u8, name, made)) {
                return n.refuse(queue, error.GapObjectSymbol, n.members.items[x.member].name, name);
            }
        }
        if (mem.startsWith(u8, name, "section$") or mem.startsWith(u8, name, "segment$")) {
            return n.refuse(queue, error.GapObjectSymbol, n.members.items[x.member].name, name);
        }
        const c = if (x.object.format == .coff)
            mem.cutPrefix(u8, name, "__imp_") orelse name
        else
            plain orelse try mem.concat(n.a, u8, &.{ "\x01", name });
        // The program may know in which library it is.
        const module = &queue.out.module;
        for (module.extern_syms.items, 0..) |known, i| {
            const import = try ssa.Import.parse(known);
            if (import.library == null or import.fromHost() or !import.found()) continue;
            const matches = if (x.object.format == .coff)
                mem.eql(u8, import.symbol(), c)
            else if (import.literal()) |lit|
                mem.eql(u8, lit, name)
            else if (apple)
                plain != null and mem.eql(u8, import.name, plain.?)
            else
                mem.eql(u8, import.name, name);
            if (matches) {
                if (@import("devirt.zig").isLoaderSymbol(c)) queue.native_loader_import = true;
                return n.outside.put(n.a, name, .{ .import = @intCast(i) });
            }
        }
        const encoded = @import("dispatch.zig").encodeImport(n.a, null, c) catch |err| switch (err) {
            error.GapForeignName => return n.refuse(queue, error.GapObjectSymbol, n.members.items[x.member].name, name),
            else => return err,
        };
        if (@import("devirt.zig").isLoaderSymbol(c)) queue.native_loader_import = true;
        const sym = try module.internExternSym(
            queue.a,
            if (weak) try mem.concat(n.a, u8, &.{ encoded, "?" }) else encoded,
        );
        try n.outside.put(n.a, name, .{ .import = sym });
    }

    /// Gives everything its place, after the last global of the program and before its thread-locals. The addresses
    /// that the new globals hold are in the result: the module takes them in order with its own.
    pub fn place(n: *Natives, queue: anytype) ![]const ssa.DataPointer {
        if (n.loaded.items.len == 0) return &.{};
        const module = &queue.out.module;
        var pointers: ArrayList(ssa.DataPointer) = .empty;
        var code: ArrayList(u8) = .empty;
        // The code first, so that what a debugger shows starts with it.
        for (n.loaded.items) |x| {
            for (x.object.sections, x.homes) |s, *home| {
                if (s.kind == .descriptors) home.* = .{ .descriptors = try n.described(queue, x, s) };
            }
        }
        for ([_]bool{ true, false }) |first| {
            for (n.loaded.items) |x| {
                for (x.object.sections, x.homes) |s, *home| {
                    if (home.* == .discarded or home.* == .descriptors) continue;
                    if (s.tls and s.kind != .ignored) {
                        if (!first) continue;
                        home.* = if (x.object.format == .macho)
                            .described
                        else
                            .{ .thread = try n.thread(queue, x, s, 0, s.size) };
                        continue;
                    }
                    switch (s.kind) {
                        .ignored, .descriptors => {},
                        .code, .constant => if (first == (s.kind == .code)) {
                            if (s.kind == .constant and holds(s)) {
                                home.* = .{ .global = try piece(
                                    queue,
                                    try module.addGlobal(queue.a, s.bytes, @max(8, s.alignment)),
                                    s.alignment,
                                ) };
                                continue;
                            }
                            const at = mem.alignForward(usize, code.items.len, @max(4, s.alignment));
                            if (at >= ssa.NONE or s.size > ssa.NONE - at) return error.GapObjectSection;
                            try code.appendNTimes(n.a, 0, at - code.items.len);
                            try code.appendSlice(n.a, s.bytes);
                            home.* = .{ .code = math.cast(u32, at) orelse
                                return n.refuse(
                                    queue,
                                    error.GapObjectSection,
                                    n.members.items[x.member].name,
                                    "too large",
                                ) };
                        },
                        .start, .stop => if (first) {
                            var addresses: usize = 0;
                            for (s.relocations) |r| addresses += @intFromBool(r.kind == .pointer and r.at % 8 == 0);
                            if (s.size != addresses * 8 or s.relocations.len != addresses) {
                                return n.refuse(queue, error.InvalidObject, n.members.items[x.member].name, s.name);
                            }
                            const at = try piece(
                                queue,
                                try module.addGlobal(queue.a, s.bytes, @max(8, s.alignment)),
                                s.alignment,
                            );
                            home.* = .{ .global = at };
                            try queue.sections.natives.append(queue.a, .{
                                .at = at,
                                .count = @intCast(addresses),
                                .priority = s.priority,
                                .stop = s.kind == .stop,
                            });
                        },
                        .data => if (first) {
                            home.* = .{ .global = try piece(
                                queue,
                                try module.addGlobal(queue.a, s.bytes, @max(8, s.alignment)),
                                s.alignment,
                            ) };
                        },
                        .zero => if (first) {
                            home.* = .{ .global = try n.zeros(queue, s.size, s.alignment) };
                        },
                    }
                }
            }
        }
        const Native = @import("sections.zig").Sections.Native;
        mem.sort(Native, queue.sections.natives.items, {}, Native.less);
        for (n.defined.values()) |*d| switch (d.*) {
            .common => |*c| c.at = try n.zeros(queue, c.size, c.alignment),
            .symbol => {},
        };
        if (code.items.len == 0) try code.appendNTimes(n.a, 0, 4);
        try code.appendNTimes(n.a, 0, mem.alignForward(usize, code.items.len, 4) - code.items.len);

        var link: Link = .{ .n = n, .code = code, .anchor = undefined };
        const machine = try queue.a.create(ssa.Machine);
        const signature: @import("../types/ty.zig").FnShape = .{ .term = try queue.ts.list(&.{.of(.ty, .unit)}) };
        machine.* = .{ .code = &.{}, .alignment = page, .refs = &.{}, .frame = 0 };
        const key = try assembly.register(queue, machine, signature, 1);
        const id = queue.ids.get(key).?.id;
        // Data names the code by an import that the code defines.
        link.anchor = try module.internExternSym(queue.a, "\x01archives");
        try module.definitions.append(queue.a, .{
            .sym = link.anchor,
            .at = .{ .code = .{ .function = id, .offset = 0 } },
        });

        for (n.loaded.items) |x| {
            for (x.object.sections, x.homes, 0..) |s, home, index| {
                for (s.relocations) |r| {
                    if (home == .discarded or home == .descriptors) continue;
                    const before_fields = link.fields.items.len;
                    const made = if (home == .thread or home == .described)
                        link.first(queue, x, @intCast(index), r)
                    else if (x.object.machine == .x86_64)
                        link.intel(queue, x, home, r, &pointers)
                    else
                        link.apply(queue, x, home, r, &pointers);
                    made catch |err| {
                        if (queue.out.said.fault != null) return err;
                        const what = switch (r.target) {
                            .symbol => |i| x.object.symbols[i].name,
                            .section => |to| x.object.sections[to.index].name,
                        };
                        return n.refuse(
                            queue,
                            err,
                            n.members.items[x.member].name,
                            try std.fmt.allocPrint(n.a, "{s} ({d}) of {s} in {s}", .{
                                if (x.object.machine == .x86_64)
                                    object.relocationName(x.object.format, r.number)
                                else
                                    @tagName(r.kind),
                                r.number,
                                what,
                                s.name,
                            }),
                        );
                    };
                    for (link.fields.items[before_fields..]) |*f| {
                        f.origin = .{
                            .member = n.members.items[x.member].name,
                            .relocation = object.relocationName(x.object.format, r.number),
                        };
                    }
                }
            }
        }
        machine.code = link.code.items;
        machine.refs = link.refs.items;
        machine.fields = link.fields.items;
        for (n.given.items) |g| {
            try module.definitions.append(queue.a, .{ .sym = g.sym, .at = switch (try n.named(g.name)) {
                .code => |at| .{ .code = .{ .function = id, .offset = at } },
                .global => |at| .{ .global = at },
                .function, .import, .absolute, .thread, .tls_index => return n.refuse(
                    queue,
                    error.GapObjectSymbol,
                    g.name,
                    "it has no place of its own",
                ),
            } });
        }
        mem.sortUnstable(ssa.DataPointer, pointers.items, {}, before);
        return pointers.items;
    }

    /// The number of a new thread-local that starts as this part of the section.
    fn thread(n: *Natives, queue: anytype, x: Loaded, s: object.Section, begin: u64, size: u64) !u32 {
        if (size > ssa.NONE - 8) return n.refuse(queue, error.GapObjectSection, n.members.items[x.member].name, s.name);
        const pool = &queue.pool;
        const bytes = if (s.kind == .zero) blk: {
            const all = try n.a.alloc(u8, @intCast(size));
            @memset(all, 0);
            break :blk all;
        } else s.bytes[@intCast(begin)..][0..@intCast(size)];
        // An address in the section has no more than what divides its distance from the start.
        const alignment: u32 = if (begin == 0)
            s.alignment
        else
            @intCast(@min(s.alignment, @as(u64, 1) << @intCast(@ctz(begin))));
        const number: u32 = @intCast(pool.thread_images.items.len + pool.native_threads.items.len);
        const loaded = for (s.relocations) |r| {
            if (r.at >= begin and r.at < begin + size) break true;
        } else false;
        try pool.native_threads.append(pool.allocator, .{ .bytes = bytes, .alignment = alignment, .linked = loaded });
        return number;
    }

    /// Makes a thread-local for each descriptor of a Mach-O file. Code asks a descriptor for the address, so each has
    /// to be a thread-local of its own. One ends where the next of its section starts.
    fn described(n: *Natives, queue: anytype, x: Loaded, s: object.Section) ![]const u32 {
        const bad = error.InvalidObject;
        const name = n.members.items[x.member].name;
        if (s.size % 24 != 0) return n.refuse(queue, bad, name, s.name);
        const Start = struct { section: u32, offset: u64 };
        const starts = try n.a.alloc(?Start, @intCast(s.size / 24));
        @memset(starts, null);
        for (s.relocations) |r| {
            if (r.kind != .pointer or r.at % 8 != 0) return n.refuse(queue, bad, name, s.name);
            // The first word is the loader's function, and nothing tells the second.
            if (r.at % 24 == 0) continue;
            if (r.at % 24 != 16 or r.addend < 0) return n.refuse(queue, bad, name, s.name);
            const at: Start = switch (r.target) {
                .section => |to| .{ .section = to.index, .offset = to.offset + @as(u64, @intCast(r.addend)) },
                .symbol => |i| switch (x.object.symbols[i].place) {
                    .section => |to| .{ .section = to.index, .offset = to.offset + @as(u64, @intCast(r.addend)) },
                    else => return n.refuse(queue, bad, name, x.object.symbols[i].name),
                },
            };
            const home = x.object.sections[at.section];
            if (!home.tls or at.offset > home.size) return n.refuse(queue, bad, name, home.name);
            starts[r.at / 24] = at;
        }
        const numbers = try n.a.alloc(u32, starts.len);
        for (starts, numbers) |start, *number| {
            const at = start orelse return n.refuse(queue, bad, name, s.name);
            const home = x.object.sections[at.section];
            var end = home.size;
            for (starts) |other| {
                if (other) |o| {
                    if (o.section == at.section and o.offset > at.offset) {
                        end = @min(end, o.offset);
                    }
                }
            }
            number.* = try n.thread(queue, x, home, at.offset, end - at.offset);
            try n.parts.append(n.a, .{
                .member = x.member,
                .section = at.section,
                .begin = at.offset,
                .end = end,
                .number = number.*,
            });
        }
        return numbers;
    }

    /// Symbols can overlap or lack sizes. The section is the allocation.
    pub fn describe(n: *const Natives, log: *@import("../../ir/explain.zig").Explanation) !void {
        var spans: ArrayList(@import("../../ir/explain.zig").Explanation.Span) = .empty;
        for (n.loaded.items) |x| {
            for (x.object.sections, x.homes) |s, home| {
                if (home != .global) continue;
                try spans.append(n.a, .{
                    .at = home.global,
                    .len = @intCast(s.size),
                    .alignment = @max(8, s.alignment),
                    .global = true,
                    .kind = if (s.kind == .constant) .data else .shared,
                    .def = s.name,
                });
            }
        }
        for (n.defined.keys(), n.defined.values()) |name, d| {
            if (d == .common) {
                const c = d.common;
                try spans.append(n.a, .{
                    .at = c.at,
                    .len = @intCast(c.size),
                    .alignment = @max(8, c.alignment),
                    .global = true,
                    .kind = .shared,
                    .def = name,
                });
            }
        }
        log.spans = spans.items;
    }

    fn zeros(_: *Natives, queue: anytype, size: u64, alignment: u32) !u32 {
        const module = &queue.out.module;
        const at = try module.addGlobal(queue.a, &.{}, @max(8, alignment));
        if (size > ssa.NONE - at) return error.GlobalsTooLarge;
        try module.globals.appendNTimes(queue.a, 0, @intCast(size));
        return piece(queue, at, alignment);
    }

    /// The last thing in the globals. Compiled C has every address in it as a number, so all of it stays.
    fn piece(queue: anytype, at: u32, alignment: u32) !u32 {
        const module = &queue.out.module;
        try module.pieces.append(queue.a, .{
            .at = at,
            .len = @intCast(module.globals.items.len - at),
            .alignment = @max(8, alignment),
            .global = true,
            .kept = true,
            .writable = true,
        });
        return at;
    }

    fn named(n: *Natives, name: S) !Place {
        if (n.defined.get(name)) |d| switch (d) {
            .common => |c| return .{ .global = c.at },
            .symbol => |s| {
                const x = n.loaded.items[s.loaded];
                return n.local(x, x.object.symbols[s.index]);
            },
        };
        return switch (n.outside.get(name) orelse return error.GapObjectSymbol) {
            inline else => |v, tag| @unionInit(Place, @tagName(tag), v),
        };
    }

    fn local(_: *Natives, x: Loaded, s: object.Symbol) !Place {
        return switch (s.place) {
            .section => |at| section(x, at.index, at.offset),
            .absolute => |value| .{ .absolute = value },
            .undefined, .common => error.GapObjectSymbol,
        };
    }

    fn section(x: Loaded, index: u32, offset: u64) !Place {
        const more = math.cast(u32, offset) orelse return error.InvalidObject;
        return switch (x.homes[index]) {
            .none, .discarded, .described => error.GapObjectSection,
            .descriptors => |numbers| if (more % 24 == 0 and more / 24 < numbers.len)
                .{ .thread = .{ .number = numbers[more / 24], .offset = 0 } }
            else
                error.InvalidObject,
            .thread => |number| .{ .thread = .{ .number = number, .offset = more } },
            .code => |at| .{ .code = at + more },
            .global => |at| .{ .global = at + more },
        };
    }

    fn target(n: *Natives, x: Loaded, t: object.Relocation.Target) !Place {
        return switch (t) {
            .section => |at| section(x, at.index, at.offset),
            .symbol => |i| {
                const s = x.object.symbols[i];
                // The definition that won may be another member's.
                return if (s.global or s.place == .undefined) n.named(s.name) else n.local(x, s);
            },
        };
    }
};

/// Whether the loader has to write into the section.
fn holds(s: object.Section) bool {
    for (s.relocations) |r| if (r.kind == .pointer) return true;
    return false;
}

fn before(_: void, x: ssa.DataPointer, y: ssa.DataPointer) bool {
    return x.at < y.at;
}

fn moved(at: u32, addend: i64) !u32 {
    return math.cast(u32, @as(i64, at) + addend) orelse error.GapObjectRelocation;
}

const Link = struct {
    n: *Natives,
    code: ArrayList(u8),
    refs: ArrayList(ssa.Machine.Ref) = .empty,
    anchor: u32,
    fields: ArrayList(ssa.Machine.Field) = .empty,
    /// Jumps to imports: a call reaches only what is near.
    stubs: std.AutoHashMapUnmanaged(u32, u32) = .empty,

    callbacks: std.AutoHashMapUnmanaged(u32, u32) = .empty,
    resolver: ?u32 = null,
    slots: std.AutoHashMapUnmanaged(Field.Target, u32) = .empty,

    const Field = ssa.Machine.Field;

    fn intelTarget(l: *Link, module: *ssa.Module, to: Place) !Field.Target {
        return switch (to) {
            .code => |v| .{ .code = v },
            .global => |v| .{ .global = v },
            .absolute => |v| .{ .absolute = v },
            .thread => |v| .{ .thread = .{ .number = v.number, .offset = v.offset } },
            .tls_index => .tls_index,
            .import => |sym| .{ .symbol = sym },
            .function => |id| blk: {
                // Keep callbacks live through function pruning and renumbering.
                const slot = try l.callbacks.getOrPut(l.n.a, id);
                if (!slot.found_existing) {
                    const name = try std.fmt.allocPrint(l.n.a, "\x01archives.{d}", .{id});
                    slot.value_ptr.* = try module.internExternSym(l.n.a, name);
                    try module.definitions.append(l.n.a, .{
                        .sym = slot.value_ptr.*,
                        .at = .{ .code = .{ .function = id, .offset = 0 } },
                    });
                }
                break :blk .{ .symbol = slot.value_ptr.* };
            },
        };
    }

    fn intel(
        l: *Link,
        queue: anytype,
        x: Loaded,
        home: Loaded.Home,
        r: object.Relocation,
        pointers: *ArrayList(ssa.DataPointer),
    ) !void {
        const module = &queue.out.module;
        const sym = x.object.symbols[r.target.symbol];
        const win = x.object.format == .coff;
        const data = home == .global;
        const at = r.at + switch (home) {
            .global, .code => |v| v,
            .none, .discarded, .thread, .descriptors, .described => return error.GapObjectSection,
        };
        const to: Place = if (sym.place == .undefined and win and mem.eql(u8, sym.name, "_tls_index"))
            .tls_index
        else if (sym.place == .undefined and !win and mem.eql(u8, sym.name, "__tls_get_addr")) blk: {
            // Local descriptors hold the displacement from FS:0. The local dynamic
            // base is FS:0 itself, with DTPOFF measured from that same point.
            if (l.resolver == null) {
                l.resolver = math.cast(u32, l.code.items.len) orelse return error.GapObjectSection;
                try l.code.appendSlice(l.n.a, "\x64\x48\x8b\x04\x25\x00\x00\x00\x00\x48\x03\x07\xc3");
            }
            break :blk .{ .code = l.resolver.? };
        } else try l.n.target(x, r.target);
        var target = try l.intelTarget(module, to);
        const kind: Field.Kind = switch (r.kind) {
            inline .pointer, .signed32, .unsigned32, .rva, .secrel, .section, .tpoff64 => |_, tag| @field(
                Field.Kind,
                @tagName(tag),
            ),
            .distance => |w| if (w == 4) .pc32 else .pc64,
            .slot_distance, .tlsgd, .tlsld, .gottpoff => .pc32,
            .tpoff32, .dtpoff32 => .tpoff32,
            .difference, .branch, .page, .low, .slot_page, .slot_low => return error.GapObjectRelocation,
            .thread_page,
            .thread_low,
            .distance_upper,
            .distance_lower,
            .distance_high,
            .distance_low,
            .nothing,
            => return error.GapObjectRelocation,
        };
        const tls = r.kind == .tlsgd or r.kind == .tlsld or r.kind == .gottpoff or kind == .tpoff32 or kind == .tpoff64;
        if (tls != (to == .thread) and !(to == .thread and (kind == .secrel or kind == .section))) {
            return error.GapObjectRelocation;
        }
        if (r.kind == .gottpoff or
            r.kind == .tlsgd or
            r.kind == .tlsld or
            (r.kind == .slot_distance and to != .import))
        {
            const slot = try l.slots.getOrPut(l.n.a, if (r.kind == .tlsld) .{ .absolute = 0 } else target);
            if (!slot.found_existing) {
                slot.value_ptr.* = try module.addGlobal(l.n.a, &@as([8]u8, @splat(0)), 8);
                if (r.kind != .tlsld) {
                    try l.fields.append(l.n.a, .{
                        .at = slot.value_ptr.*,
                        .data = true,
                        .kind = if (tls) .tpoff64 else .pointer,
                        .target = target,
                        .addend = 0,
                    });
                }
            }
            target = .{ .global = slot.value_ptr.* };
        } else if (to == .import and r.kind != .slot_distance and !(win and mem.startsWith(u8, sym.name, "__imp_"))) {
            if (kind == .pointer and data) {
                if (win and r.addend != 0) return error.GapObjectRelocation;
                @memset(module.globals.items[at..][0..8], 0);
                try pointers.append(l.n.a, .{
                    .at = at,
                    .target = .{ .external = .{
                        .sym = to.import,
                        .distance = math.cast(i32, r.addend) orelse return error.GapObjectRelocation,
                    } },
                });
                return;
            }
            if (kind != .pc32 or data or at == 0 or (l.code.items[at - 1] != 0xe8 and l.code.items[at - 1] != 0xe9)) {
                return error.GapObjectRelocation;
            }
            // A tail jump through the import slot preserves all C arguments.
            const jump_slot = try l.stubs.getOrPut(l.n.a, to.import);
            if (!jump_slot.found_existing) {
                const pos = math.cast(u32, l.code.items.len) orelse return error.GapObjectSection;
                if (pos > ssa.NONE - 6) return error.GapObjectSection;
                jump_slot.value_ptr.* = pos;
                try l.code.appendSlice(l.n.a, "\xff\x25\x00\x00\x00\x00");
                try l.fields.append(l.n.a, .{
                    .at = pos + 2,
                    .data = false,
                    .kind = .pc32,
                    .target = target,
                    .addend = -4,
                });
            }
            target = .{ .code = jump_slot.value_ptr.* };
        }
        try l.fields.append(l.n.a, .{ .at = at, .data = data, .kind = kind, .target = target, .addend = r.addend });
    }

    fn word(l: *Link, at: u32) *[4]u8 {
        return l.code.items[at..][0..4];
    }

    fn ref(l: *Link, at: u32, kind: @FieldType(ssa.Machine.Ref, "kind"), part: ssa.Machine.Ref.Part) !void {
        try l.refs.append(l.n.a, .{ .at = at, .kind = kind, .part = part });
    }

    /// What a pointer in data holds.
    fn address(l: *Link, to: Place, addend: i64) !@FieldType(ssa.DataPointer, "target") {
        const distance = math.cast(i32, addend) orelse return error.GapObjectRelocation;
        return switch (to) {
            .code => |offset| .{ .external = .{
                .sym = l.anchor,
                .distance = math.cast(i32, try moved(offset, addend)) orelse return error.GapObjectRelocation,
            } },
            .global => |offset| .{ .global = try moved(offset, addend) },
            .function => |id| if (distance == 0) .{ .function = id } else error.GapObjectRelocation,
            .import => |sym| .{ .external = .{ .sym = sym, .distance = distance } },
            .absolute, .thread, .tls_index => error.GapObjectRelocation,
        };
    }

    /// An address among the first values of thread-locals. The loader writes it once, and each thread copies it.
    fn first(l: *Link, queue: anytype, x: Loaded, index: u32, r: object.Relocation) !void {
        const s = x.object.sections[index];
        if (r.kind != .pointer) return error.GapObjectRelocation;
        // What the import table holds has an address too, but no data asks for it.
        if (r.target == .symbol and
            x.object.format == .coff and
            mem.startsWith(u8, x.object.symbols[r.target.symbol].name, "__imp_"))
        {
            return error.GapObjectRelocation;
        }
        const number: u32, const begin: u64, const end: u64 = switch (x.homes[index]) {
            .thread => |number| .{ number, 0, s.size },
            .described => for (l.n.parts.items) |p| {
                if (p.member == x.member and p.section == index and r.at >= p.begin and r.at < p.end) {
                    break .{ p.number, p.begin, p.end };
                }
            } else return error.GapObjectSection,
            else => unreachable,
        };
        const pool = &queue.pool;
        const at = math.cast(u32, r.at - begin) orelse return error.GapObjectSection;
        if (at % 8 != 0 or r.at + 8 > end or s.alignment < 8) return error.GapObjectRelocation;
        try pool.thread_pointers.append(pool.allocator, .{
            .number = number,
            .pointer = .{ .at = at, .target = try l.address(try l.n.target(x, r.target), r.addend) },
        });
    }

    fn apply(
        l: *Link,
        queue: anytype,
        x: Loaded,
        home: Loaded.Home,
        r: object.Relocation,
        pointers: *ArrayList(ssa.DataPointer),
    ) !void {
        const to = try l.n.target(x, r.target);
        const module = &queue.out.module;
        switch (home) {
            .none, .discarded, .thread, .descriptors, .described => return error.GapObjectSection,
            .global => |start| {
                const at = start + r.at;
                switch (r.kind) {
                    .pointer => {
                        const pointer: ssa.DataPointer = .{ .at = at, .target = try l.address(to, r.addend) };
                        // The writer of the image adds nothing to what is there.
                        @memset(module.globals.items[at..][0..8], 0);
                        try pointers.append(l.n.a, pointer);
                    },
                    .distance, .difference => {
                        const start_of: u32, const width: u8 = switch (r.kind) {
                            .distance => |w| .{ at, w },
                            .difference => |d| .{ switch (try l.n.target(x, d.from)) {
                                .global => |offset| offset,
                                else => return error.GapObjectRelocation,
                            }, d.width },
                            else => unreachable,
                        };
                        if (to != .global) return error.GapObjectRelocation;
                        try put(module.globals.items[at..], width, @as(i64, to.global) + r.addend - start_of);
                    },
                    else => return error.GapObjectRelocation,
                }
            },
            .code => |start| {
                const at = start + r.at;
                const w = mem.readInt(u32, l.word(at), .little);
                switch (r.kind) {
                    .branch => switch (to) {
                        .code => |offset| try l.jump(at, try moved(offset, r.addend)),
                        .function => |id| if (r.addend == 0)
                            try l.ref(at, .{ .call = id }, .site)
                        else
                            return error.GapObjectRelocation,
                        .import => |sym| if (r.addend == 0)
                            try l.jump(at, try l.stub(sym))
                        else
                            return error.GapObjectRelocation,
                        .global, .absolute, .thread, .tls_index => return error.GapObjectRelocation,
                    },
                    .page, .low => {
                        const low = r.kind == .low;
                        const part: ssa.Machine.Ref.Part = if (low) .low else .page;
                        switch (to) {
                            .code => |offset| mem.writeInt(
                                u32,
                                l.word(at),
                                enc.half(w, low, at, try moved(offset, r.addend)) orelse
                                    return error.GapObjectRelocation,
                                .little,
                            ),
                            .global => |offset| try l.ref(at, .{ .global = try moved(offset, r.addend) }, part),
                            .function => |id| if (r.addend == 0)
                                try l.ref(at, .{ .function = id }, part)
                            else
                                return error.GapObjectRelocation,
                            .import, .absolute, .thread, .tls_index => return error.GapObjectRelocation,
                        }
                    },
                    .slot_page, .slot_low => {
                        if (r.addend != 0) return error.GapObjectRelocation;
                        const low = r.kind == .slot_low;
                        const part: ssa.Machine.Ref.Part = if (low) .low else .page;
                        // What is in the image needs no slot: the load of the address becomes an addition to it.
                        if (to != .import and low) {
                            if (w & 0xFFC0_0000 != 0xF940_0000) return error.GapObjectRelocation;
                            mem.writeInt(u32, l.word(at), 0x9100_0000 | (w & 0x3FF), .little);
                        }
                        switch (to) {
                            .code => |offset| {
                                const now = mem.readInt(u32, l.word(at), .little);
                                mem.writeInt(
                                    u32,
                                    l.word(at),
                                    enc.half(now, low, at, offset) orelse return error.GapObjectRelocation,
                                    .little,
                                );
                            },
                            .global => |offset| try l.ref(at, .{ .global = offset }, part),
                            .function => |id| try l.ref(at, .{ .function = id }, part),
                            .import => |sym| try l.ref(at, .{ .external = sym }, part),
                            .absolute, .thread, .tls_index => return error.GapObjectRelocation,
                        }
                    },
                    .distance, .difference => {
                        const start_of: u32, const width: u8 = switch (r.kind) {
                            .distance => |bytes| .{ at, bytes },
                            .difference => |d| .{ switch (try l.n.target(x, d.from)) {
                                .code => |offset| offset,
                                else => return error.GapObjectRelocation,
                            }, d.width },
                            else => unreachable,
                        };
                        if (to != .code) return error.GapObjectRelocation;
                        try put(l.code.items[at..], width, @as(i64, to.code) + r.addend - start_of);
                    },
                    .thread_page,
                    .thread_low,
                    .distance_upper,
                    .distance_lower,
                    .distance_high,
                    .distance_low,
                    .nothing,
                    => {
                        if (to != .thread) return error.GapObjectRelocation;
                        const register = w >> 5 & 31;
                        const new: u32, const part: ssa.Machine.Ref.Part = switch (r.kind) {
                            .thread_page => .{ w, .page },
                            .distance_high => .{
                                if (w & 0x7FC0_0000 == 0x1140_0000) w else return error.GapObjectRelocation,
                                .high,
                            },
                            .distance_low => .{ w, .low },
                            // The load of the descriptor's address becomes an addition to its page.
                            .thread_low => .{
                                if (w & 0xFFC0_0000 == 0xF940_0000)
                                    0x9100_0000 | (w & 0x3FF)
                                else
                                    return error.GapObjectRelocation,
                                .low,
                            },
                            // `movz` and `movk`. The load may go to another register, which is free after the call that
                            // is left out. Where no call follows, it goes to its own.
                            .distance_upper => .{
                                if (w & 0x9F00_0000 == 0x9000_0000)
                                    0xD2A0_0000 | (w & 31)
                                else
                                    return error.GapObjectRelocation,
                                .upper,
                            },
                            .distance_lower => .{
                                if (w & 0xFFC0_0000 == 0xF940_0000 and (r.number == 563 or register == w & 31))
                                    0xF280_0000 | register
                                else
                                    return error.GapObjectRelocation,
                                .lower,
                            },
                            else => {
                                mem.writeInt(u32, l.word(at), enc.NOP, .little);
                                return;
                            },
                        };
                        mem.writeInt(u32, l.word(at), new, .little);
                        const offset = try moved(to.thread.offset, r.addend);
                        // The address is the descriptor's, which knows only the start.
                        if ((r.kind == .thread_page or r.kind == .thread_low) and offset != 0) {
                            return error.GapObjectRelocation;
                        }
                        try l.ref(at, .{ .thread = .{ .number = to.thread.number, .offset = offset } }, part);
                    },
                    else => return error.GapObjectRelocation,
                }
            },
        }
    }

    fn jump(l: *Link, at: u32, to: u32) !void {
        const w = mem.readInt(u32, l.word(at), .little);
        const delta = @divExact(@as(i64, to) - at, 4);
        mem.writeInt(
            u32,
            l.word(at),
            enc.relink(w, math.cast(i26, delta) orelse return error.GapObjectRelocation),
            .little,
        );
    }

    /// The four instructions put the address into x16, which a call may change.
    fn stub(l: *Link, sym: u32) !u32 {
        const slot = try l.stubs.getOrPut(l.n.a, sym);
        if (slot.found_existing) return slot.value_ptr.*;
        const at: u32 = @intCast(l.code.items.len);
        slot.value_ptr.* = at;
        for ([_]u32{ enc.NOP, enc.NOP, enc.NOP, enc.NOP, 0xD61F_0200 }) |w| {
            try l.code.appendSlice(l.n.a, &@as([4]u8, @bitCast(mem.nativeToLittle(u32, w))));
        }
        try l.refs.append(l.n.a, .{ .at = at, .register = 16, .kind = .{ .external = sym } });
        return at;
    }
};

fn put(to: []u8, width: u8, value: i64) !void {
    switch (width) {
        4 => mem.writeInt(i32, to[0..4], math.cast(i32, value) orelse return error.GapObjectRelocation, .little),
        8 => mem.writeInt(i64, to[0..8], value, .little),
        else => return error.GapObjectRelocation,
    }
}
