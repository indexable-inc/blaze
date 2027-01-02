//! What a program's own crates say, piece by piece, in a form that two runs can compare: which definition is which, and
//! a digest of each part that `types/reads.zig` can name. A digest has no place, offset or number of its run in it, and
//! no comment, so an edit changes those of the items that it is in and no others.
//!
//! Each item is read once, by an exhaustive walk of its nodes: a field that a node gets later is in the digest unless
//! its type is new, which does not compile here.
const std = @import("std");
const ids = @import("ids.zig");
const tree = @import("syntax/tree.zig");
const defs = @import("names/defs.zig");
const Crate = @import("names/crate.zig").Crate;
const Attrs = @import("names/attrs.zig").Attrs;
const Part = @import("types/reads.zig").Part;
const Bucket = @import("types/reads.zig").Bucket;
const SelfKey = @import("types/query.zig").SelfKey;
const IndexKey = @import("items/index.zig").Key;
const CrateScope = @import("types/portable.zig").CrateScope;
const Database = @import("session.zig").Database;
const Team = @import("../fast/team.zig").Team;
const IdMap = @import("map.zig").Map;
const Sink = @import("types/digest.zig").Quick;
const Def = ids.Def;
const Place = defs.Place;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const meta = std.meta;

pub const parts = std.enums.values(Part).len;

pub const Facts = struct {
    db: *Database,
    /// How many crates are below the program's own, and how many definitions.
    crates: usize,
    below: usize,
    /// By position among the program's own definitions. Of two runs, the same definition has the same one here, and
    /// two definitions of one run never do.
    names: []const u128,
    /// By position and `Part`.
    digests: []const u128,

    /// `a` keeps the answer.
    pub fn read(a: A, backing: A, db: *Database, team: Team) A.Error!Facts {
        const crates = if (db.base) |b| b.offsets.len else 0;
        const below = if (db.base) |b| b.definitions.len else 0;
        const count = db.definitions.len - below;
        const names = try a.alloc(u128, count);
        const digests = try a.alloc(u128, count * parts);
        @memset(digests, 0);
        const f: Facts = .{ .db = db, .crates = crates, .below = below, .names = names, .digests = digests };
        {
            var arena: heap.ArenaAllocator = .init(backing);
            defer arena.deinit();
            var naming: Naming = .{
                .a = arena.allocator(),
                .f = &f,
                .names = names,
                .states = try arena.allocator().alloc(Naming.State, count),
            };
            @memset(naming.states, .new);
            @memset(names, 0);
            for (db.definitions[below..]) |d| {
                if (d != Def.none) {
                    _ = try naming.name(d);
                }
            }
        }
        const homes = try backing.alloc(u32, count);
        defer backing.free(homes);
        @memset(homes, none);
        const lanes = try backing.alloc(heap.ArenaAllocator, team.size());
        defer backing.free(lanes);
        for (lanes) |*l| l.* = .init(backing);
        defer for (lanes) |*l| l.deinit();
        var shared: Shared = .{ .f = &f, .digests = digests, .homes = homes, .lanes = lanes };
        team.each(count, &shared, Shared.one);
        if (shared.failed.load(.monotonic)) return error.OutOfMemory;
        try f.inherit(digests, homes, db.definitions[below..]);
        return f;
    }

    /// The parts of those in `list`, a rising row, that are no items.
    fn inherit(f: *const Facts, digests: []u128, homes: []u32, list: []const Def) A.Error!void {
        const named: Named = .{ .f = f };
        // What no node names, such as a constructor, belongs to what is around it. A parent comes first.
        for (list) |d| {
            const i = f.position(d) orelse continue;
            const c = f.db.crates.unkept[d.crate];
            if (item(c, d)) continue;
            if (homes[i] == none) {
                const p = c.column(d, .parent);
                const at = f.position(p).?;
                homes[i] = if (item(c, p)) @intCast(at * parts + @backingInt(Part.shell)) else homes[at];
                var out: Sink = .{};
                out.wide(digests[homes[i]]);
                try f.scalars(&out, named, d, d);
                digests[homes[i]] = out.end();
            }
        }
        for (list) |d| {
            if (d != Def.none and !item(f.db.crates.unkept[d.crate], d)) {
                const i = f.position(d).?;
                digests[i * parts + @backingInt(Part.shell)] = digests[homes[i]];
                digests[i * parts + @backingInt(Part.body)] = digests[homes[i]];
            }
        }
    }

    /// Reads the functions `edited` again, whose bodies are new, with all that lies in them, and what lies in `around`. `digests`
    /// are its own. Gives the parts that say something else now, by position times `parts`.
    pub fn again(
        f: *const Facts,
        a: A,
        backing: A,
        digests: []u128,
        edited: []const Def,
        around: []const Def,
    ) A.Error![]const u32 {
        debug.assert(f.digests.ptr == digests.ptr);
        var all: ArrayList(Def) = .empty;
        for (edited) |d| try within(a, f.db.crates.unkept[d.crate], d, &all);
        const nested = all.items;
        mem.sort(Def, nested, {}, struct {
            fn before(_: void, x: Def, y: Def) bool {
                return if (x.crate != y.crate) x.crate < y.crate else x.index < y.index;
            }
        }.before);
        const homes = try backing.alloc(u32, f.names.len);
        defer backing.free(homes);
        for (nested) |d| homes[f.position(d).?] = none;
        const old = try a.alloc([parts]u128, edited.len + nested.len);
        for ([_][]const Def{ edited, nested }, [_]usize{ 0, edited.len }) |list, from| {
            for (list, old[from..][0..list.len]) |d, *to| to.* = digests[f.position(d).? * parts ..][0..parts].*;
        }
        var lane: [1]heap.ArenaAllocator = .{.init(backing)};
        defer lane[0].deinit();
        var shared: Shared = .{ .f = f, .digests = digests, .homes = homes, .lanes = &lane };
        for ([_][]const Def{ edited, nested }) |list| for (list) |d| try shared.read(&lane[0], f.position(d).?);
        try f.inherit(digests, homes, nested);
        var out: ArrayList(u32) = .empty;
        for ([_][]const Def{ edited, nested }, [_]usize{ 0, edited.len }) |list, from| {
            for (list, old[from..][0..list.len]) |d, was| {
                const at = f.position(d).? * parts;
                for (was, digests[at..][0..parts], at..) |x, y, part| if (x != y) try out.append(a, @intCast(part));
            }
        }
        for (around) |d| {
            const part = f.position(d).? * parts + @backingInt(Part.children);
            digests[part] = f.children(d);
            try out.append(a, @intCast(part));
        }
        return out.items;
    }

    fn children(f: *const Facts, d: Def) u128 {
        var out: Sink = .{};
        for (f.db.crates.unkept[d.crate].children(d)) |x| out.wide(f.name(x));
        return out.end();
    }

    /// Names definitions that an edit added, which come after all others that are called the same.
    /// `names` are its own.
    pub fn call(f: *const Facts, names: []u128, added: []const Def) void {
        debug.assert(f.names.ptr == names.ptr);
        for (added) |d| {
            const c = f.db.crates.unkept[d.crate];
            const row = c.row(d);
            var before: u32 = 0;
            for (c.children(row.parent)) |x| {
                if (x.index >= d.index) break;
                const other = c.row(x);
                before += @intFromBool(other.kind == row.kind and other.name == row.name);
            }
            var called = under(c, row, f.name(row.parent));
            names[f.position(d).?] = numbered(called.end(), before);
        }
    }

    /// The definition whose parts have a digest of what `d` says: `d`, or the item that it is written in.
    pub fn home(f: *const Facts, d: Def) Def {
        var at = d;
        while (true) {
            const c = f.db.crates.unkept[at.crate];
            if (item(c, at)) return at;
            const row = c.row(at);
            at = if (row.kind == .module and row.const_context == .block) row.const_context.block else row.parent;
        }
    }

    /// Every node that the digests of the declaration and the body of an item are made from, in their order. As long as
    /// both are the same, a node of one run stands where that of another does.
    pub fn nodes(f: *const Facts, a: A, scratch: A, d: Def) A.Error![]const Place {
        const Quiet = struct {
            fn definition(_: @This(), _: *Sink, _: Def, _: Def) A.Error!void {}
            fn stands(_: @This(), _: Def, _: Def, _: Part) void {}
        };
        var out: ArrayList(Place) = .empty;
        var walk: Walk(Quiet) = .{
            .a = scratch,
            .f = f,
            .c = f.db.crates.unkept[d.crate],
            .d = d,
            .part = .shell,
            .to = .{},
            .met = .{ .a = a, .list = &out },
        };
        try walk.shell();
        _ = try walk.body();
        return out.items;
    }

    pub fn position(f: *const Facts, d: Def) ?usize {
        if (d == Def.none or d.crate < f.crates) return null;
        return f.db.offsets[d.crate] + d.index - f.below;
    }

    /// The name of any definition that an answer can hold. What is below keeps its number for as long as it is the
    /// same.
    pub fn name(f: *const Facts, d: Def) u128 {
        return if (f.position(d)) |at| f.names[at] else foreign(d);
    }

    /// What a row says of `d`. `to` names definitions for the walk of `around`.
    fn scalars(f: *const Facts, out: *Sink, to: anytype, around: Def, d: Def) A.Error!void {
        const c = f.db.crates.unkept[d.crate];
        const row = c.row(d);
        out.word(@backingInt(row.kind));
        switch (row.vis) {
            .public => out.word(0),
            .restricted => |m| try to.definition(out, around, m),
        }
        out.word(@backingInt(meta.activeTag(row.const_context)));
        switch (row.const_context) {
            .argument, .array_length, .repeat_count, .condition, .inline_body, .record_default => {},
            .parameter => |p| try to.definition(out, around, p),
            .block => |p| {
                try to.definition(out, around, p);
                for (c.lintRulings(d).values) |ruling| out.word(if (ruling) |r| @backingInt(r) + 1 else 0);
            },
        }
        // The names that attributes give. A macro can make one, and then no token of the attribute has it.
        const m = c.metadata.items[d.index];
        inline for (comptime meta.fieldNames(Attrs), 0..) |field, i| {
            if (@FieldType(Attrs, field) == ?ids.Symbol) {
                if (@field(m, field)) |s| {
                    out.word(i + 1);
                    out.bytes(f.db.symbols.get(s));
                }
            }
        }
        out.word(0);
    }

    const Named = struct {
        f: *const Facts,

        fn definition(n: Named, out: *Sink, _: Def, d: Def) A.Error!void {
            if (d == Def.none) out.word(0) else out.wide(n.f.name(d));
        }
    };

    /// The same key of the impl index in another run.
    pub fn bucketName(f: *const Facts, key: Bucket) u128 {
        var out: Sink = .{};
        out.wide(f.name(.fromRaw(key[0])));
        out.word(key[1]);
        const Tag = meta.Tag(SelfKey);
        const definition = key[1] == @backingInt(Tag.def) or key[1] == @backingInt(Tag.dynamic);
        // The tags after those of `SelfKey` are the index's own: all impls of a trait, and those that only a name tells
        // apart.
        if (definition) out.wide(f.name(.fromRaw(key[2]))) else out.word(key[2]);
        out.bytes(f.db.symbols.get(@fromBackingInt(key[3])));
        return out.end();
    }

    /// Bucket name for a symbol provider of `kind` and symbol bytes `text`, matching `bucketName(IndexKey.provider(..))`.
    pub fn providerBucketName(f: *const Facts, kind: IndexKey.ProviderKind, text: []const u8) u128 {
        var out: Sink = .{};
        out.wide(f.name(Def.none));
        out.word(IndexKey.provider_tag);
        out.word(@backingInt(kind));
        out.bytes(text);
        return out.end();
    }

    fn recordProviderBucket(
        f: *const Facts,
        a: A,
        out: *IdMap(u128, u128),
        kind: IndexKey.ProviderKind,
        text: []const u8,
        def_name: u128,
        shell: u128,
    ) A.Error!void {
        const key = f.providerBucketName(kind, text);
        const entry = try out.getOrPut(a, key);
        var sum: Sink = .{};
        if (entry.found_existing) sum.wide(entry.value_ptr.*);
        sum.wide(def_name);
        sum.wide(shell);
        entry.value_ptr.* = sum.end();
    }

    fn forEachProviderName(
        f: *const Facts,
        c: *const Crate,
        d: Def,
        ctx: anytype,
        comptime emit: fn (@TypeOf(ctx), IndexKey.ProviderKind, []const u8) A.Error!void,
    ) A.Error!void {
        const place = c.column(d, .place);
        if (place.node == .none) return;
        switch (c.ast(place.buffer).get(place.node)) {
            .item_fn => |x| if (x.body == .none) return,
            .item_static => |x| if (x.value == .none) return,
            else => return,
        }
        const m = c.metadata.items[d.index];
        if (m.asked.contains(.panic_handler)) {
            return emit(ctx, .hook, "panic_impl");
        }
        if (m.asked.contains(.rustc_std_internal_symbol)) {
            return emit(ctx, .internal, f.db.symbols.get(c.column(d, .name)));
        }
        const sym = m.export_name orelse if (m.asked.contains(.no_mangle)) c.column(d, .name) else return;
        const raw = f.db.symbols.get(sym);
        try emit(ctx, .exported, raw);
        // A literal `\x01` symbol normalizes differently on ELF/COFF vs Mach-O; cover both normalized spellings.
        if (mem.cutPrefix(u8, raw, "\x01")) |lit| {
            if (lit.len != 0) {
                try emit(ctx, .exported, lit);
                if (lit.len > 1 and lit[0] == '_') try emit(ctx, .exported, lit[1..]);
            }
        }
    }

    /// Marks every symbol-provider bucket that contains a definition outside `scope` so scoped caches exclude it.
    pub fn addForbiddenProviderBuckets(
        f: *const Facts,
        a: A,
        scope: CrateScope,
        out: *IdMap(u128, void),
    ) A.Error!void {
        const Ctx = struct {
            f: *const Facts,
            a: A,
            out: *IdMap(u128, void),

            fn put(ctx: @This(), kind: IndexKey.ProviderKind, text: []const u8) A.Error!void {
                try ctx.out.put(ctx.a, ctx.f.providerBucketName(kind, text), {});
            }
        };
        for (f.db.crates.unkept[f.crates..], f.crates..) |c, ci| {
            if (scope.allowsCrate(ci)) continue;
            for (c.rows.items(.kind), 0..) |kind, i| {
                if (kind != .fn_ and kind != .static) continue;
                const d: Def = .{ .crate = @intCast(ci), .index = @intCast(i) };
                try f.forEachProviderName(c, d, Ctx{ .f = f, .a = a, .out = out }, Ctx.put);
            }
        }
    }

    /// By `bucketName`, what each bucket that has something of the program's own holds.
    pub fn buckets(f: *const Facts, a: A) A.Error!IdMap(u128, u128) {
        var out: IdMap(u128, u128) = .empty;
        const index = &f.db.index;
        try out.ensureTotalCapacity(a, index.ranges.count());
        var it = index.ranges.iterator();
        while (it.next()) |e| {
            var sum: Sink = .{};
            for (index.defs[e.value_ptr.start..][0..e.value_ptr.len]) |d| sum.wide(f.name(d));
            const key: Bucket = .{ e.key_ptr.owner, e.key_ptr.tag, e.key_ptr.payload, @backingInt(e.key_ptr.name) };
            out.putAssumeCapacity(f.bucketName(key), sum.end());
        }
        const Ctx = struct {
            f: *const Facts,
            a: A,
            out: *IdMap(u128, u128),
            def_name: u128,
            shell: u128,

            fn put(ctx: @This(), kind: IndexKey.ProviderKind, text: []const u8) A.Error!void {
                try ctx.f.recordProviderBucket(ctx.a, ctx.out, kind, text, ctx.def_name, ctx.shell);
            }
        };
        for (f.db.crates.unkept[f.crates..], f.crates..) |c, ci| {
            for (c.rows.items(.kind), 0..) |kind, i| {
                if (kind != .fn_ and kind != .static) continue;
                const d: Def = .{ .crate = @intCast(ci), .index = @intCast(i) };
                const pos = f.position(d).?;
                try f.forEachProviderName(c, d, Ctx{
                    .f = f,
                    .a = a,
                    .out = &out,
                    .def_name = f.names[pos],
                    .shell = f.digests[pos * parts + @backingInt(Part.shell)],
                }, Ctx.put);
            }
        }
        return out;
    }
};

const none = std.math.maxInt(u32);

fn within(a: A, c: *const Crate, d: Def, out: *ArrayList(Def)) A.Error!void {
    for (c.children(d)) |x| {
        try out.append(a, x);
        try within(a, c, x, out);
    }
}

fn foreign(d: Def) u128 {
    return @as(u128, 1) << 64 | d.raw();
}

/// The definition below the program's own that has this name.
pub fn lower(name: u128) ?Def {
    return if (name >> 32 == 1 << 32) .fromRaw(@truncate(name)) else null;
}

/// Whether `d` has parts of its own. The others stand in one, or have a body that is checked with the one around it.
fn item(c: *const Crate, d: Def) bool {
    const row = c.row(d);
    return switch (row.kind) {
        // A block with items is a module without a name.
        .module => row.name != .empty or row.parent == Def.none,
        .struct_,
        .union_,
        .enum_,
        .trait,
        .trait_alias,
        .type_alias,
        .foreign_type,
        .impl,
        .fn_,
        .const_,
        .static,
        .assoc_type,
        .assoc_fn,
        .assoc_const,
        .use,
        .extern_crate,
        .foreign_mod,
        .global_asm,
        .macro,
        => true,
        .variant,
        .constructor,
        .field,
        .param_type,
        .param_const,
        .param_lifetime,
        .closure,
        .anon_const,
        .opaque_type,
        .param_impl,
        => false,
    };
}

/// What a definition in `parent` is called, but for the header of an impl.
fn under(c: *const Crate, row: defs.Row, parent: u128) Sink {
    var out: Sink = .{};
    out.wide(parent);
    out.word(@backingInt(row.kind));
    out.bytes(c.symbols.get(row.name));
    return out;
}

/// Tells those apart that are called the same.
fn numbered(called: u128, before: u32) u128 {
    var out: Sink = .{};
    out.wide(called);
    out.word(before);
    return out.end();
}

/// Names the definitions in order. An impl has no name, so its header is it, and those that agree in everything are
/// told apart by their order: to add one before another only makes more work.
const Naming = struct {
    a: A,
    f: *const Facts,
    names: []u128,
    states: []State,
    repeats: IdMap(u128, u32) = .empty,

    const State = enum(u8) { new, open, done };

    /// Null while the header of an impl around `d` is read.
    fn name(n: *Naming, d: Def) A.Error!?u128 {
        const at = n.f.position(d) orelse return foreign(d);
        switch (n.states[at]) {
            .done => return n.names[at],
            .open => return null,
            .new => {},
        }
        const c = n.f.db.crates.unkept[d.crate];
        const row = c.row(d);
        var out: Sink = .{};
        if (row.parent == Def.none) {
            out.word(d.crate - n.f.crates);
        } else {
            out = under(c, row, try n.name(row.parent) orelse return null);
            if (row.kind == .impl) {
                n.states[at] = .open;
                var walk: Walk(*Naming) = .{ .a = n.a, .f = n.f, .c = c, .d = d, .part = .shell, .to = n };
                try walk.shell();
                out.wide(walk.out.end());
            }
        }
        const base = out.end();
        const before = try n.repeats.getOrPutValue(n.a, base, 0);
        n.names[at] = numbered(base, before.value_ptr.*);
        before.value_ptr.* += 1;
        n.states[at] = .done;
        return n.names[at];
    }

    /// In the header of an impl a definition of that impl is what it is called there. Two that are called the same only
    /// make two headers look alike.
    fn definition(n: *Naming, out: *Sink, around: Def, d: Def) A.Error!void {
        if (d == Def.none) return out.word(0);
        if (try n.name(d)) |known| return out.wide(known);
        var at = d;
        while (at != around and at != Def.none) {
            const c = n.f.db.crates.unkept[at.crate];
            const row = c.row(at);
            out.word(@backingInt(row.kind));
            out.bytes(c.symbols.get(row.name));
            at = row.parent;
        }
        out.word(@intFromBool(at == around));
    }

    fn stands(_: *Naming, _: Def, _: Def, _: Part) void {}
};

const Shared = struct {
    f: *const Facts,
    digests: []u128,
    /// The digest that each definition without parts of its own is in. Its item is walked by one lane.
    homes: []u32,
    lanes: []heap.ArenaAllocator,
    failed: std.atomic.Value(bool) = .init(false),

    fn one(s: *Shared, lane: usize, i: usize) void {
        s.read(&s.lanes[lane], i) catch s.failed.store(true, .monotonic);
    }

    fn read(s: *Shared, arena: *heap.ArenaAllocator, i: usize) A.Error!void {
        const d = s.f.db.definitions[s.f.below + i];
        if (d == Def.none) return;
        const c = s.f.db.crates.unkept[d.crate];
        const own = s.digests[i * parts ..][0..parts];
        @memset(own, 0);
        if (c.children(d).len != 0) own[@backingInt(Part.children)] = s.f.children(d);
        if (c.traits.get(d)) |list| {
            var out: Sink = .{};
            for (list) |x| out.wide(s.f.name(x));
            own[@backingInt(Part.scope)] = out.end();
        }
        if (!item(c, d)) return;
        _ = arena.reset(.{ .retain_with_limit = @import("../fast/arena.zig").scratch_kept });
        var walk: Walk(*Shared) = .{ .a = arena.allocator(), .f = s.f, .c = c, .d = d, .part = .shell, .to = s };
        try walk.shell();
        own[@backingInt(Part.shell)] = walk.out.end();
        // The body names what the declaration binds, so the numbers of these places go on.
        if (try walk.body()) own[@backingInt(Part.body)] = walk.out.end();
    }

    fn definition(s: *Shared, out: *Sink, _: Def, d: Def) A.Error!void {
        if (d == Def.none) out.word(0) else out.wide(s.f.name(d));
    }

    fn stands(s: *Shared, d: Def, in: Def, part: Part) void {
        s.homes[s.f.position(d).?] = @intCast(s.f.position(in).? * parts + @backingInt(part));
    }
};

fn Walk(comptime To: type) type {
    return struct {
        const Self = @This();
        a: A,
        f: *const Facts,
        c: *const Crate,
        d: Def,
        part: Part,
        /// Says what a definition is called, and hears which ones stand here.
        to: To,
        out: Sink = .{},
        stack: ArrayList(Place) = .empty,
        /// Bindings and labels, by their first mention.
        places: IdMap(Place, u32) = .empty,
        met: ?struct { a: A, list: *ArrayList(Place) } = null,

        /// The attributes and the declaration, without the items in it.
        fn shell(w: *Self) A.Error!void {
            const c = w.c;
            const row = c.row(w.d);
            try w.f.scalars(&w.out, w.to, w.d, w.d);
            for (c.definesOpaque(row.place)) |x| try w.to.definition(&w.out, w.d, x);
            for (c.opaqueOwners(w.d)) |x| try w.to.definition(&w.out, w.d, x);
            switch (row.kind) {
                // Names and macros are done with these.
                .use, .extern_crate, .macro => return,
                else => {},
            }
            for (c.attrs(w.d)) |p| try w.node(p);
            try w.drain();
            w.out.word(marks.declaration);
            const p = row.place;
            if (p.node == .none and row.kind == .module) return;
            try w.itself(p);
            try w.drain();
        }

        /// False when there is none.
        fn body(w: *Self) A.Error!bool {
            const p = w.c.column(w.d, .place);
            const value = switch (w.c.ast(p.buffer).get(p.node)) {
                .item_fn => |x| x.body,
                inline .item_const, .item_static => |x| x.value,
                else => return false,
            };
            if (value == .none) return false;
            w.out = .{};
            w.part = .body;
            try w.node(.{ .buffer = p.buffer, .node = value });
            try w.drain();
            return true;
        }

        const marks = struct {
            const declaration = 1;
            const inactive = 2;
            const nested = 3;
            const output = 4;
            const edition = 5;
            const absent = 6;
            const path = 7;
            const input = 8;
            const definition = 9;
            const found = 10;
            const lint = 11;
            const foreign_literal = 12;
        };

        fn drain(w: *Self) A.Error!void {
            while (w.stack.pop()) |p| try w.node(p);
        }

        fn token(w: *Self, p: Place, t: u32) void {
            const tokens = &w.c.sources()[@backingInt(p.buffer)].tokens;
            w.out.word(@backingInt(tokens.tags[t]));
            const text = tokens.text.at(t);
            if (text != .empty) w.out.bytes(w.c.symbols.get(text));
            const edition = tokens.editionAt(t);
            if (edition != w.c.options.edition) {
                w.out.word(marks.edition);
                w.out.word(@backingInt(edition));
            }
        }

        fn place(w: *Self, p: Place) A.Error!void {
            const next = w.places.count();
            w.out.word((try w.places.getOrPutValue(w.a, p, next)).value_ptr.*);
        }

        fn partial(w: *Self, p: defs.Partial) A.Error!void {
            w.out.word(marks.path);
            w.out.word(p.unresolved);
            w.out.word(@backingInt(meta.activeTag(p.res)));
            switch (p.res) {
                .def, .self_type, .self_constructor => |d| try w.to.definition(&w.out, w.d, d),
                .arbitrary_int => |x| w.out.word(@as(u64, x.bits) << 1 | @intFromBool(x.signed)),
                .prim => |x| w.out.word(@backingInt(x)),
                .qualified, .local, .label => |x| try w.place(x),
                .bound_lifetime => |x| w.out.word(@as(u64, x.depth) << 32 | x.index),
                .static_lifetime, .inferred_lifetime, .tool, .err => {},
            }
        }

        /// The item of this walk.
        fn itself(w: *Self, p: Place) A.Error!void {
            if (w.met) |m| try m.list.append(m.a, p);
            const t = w.c.ast(p.buffer);
            if (w.c.output(p)) |o| {
                w.out.word(marks.output);
                try w.stack.append(w.a, o);
            }
            switch (t.get(p.node)) {
                inline else => |x, tag| {
                    w.out.word(@backingInt(tag));
                    // All of `global_asm!` is one, and its text can come from a file or a variable.
                    if (tag == .expr_builtin) try w.builtin(p, x.name);
                    try w.payload(p, x, switch (tag) {
                        .root, .item_mod, .item_impl, .item_trait, .item_foreign_mod => .items,
                        .item_fn => .body,
                        .item_const, .item_static => .value,
                        else => .none,
                    });
                },
            }
        }

        fn node(w: *Self, p: Place) A.Error!void {
            const c = w.c;
            // `Crate.active` looks through what is around an element; each of those comes here itself.
            if (c.inactive.contains(p)) return w.out.word(marks.inactive);
            const t = c.ast(p.buffer);
            const kind = t.tag(p.node);
            if (kind == .doc) return;
            if (w.met) |m| try m.list.append(m.a, p);
            if (c.owners.get(p)) |d| {
                if (d != w.d and d.owner() == c.options.id) {
                    w.out.word(marks.definition);
                    try w.to.definition(&w.out, w.d, d);
                    if (item(c, d)) {
                        // It has digests of its own. What is around it reads the flags of its methods.
                        w.out.word(marks.nested);
                        return switch (t.get(p.node)) {
                            inline else => |x| w.flags(x),
                        };
                    }
                    try w.f.scalars(&w.out, w.to, w.d, d);
                    // The node of a variant with a constructor is the constructor's, and the attributes are the
                    // variant's.
                    const named = if (c.row(d).kind == .constructor) c.row(d).parent else d;
                    if (named != d) try w.f.scalars(&w.out, w.to, w.d, named);
                    // The node has each `cfg_attr` as it is written, and this what it gave.
                    for (c.attrs(named)) |x| try w.node(x);
                    w.to.stands(d, w.d, w.part);
                }
            }
            w.out.word(@backingInt(kind));
            const at = @backingInt(t.token(p.node));
            w.token(p, at);
            if (c.owners.path(p)) |x| try w.partial(x);
            if (c.found_paths.count() != 0) {
                if (c.found_paths.get(p)) |paths| {
                    w.out.word(marks.found);
                    w.out.bytes(paths);
                }
            }
            // The attributes in the braces of a function also speak of the numbers before them.
            if (kind == .lit) {
                if (@import("names/lints.zig").foreign(c, w.d, c.view(p.buffer).tokens.context(at))) {
                    w.out.word(marks.foreign_literal);
                }
                if (c.numbers.get(p)) |ruling| {
                    w.out.word(marks.lint);
                    w.out.word(@backingInt(ruling));
                }
            }
            if (c.output(p)) |o| {
                w.out.word(marks.output);
                try w.stack.append(w.a, o);
            }
            switch (t.get(p.node)) {
                .attr => |x| {
                    // Which macro its name means is not in the name.
                    if (c.builtins.attributes.contracts.get(p)) |k| {
                        inline for (comptime meta.fieldNames(@TypeOf(k))) |name| {
                            w.out.word(@intFromBool(@field(k, name)));
                        }
                    }
                    try w.payload(p, x, .none);
                },
                // What they bind is in the paths that use it.
                .item_use, .item_macro_rules, .item_macro => {},
                .expr_builtin => |x| {
                    try w.builtin(p, x.name);
                    try w.payload(p, x, .none);
                },
                inline else => |x| try w.payload(p, x, .none),
            }
        }

        /// What the expansion of a builtin macro left beside its call.
        fn builtin(w: *Self, p: Place, name: tree.Token) A.Error!void {
            const state = &w.c.builtins;
            if (state.offsets.get(p)) |x| {
                w.out.word(marks.input);
                for (x.fields) |field| w.out.bytes(w.c.symbols.get(field));
                try w.stack.append(w.a, x.ty);
            }
            if (state.inputs.get(.{ .buffer = p.buffer, .token = @backingInt(name) })) |x| {
                w.out.word(marks.input);
                var first: ?u32 = null;
                w.data(x, &first);
            }
        }

        /// Any value of a builtin's input. Where its operands stand counts from the first of them.
        fn data(w: *Self, v: anytype, first: *?u32) void {
            const V = @TypeOf(v);
            if (V == ids.Symbol) return w.out.bytes(w.c.symbols.get(v));
            // The names in it are in the text, in the same order.
            if (V == @FieldType(@import("names/format.zig").Input, "bindings")) return;
            switch (@typeInfo(V)) {
                .pointer => |x| {
                    if (x.child == u8) return w.out.bytes(v);
                    w.out.word(v.len);
                    for (v) |one| w.data(one, first);
                },
                .optional => {
                    w.out.word(@intFromBool(v != null));
                    if (v) |one| w.data(one, first);
                },
                .@"struct" => |x| {
                    if (x.layout == .@"packed") return w.out.word(@as(x.backing_integer.?, @bitCast(v)));
                    if (comptime @hasField(V, "start") and @hasField(V, "end")) {
                        if (first.* == null) first.* = v.start;
                        w.out.word(v.start -% first.*.?);
                        w.out.word(v.end -% first.*.?);
                        if (comptime @hasField(V, "constant")) w.out.word(@intFromBool(v.constant));
                        return;
                    }
                    inline for (comptime meta.fieldNames(V)) |name| {
                        // The token of the text, for faults, and where a field stands in it.
                        if (comptime V == @import("names/format.zig").Input and mem.eql(u8, name, "literal")) continue;
                        w.data(@field(v, name), first);
                    }
                },
                .@"union" => {
                    w.out.word(@backingInt(meta.activeTag(v)));
                    switch (v) {
                        inline else => |one| w.data(one, first),
                    }
                },
                .@"enum" => w.out.word(@backingInt(v)),
                .int => w.out.word(v),
                .bool => w.out.word(@intFromBool(v)),
                .void => {},
                else => @compileError("no digest for " ++ @typeName(V)),
            }
        }

        fn flags(w: *Self, x: anytype) void {
            inline for (comptime meta.fieldNames(@TypeOf(x))) |name| {
                const v = @field(x, name);
                switch (@TypeOf(v)) {
                    tree.Index => w.out.word(@intFromBool(v != .none)),
                    tree.Token, tree.OptToken, tree.List, tree.Range => {},
                    else => w.scalar(v),
                }
            }
        }

        fn scalar(w: *Self, v: anytype) void {
            w.out.word(switch (@typeInfo(@TypeOf(v))) {
                .@"enum" => @backingInt(v),
                .@"struct" => |x| @as(x.backing_integer.?, @bitCast(v)),
                .int => v,
                else => @compileError("no digest for " ++ @typeName(@TypeOf(v))),
            });
        }

        /// All fields of a node but `skipped`. The items in one are its children, which is a part of its own, and of a
        /// body only stays whether it is there.
        fn payload(w: *Self, p: Place, x: anytype, comptime skipped: enum { none, items, body, value }) A.Error!void {
            const t = w.c.ast(p.buffer);
            const above = w.stack.items.len;
            inline for (comptime meta.fieldNames(@TypeOf(x))) |name| {
                const v = @field(x, name);
                const skip = comptime mem.eql(u8, name, @tagName(skipped));
                switch (@TypeOf(v)) {
                    tree.Index => {
                        w.out.word(@intFromBool(v != .none));
                        if (!skip and v != .none) try w.stack.append(w.a, .{ .buffer = p.buffer, .node = v });
                    },
                    tree.Token => w.token(p, @backingInt(v)),
                    tree.OptToken => if (v.unwrap()) |at| w.token(p, @backingInt(at)) else w.out.word(marks.absent),
                    tree.Range => {
                        w.out.word(@backingInt(v.end) - @backingInt(v.start));
                        for (@backingInt(v.start)..@backingInt(v.end)) |at| w.token(p, @intCast(at));
                    },
                    tree.List => if (!skip) {
                        var n: usize = 0;
                        for (t.list(v)) |child| {
                            // A comment is a node too.
                            if (t.tag(child) == .doc) continue;
                            try w.stack.append(w.a, .{ .buffer = p.buffer, .node = child });
                            n += 1;
                        }
                        w.out.word(n);
                    },
                    else => w.scalar(v),
                }
            }
            // The last one that is put there is read first.
            mem.reverse(Place, w.stack.items[above..]);
        }
    };
}

const Small = struct {
    threadlocal var text: []const u8 = "";
    threadlocal var functions: []const Def = &.{};
    threadlocal var gone: []const Def = &.{};
    /// What the build script printed.
    threadlocal var script: struct {
        env: []const @import("names/builtin.zig").Env = &.{},
        cfg: @import("names/cfg.zig").Set = .{},
    } = .{};

    fn read(_: A, _: []const u8) ![]const u8 {
        return text;
    }

    /// `a` keeps all of it.
    fn facts(a: A, source: []const u8, edited: ?[]const u8) !Facts {
        return with(a, source, edited, false);
    }

    /// `macros`: it uses a crate `m` with those of `Fake`.
    fn with(a: A, source: []const u8, edited: ?[]const u8, macros: bool) !Facts {
        const Session = @import("session.zig").Session;
        text = source;
        const s = try a.create(Session);
        s.* = try .init(a, &.{});
        const proc = @import("names/proc.zig");
        const fake = try a.create(proc.Fake);
        fake.* = .{ .a = a };
        const expander: ?proc.Expander = if (macros) .{ .context = fake, .run = proc.Fake.run } else null;
        const deps = try a.alloc(@import("names/crate.zig").Dependency, @intFromBool(macros));
        for (deps) |*dep| {
            dep.* = .{
                .name = "m",
                .crate = try s.add(.{
                    .symbols = s.symbols,
                    .id = @fromBackingInt(0),
                    .name = "m",
                    .file = proc.Fake.macros,
                    .read = proc.Fake.read,
                    .edition = .rust2021,
                }),
            };
        }
        const c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(@as(u32, @intFromBool(macros))),
            .deps = deps,
            .expander = expander,
            .name = "small",
            .file = "file",
            .read = read,
            .edition = .rust2021,
            .again = edited != null,
            .env = script.env,
            .cfg = script.cfg,
        });
        if (edited) |after| {
            const splice = @import("names/splice.zig");
            try splice.prepare(a, @constCast(c), &.empty);
            var scratch: @import("scratch.zig").Scratch = .init(a);
            const out = try splice.into(
                a,
                &scratch,
                @constCast(c),
                &.{c},
                try .of(a, &.{c}),
                expander,
                &.{.{ .buffer = @fromBackingInt(0), .src = after }},
            );
            functions = out.functions;
            gone = out.gone;
        }
        const db = try a.create(Database);
        db.* = try s.queries(1);
        if (edited != null) {
            for (gone) |d| {
                db.definitions[db.offsets[d.crate] + d.index] = .none;
            }
        }
        var q = db.worker(a, 0);
        try q.buildIndex();
        return .read(a, std.testing.allocator, db, .{ .pool = null });
    }

    /// Of the items: s shell, b body, c children, + new, - gone.
    fn changes(a: A, old: Facts, new: Facts) ![]const u8 {
        var out: ArrayList(u8) = .empty;
        var at: IdMap(u128, usize) = .empty;
        for (new.names, 0..) |name, i| try std.testing.expect(try at.fetchPut(a, name, i) == null);
        for (old.names, old.db.definitions, 0..) |name, d, i| {
            if (item(old.db.crates.unkept[0], d)) {
                const was = old.digests[i * parts ..][0..parts];
                const j = at.fetchRemove(name) orelse {
                    try out.print(a, " -{s}", .{try path(a, old.db, d)});
                    continue;
                };
                const is = new.digests[j.value * parts ..][0..parts];
                for (was, is, "sbct") |x, y, part| {
                    if (x != y and part != 't') try out.print(a, " {c}{s}", .{ part, try path(a, old.db, d) });
                }
            }
        }
        for (new.names, new.db.definitions) |name, d| {
            if (at.contains(name) and item(new.db.crates.unkept[0], d)) {
                try out.print(a, " +{s}", .{try path(a, new.db, d)});
            }
        }
        return mem.trim(u8, out.items, " ");
    }

    fn path(a: A, db: *Database, d: Def) ![]const u8 {
        const c = db.crates.unkept[d.crate];
        const row = c.row(d);
        const name = if (row.name == .empty) @tagName(row.kind) else c.symbols.get(row.name);
        return if (row.parent == Def.none)
            ""
        else
            std.fmt.allocPrint(a, "{s}.{s}", .{ try path(a, db, row.parent), name });
    }
};

test "rust.facts sibling blocks digest a long lint attribute once" {
    const t = std.testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const lint = "overflowing_literals,";
    const block = "{ fn f() {} } ";
    const args: [1024][lint.len]u8 = @splat(lint.*);
    const siblings: [128][block.len]u8 = @splat(block.*);
    const source = try mem.concat(a, u8, &.{
        "fn g() { #[allow(", mem.sliceAsBytes(&args), ")] { ", mem.sliceAsBytes(&siblings), "} }",
    });
    const facts = try Small.facts(a, source, null);
    const c = facts.db.crates.unkept[0];
    try t.expectEqual(0, c.faults().len);
    const g = for (facts.db.definitions) |d| {
        if (mem.eql(u8, c.text(c.row(d).name), "g")) break d;
    } else return error.MissingFunction;
    var attrs: usize = 0;
    for (try facts.nodes(a, a, g)) |p| {
        if (c.ast(p.buffer).tag(p.node) == .attr) attrs += 1;
    }
    try t.expectEqual(1, attrs);
}

test "rust.facts an edit changes the parts that it is in and nothing else" {
    const t = std.testing;
    const base =
        \\#![no_core]
        \\#[lang="sized"] trait Sized {} #[lang="copy"] trait Copy {}
        \\macro_rules! twice { ($e:expr) => { ($e, $e) } }
        \\mod inner { pub trait T { fn t(&self) -> u8; const N: usize; } pub struct S { pub a: u8, b: [u8; 1] } }
        \\use inner::T;
        \\impl T for u8 { fn t(&self) -> u8 { 1 } const N: usize = 3; }
        \\impl<X: T> T for [X; 2] { fn t(&self) -> u8 { 2 } const N: usize = 4; }
        \\enum E { A(u8), B { x: u16 } }
        \\fn one(a: u8, b: u8) -> (u8, u8) { let c = a; twice!(c) }
        \\fn two<L>(x: L) -> L { let f = |y: L| y; f(x) }
    ;
    // What is replaced, by what, and what changes.
    for ([_][3][]const u8{
        .{ "let c = a", "/* said */ let  c = a", "" },
        .{ "enum E", "\n\n/// Said.\nenum E", "" },
        .{ "let c = a", "let c = b", "b.one" },
        .{ "let c = a; twice!(c)", "let d = a; twice!(d)", "b.one" },
        .{ "($e, $e)", "($e, a)", "b.one" },
        .{ "a: u8, b: u8)", "a: u8, b: u16)", "s.one" },
        .{ "|y: L| y", "|y: L| { y }", "b.two" },
        .{ "b: [u8; 1]", "b: [u8; 2]", "s.inner.S" },
        .{ "B { x: u16 }", "B { x: u32 }", "s.E" },
        .{ "{ 2 }", "{ 3 }", "b.impl.t" },
        .{ "N: usize = 4", "N: usize = 5", "b.impl.N" },
        .{ "enum E", "fn new() {} enum E", "c +.new" },
        .{ "impl T for u8", "impl T for u16", "c -.impl -.impl.t -.impl.N +.impl +.impl.t +.impl.N" },
        .{ "use inner::T;", "use inner::{T, S};", "" },
    }) |case| {
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const old = try Small.facts(a, base, null);
        errdefer debug.print("{s} -> {s}\n", .{ case[0], case[1] });
        try t.expectEqual(1, mem.count(u8, base, case[0]));
        const new = try Small.facts(a, try mem.replaceOwned(u8, a, base, case[0], case[1]), null);
        try t.expectEqualStrings(case[2], try Small.changes(a, old, new));
    }
}

// The text is the same here, and only what a build script printed is not. All that an answer can read of that is in
// these digests, because no key of a check has it.
test "rust.facts another environment or configuration changes the parts that it made and nothing else" {
    const t = std.testing;
    const macros =
        \\#![no_core] #[lang="sized"] trait Sized {} #[lang="copy"] trait Copy {}
        \\#[rustc_builtin_macro] macro_rules! env {()=>{}} #[rustc_builtin_macro] macro_rules! option_env {()=>{}}
        \\#[rustc_builtin_macro] macro_rules! concat {()=>{}} #[rustc_builtin_macro] macro_rules! global_asm {()=>{}}
        \\#[rustc_builtin_macro] macro_rules! cfg {()=>{}} enum Option<T> { Some(T), None } use Option::{Some, None};
        \\macro_rules! own { ($e:expr) => { ($e, 1) } }
        \\fn apart() {}
        \\
    ;
    const Case = struct { source: []const u8, changes: []const u8 };
    var wrong: usize = 0;
    for ([_]Case{
        .{ .source = "fn one() -> u8 { 1 }", .changes = "" },
        .{
            .source = "fn one() -> &'static str { env!(\"X\") } fn two() -> &'static str { one() }",
            .changes = "b.one",
        },
        .{ .source = "fn one() -> &'static str { concat!(\"a\", env!(\"X\")) }", .changes = "b.one" },
        .{ .source = "fn one() -> (&'static str, i32) { own!(env!(\"X\")) }", .changes = "b.one" },
        .{ .source = "fn one() -> bool { cfg!(on) }", .changes = "b.one" },
        .{ .source = "const ONE: &str = env!(\"X\"); fn two() -> &'static str { ONE }", .changes = "b.ONE" },
        .{ .source = "fn one(#[cfg(on)] x: u8) {}", .changes = "s.one" },
        .{ .source = "fn one() { #[cfg_attr(on, allow(overflowing_literals))] { fn f() {} } }", .changes = "b.one" },
        .{ .source = "struct One { a: u8, #[cfg(on)] b: u8 }", .changes = "s.One c.One" },
        // What these decide is in no token of the item.
        .{ .source = "#[export_name = env!(\"X\")] fn one() {}", .changes = "s.one" },
        .{ .source = "#[link_section = env!(\"X\")] static ONE: u8 = 1;", .changes = "s.ONE" },
        .{ .source = "struct One { #[cfg_attr(on, allow(dead_code))] a: u8 }", .changes = "s.One" },
        .{ .source = "enum One { #[cfg_attr(on, allow(dead_code))] A, B }", .changes = "s.One" },
        .{
            .source = "enum One { #[cfg_attr(on, allow(dead_code))] A(u8), #[cfg_attr(on, allow(dead_code))] B { b: u8 } }",
            .changes = "s.One",
        },
        .{ .source = "global_asm!(env!(\"X\"));", .changes = "s.global_asm" },
    }) |case| {
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const source = try mem.concat(a, u8, &.{ macros, case.source });
        defer Small.script = .{};
        Small.script = .{ .env = &.{.{ .key = "X", .value = ".text" }} };
        const old = try Small.facts(a, source, null);
        const same = try Small.facts(a, source, null);
        try t.expectEqualStrings("", try Small.changes(a, old, same));
        Small.script = .{ .env = &.{.{ .key = "X", .value = ".data" }}, .cfg = .{ .flags = &.{"on"} } };
        const new = try Small.facts(a, source, null);
        const changes = try Small.changes(a, old, new);
        if (new.db.crates.unkept[0].faults().len == 0 and mem.eql(u8, case.changes, changes)) continue;
        debug.print("{s}\nchanges `{s}` with {d} faults\n", .{
            case.source,                          changes,
            new.db.crates.unkept[0].faults().len,
        });
        wrong += 1;
    }
    try t.expectEqual(0, wrong);
}

test "rust.facts an edited body with calls of procedural macros says the same as one that is read again" {
    const t = std.testing;
    const base =
        \\#![no_core]
        \\#[lang="sized"] trait Sized {} #[lang="copy"] trait Copy {} trait T { fn t(&self) -> u8 { 9 } }
        \\macro_rules! made { ($n:ident) => { mod util { m::build!{ pub(super) enum Out { $n, Off } pub(super) type Mask = u8; } } use util::Out; } }
        \\m::build!{ struct Before; }
        \\fn one() -> u8 { m::build!(7) }
        \\fn two(a: u8) -> u8 { let b = a; made!(On); let o = Out::On; b }
        \\fn three() -> u8 { 3 }
    ;
    for ([_]struct { []const u8, []const u8, bool }{
        // The same input, and another.
        .{ "m::build!(7)", "let x = 1; m::build!(7)", true },
        .{ "m::build!(7)", "m::build!(8)", true },
        .{ "let b = a; made!", "let b = 1; let c = b; made!", true },
        .{ "let o = Out::On", "let o = Out::Off; let m: util::Mask = 1", true },
        .{ "made!(On); let o = Out::On; b", "a", true },
        .{
            "{ 3 }",
            "{ m::build!{ struct A; impl T for A { fn t(&self) -> u8 { m::build!(1) } } fn f() -> u8 { 2 } } A.t() }",
            true,
        },
        .{ "{ 3 }", "{ made!(X); let m::build!(y) = 3; let z: m::build!(u8) = y; z }", true },
        // It says no.
        .{ "{ 3 }", "{ m::broken!{} }", true },
        // An item that a macro replaces.
        .{ "{ 3 }", "{ #[m::wrap] struct A; 3 }", true },
        // A derive, also in front of the macro that replaces the item: the crate has lists of these.
        .{ "{ 3 }", "{ #[derive(m::Show)] #[m::wrap] struct A; 3 }", false },
        .{ "{ 3 }", "{ #[derive(m::Show)] struct A; 3 }", false },
        .{ "{ 3 }", "{ m::build!{ #[derive(m::Show)] struct A; } 3 }", false },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        errdefer debug.print("{s} -> {s}\n", .{ case[0], case[1] });
        try t.expectEqual(1, mem.count(u8, base, case[0]));
        const after = try mem.replaceOwned(u8, a, base, case[0], case[1]);
        if (!case[2]) {
            try t.expectError(error.NotSpliced, Small.with(a, base, after, true));
            continue;
        }
        const new = try Small.with(a, after, null, true);
        const put = try Small.with(a, base, after, true);
        var at: IdMap(u128, usize) = .empty;
        for (new.names, 0..) |name, i| {
            if (new.db.definitions[i] != Def.none) try t.expect(try at.fetchPut(a, name, i) == null);
        }
        for (put.names, put.db.definitions, 0..) |name, d, i| {
            if (d != Def.none) {
                const j = at.fetchRemove(name) orelse return error.UnknownName;
                try t.expectEqualSlices(
                    u128,
                    new.digests[j.value * parts ..][0..parts],
                    put.digests[i * parts ..][0..parts],
                );
            }
        }
        try t.expectEqual(0, at.count());
        const faults = .{ new.db.crates.unkept[1].faults(), put.db.crates.unkept[1].faults() };
        try t.expectEqual(faults[0].len, faults[1].len);
        for (faults[0], faults[1]) |x, y| {
            try t.expectEqual(x.code, y.code);
            try t.expectEqualStrings(x.text, y.text);
        }
    }
}

test "rust.facts a crate with an edited body put in says the same as one that is read again" {
    const t = std.testing;
    const base =
        \\#![no_core]
        \\#[lang="sized"] trait Sized {} #[lang="copy"] trait Copy {}
        \\macro_rules! twice { ($e:expr) => { ($e, $e) } }
        \\mod inner { pub trait T { fn t(&self) -> u8 { 9 } const N: usize; } pub struct S { pub a: u8 } pub fn free() -> u8 { 1 } }
        \\use inner::T;
        \\impl T for u8 { fn t(&self) -> u8 { 1 } const N: usize = 3; }
        \\fn one(a: u8, b: u8) -> (u8, u8) { let c = a; twice!(c) }
        \\macro_rules! twice { ($e:expr) => { ($e, 1) } }
        \\fn two<'x, L>(x: &'x L, n: [u8; 2]) -> &'x L { let f = |y: L| y; let g = |z: u8| [z; 4]; x }
        \\/// Said.
        \\async fn three(s: inner::S) -> u8 { let S = 1; loop { if S == 1 { break 'a'; } } S }
        \\fn four() { fn five() {} five() }
        \\fn six<X: T>(x: X) -> u8 { 6 }
        \\fn nine() -> u8 { struct N; impl T for N { fn t(&self) -> u8 { fn ten() -> u8 { 10 } ten() } const N: usize = 0; } N.t() }
        \\fn wide(n: [u8; { fn own() -> usize { 12 } 1 }]) { let c = || 11; }
        \\fn later(n: [u8; { let g = async || 1; 1 }]) { let c = || 15; }
        \\fn marked(n: [u8; { let g = #[inline] || 1; 1 }]) { let c = || 18; }
        \\#[cfg(any())] mod off { use super::*; fn seven() { 7 } }
        \\#[cfg(any())] fn eight() { 8 }
    ;
    // The third says whether the edit can be put in.
    for ([_]struct { []const u8, []const u8, bool }{
        .{ "let c = a", "\n// said\nlet  c = a", true },
        .{ "let c = a", "let c = b", true },
        .{ "let c = a; twice!(c)", "let d = a; (d, twice!(d))", true },
        .{ "twice!(c) }", "a }", true },
        .{ "{ 9 }", "{ super::inner::free() }", true },
        .{ "|z: u8| [z; 4]", "|z: u8| [z; { 4 + 1 }]", true },
        .{ "|y: L| y", "|y: &'x L| y", true },
        .{ "let S = 1;", "let S = s.a; let r: &'static u8 = &S;", true },
        .{ "{ 6 }", "{ let y = &x; y.t() + X::N + <X as T>::N }", true },
        .{ "// Said.", "// Said now.", true },
        .{ "let f = |y: L| y;", "", true },
        .{ "{ 6 }", "{ || 6 }", true },
        .{ "{ 6 }", "{ missing }", true },
        .{ "{ 6 }", "{ use inner::S; 6 }", true },
        .{ "{ 6 }", "{ const K: u8 = 6; static H: [u8; 2] = [K; 2]; fn own(x: u8) -> u8 { x } own(K) }", true },
        .{ "fn five() {} five()", "fn seven() {} seven()", true },
        .{ "fn five() {} five()", "#[allow(overflowing_literals)] { fn five() -> u8 { 256 } five(); }", true },
        .{
            "{ 6 }",
            "{ #[allow(unused_imports)] use inner::S; #[inline] fn own() {} #[allow(dead_code)] static H: u8 = 1; 6 }",
            true,
        },
        .{ "|y: L| y", "#[allow(unused)] |y: L| y", true },
        .{ "{ 6 }", "{ #[no_mangle] fn own() {} 6 }", false },
        .{ "{ 6 }", "{ struct Own; 6 }", true },
        .{
            "{ 6 }",
            "{ #[repr(u8)] enum Own<A> { One(A) = 1, Two { a: A } = { 1 + 1 } } type Of = Own<u8>; let own: Of = Own::One(1); 6 }",
            true,
        },
        .{
            "{ 6 }",
            "{ mod own { pub trait More { const M: u8; type O; fn more(&self) -> u8 { 1 } } } use own::More; 6 }",
            true,
        },
        .{ "{ 6 }", "{ union Own { a: u8 } impl Own { fn own(self) -> u8 { 6 } } Own { a: 1 }.own() }", true },
        .{ "{ 6 }", "{ #[lang = \"own\"] struct Own; 6 }", false },
        .{ "{ 6 }", "{ extern \"C\" { fn own(); } 6 }", false },
        // The signature has a block with an item, which gets a new module. That item's own body is like any other.
        .{ "|| 11", "|| 13", false },
        .{ "{ 12 }", "{ let x = 13; x }", true },
        // A closure with an attribute there gets a new definition too, as `Splice.next` matches none that has one.
        .{ "|| 18", "|| 19", false },
        // The two closures of an async one in the signature share a place.
        .{ "|| 15", "|| 17", true },
        .{ "{ 7 }", "{ missing } struct Seven; #[cfg(any())] mod inner {}", true },
        .{ "{ 8 }", "{ let x = 9; }", true },
        .{ "{ 10 }", "{ let c = || 11; c() }", true },
        .{ "ten() }", "ten(); 9 }", true },
        .{ "{ 10 } ten() }", "{ 11 } 9 }", true },
        .{ "N.t() }", "N.t(); 9 }", true },
        .{ "{ 7 }", "{ 7 + ; }", false },
        .{ "{ 8 }", "{ fn }", false },
        .{ "fn eight()", "fn eight(x: u8)", false },
        .{ "{ 6 }", "{ impl T for u16 { const N: usize = 1; } 6 }", true },
        .{ "five() }", "five(); }", true },
        .{ "a: u8, b: u8)", "a: u8, b: u16)", false },
        .{ "{ 6 }", "{ 6 ) }", false },
        .{ "{ 6 }", "{ 6 + ; }", false },
    }) |case| {
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        errdefer debug.print("{s} -> {s}\n", .{ case[0], case[1] });
        try t.expectEqual(1, mem.count(u8, base, case[0]));
        const after = try mem.replaceOwned(u8, a, base, case[0], case[1]);
        if (!case[2]) {
            try t.expectError(error.NotSpliced, Small.facts(a, base, after));
            continue;
        }
        const new = try Small.facts(a, after, null);
        var put = try Small.facts(a, base, after);
        const old = try Small.facts(a, base, null);
        var at: IdMap(u128, usize) = .empty;
        for (new.names, 0..) |name, i| try t.expect(try at.fetchPut(a, name, i) == null);
        for (put.names, put.db.definitions, 0..) |name, d, i| {
            if (d != Def.none) {
                const j = at.fetchRemove(name) orelse return error.UnknownName;
                try t.expectEqualSlices(
                    u128,
                    new.digests[j.value * parts ..][0..parts],
                    put.digests[i * parts ..][0..parts],
                );
            }
        }
        try t.expectEqual(0, at.count());
        const c = .{ new.db.crates.unkept[0], put.db.crates.unkept[0] };
        try t.expectEqual(c[0].faults().len, c[1].faults().len);
        // Where definitions came or went, the places differ: `project/program_image.zig` tests how they are filled.
        if (new.names.len != old.names.len or
            mem.indexOfScalar(Def, put.db.definitions[0..old.names.len], .none) != null)
        {
            continue;
        }
        // Behind them is only room for more.
        put.names = put.names[0..new.names.len];
        put.digests = put.digests[0..new.digests.len];
        try t.expectEqualSlices(u128, new.names, put.names);
        // The same from those of before.
        const again: Facts = .{
            .db = put.db,
            .crates = 0,
            .below = 0,
            .names = old.names,
            .digests = try a.dupe(u128, old.digests),
        };
        const changed = try again.again(a, t.allocator, @constCast(again.digests), Small.functions, &.{});
        try t.expectEqualSlices(u128, new.digests, again.digests);
        var count: usize = 0;
        for (old.digests, new.digests) |x, y| count += @intFromBool(x != y);
        try t.expectEqual(count, changed.len);
        for (new.db.definitions) |d| {
            const x = try c[0].find(c[0].row(d).place, null);
            const y = try c[1].find(c[1].row(d).place, null);
            try t.expectEqual(x == null, y == null);
            if (x) |spot| try t.expectEqual(spot.offset, y.?.offset);
        }
    }
}
