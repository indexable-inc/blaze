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
const extent = @import("names/extent.zig");
const stability = @import("names/stability.zig");
const Crate = @import("names/crate.zig").Crate;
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
                .arguments = .init(arena.allocator()),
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
        const lanes = try backing.alloc(Lane, team.size());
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
        var lane: [1]Lane = .{.init(backing)};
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
        var walk: Walk(Locations) = .{
            .a = scratch,
            .f = f,
            .c = f.db.crates.unkept[d.crate],
            .d = d,
            .part = .shell,
            .to = .{ .a = a },
            .arguments = {},
        };
        try walk.shell();
        _ = try walk.body();
        return walk.to.list.items;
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
        const row = f.db.crates.unkept[d.crate].row(d);
        out.word(@backingInt(row.kind));
        switch (row.vis) {
            .public => out.word(0),
            .restricted => |m| try to.definition(out, around, m),
        }
        out.word(@backingInt(meta.activeTag(row.const_context)));
        switch (row.const_context) {
            .argument, .array_length, .repeat_count, .condition, .inline_body, .record_default => {},
            inline .parameter, .block => |p| try to.definition(out, around, p),
        }
        for (f.db.crates.unkept[d.crate].metadata.items[d.index].names(), 1..) |named, i| {
            if (named) |s| {
                out.word(i);
                out.bytes(f.db.symbols.get(s));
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
pub fn item(c: *const Crate, d: Def) bool {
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
    arguments: stability.Arguments,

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
                var walk: Walk(*Naming) = .{
                    .a = n.a,
                    .f = n.f,
                    .c = c,
                    .d = d,
                    .part = .shell,
                    .to = n,
                    .arguments = &n.arguments,
                };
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

const Lane = struct {
    item: heap.ArenaAllocator,
    /// A single macro call can supply tokens to several items.
    arguments: stability.Arguments,

    fn init(backing: A) Lane {
        return .{ .item = .init(backing), .arguments = .init(backing) };
    }

    fn deinit(l: *Lane) void {
        l.item.deinit();
        l.arguments.deinit();
    }
};

const Shared = struct {
    f: *const Facts,
    digests: []u128,
    /// The digest that each definition without parts of its own is in. Its item is walked by one lane.
    homes: []u32,
    lanes: []Lane,
    failed: std.atomic.Value(bool) = .init(false),

    fn one(s: *Shared, lane: usize, i: usize) void {
        s.read(&s.lanes[lane], i) catch s.failed.store(true, .monotonic);
    }

    fn read(s: *Shared, lane: *Lane, i: usize) A.Error!void {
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
        _ = lane.item.reset(.{ .retain_with_limit = @import("../fast/arena.zig").scratch_kept });
        var walk: Walk(*Shared) = .{
            .a = lane.item.allocator(),
            .f = s.f,
            .c = c,
            .d = d,
            .part = .shell,
            .to = s,
            .arguments = &lane.arguments,
        };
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

const Locations = struct {
    a: A,
    list: ArrayList(Place) = .empty,
};

fn Walk(comptime To: type) type {
    const hashing = To != Locations;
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
        arguments: if (hashing) *stability.Arguments else void,
        stack: ArrayList(Place) = .empty,
        /// Bindings and labels, by their first mention.
        places: IdMap(Place, u32) = .empty,

        /// The attributes and the declaration, without the items in it.
        fn shell(w: *Self) A.Error!void {
            const c = w.c;
            const row = c.row(w.d);
            if (hashing) {
                try w.f.scalars(&w.out, w.to, w.d, w.d);
                for (c.definesOpaque(row.place)) |x| try w.to.definition(&w.out, w.d, x);
                for (c.opaqueOwners(w.d)) |x| try w.to.definition(&w.out, w.d, x);
            }
            switch (row.kind) {
                // Names and macros are done with these.
                .use, .extern_crate, .macro => return,
                else => {},
            }
            for (c.attrs(w.d)) |p| try w.node(p);
            try w.drain();
            w.mark(marks.declaration);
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
            const outside = 11;
            const bare = 12;
            const supplied = 13;
            const quoted = 14;
        };

        fn mark(w: *Self, value: u64) void {
            if (hashing) w.out.word(value);
        }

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
            w.stableMacroFacts(p.buffer, t);
        }

        // Inserting an earlier call can renumber the macro contexts without changing either fact.
        fn stableMacroFacts(w: *Self, buffer: ids.Buffer, token_index: u32) void {
            if (w.c.fromOutside(buffer, token_index)) w.out.word(marks.outside);
            if (w.c.sources()[@backingInt(buffer)].tokens.bareAt(token_index)) w.out.word(marks.bare);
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
            if (!hashing) try w.to.list.append(w.to.a, p);
            const t = w.c.ast(p.buffer);
            if (w.c.output(p)) |o| {
                w.mark(marks.output);
                try w.stack.append(w.a, o);
            }
            switch (t.get(p.node)) {
                inline else => |x, tag| {
                    w.mark(@backingInt(tag));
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

        /// Stop at items with their own digests. The enclosing item still depends on its methods' flags.
        fn enter(w: *Self, p: Place, d: Def) A.Error!bool {
            const c = w.c;
            const t = c.ast(p.buffer);
            if (hashing) {
                w.out.word(marks.definition);
                try w.to.definition(&w.out, w.d, d);
            }
            if (item(c, d)) {
                if (!hashing) return false;
                w.out.word(marks.nested);
                switch (t.get(p.node)) {
                    inline else => |x| w.flags(x),
                }
                return false;
            }
            const row = c.row(d);
            const attribute_owner = if (row.kind == .constructor) row.parent else d;
            if (hashing) {
                try w.f.scalars(&w.out, w.to, w.d, d);
                if (attribute_owner != d) try w.f.scalars(&w.out, w.to, w.d, attribute_owner);
            }
            // The syntax tree retains the original `cfg_attr`. Its expansion can change independently.
            for (c.attrs(attribute_owner)) |attr| try w.node(attr);
            if (hashing) {
                w.to.stands(d, w.d, w.part);
                const implicit_closure = row.kind == .closure and t.tag(p.node) != .expr_closure;
                if (implicit_closure) try w.quotedComparisons(p.buffer, p.node);
            }
            return true;
        }

        fn node(w: *Self, p: Place) A.Error!void {
            const c = w.c;
            // `Crate.active` looks through what is around an element; each of those comes here itself.
            if (c.inactive.contains(p)) {
                w.mark(marks.inactive);
                return;
            }
            const t = c.ast(p.buffer);
            const kind = t.tag(p.node);
            if (kind == .doc) return;
            if (!hashing) try w.to.list.append(w.to.a, p);
            if (c.owners.get(p)) |d| {
                if (d != w.d and d.owner() == c.options.id) {
                    if (!try w.enter(p, d)) return;
                }
            }
            if (hashing) {
                w.out.word(@backingInt(kind));
                w.token(p, @backingInt(t.token(p.node)));
                if (try stability.supplied(c, p, w.arguments)) w.out.word(marks.supplied);
                if (c.owners.path(p)) |x| try w.partial(x);
                if (c.found_paths.count() != 0) {
                    if (c.found_paths.get(p)) |paths| {
                        w.out.word(marks.found);
                        w.out.bytes(paths);
                    }
                }
            }
            if (c.output(p)) |o| {
                w.mark(marks.output);
                try w.stack.append(w.a, o);
            }
            switch (t.get(p.node)) {
                .attr => |x| {
                    // Which macro its name means is not in the name.
                    if (hashing) {
                        if (c.builtins.attributes.contracts.get(p)) |k| {
                            inline for (comptime meta.fieldNames(@TypeOf(k))) |name| {
                                w.out.word(@intFromBool(@field(k, name)));
                            }
                            if (!k.law) try w.quoted(extent.conditionWords(w.a, t, c.view(p.buffer), p.node));
                        }
                    }
                    try w.payload(p, x, .none);
                },
                .condition => |x| {
                    if (hashing) try w.quoted(extent.conditionWords(w.a, t, c.view(p.buffer), p.node));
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

        /// Lowering `assert` quotes comparisons in a `code` argument. Other quotes happen during instantiation,
        /// where `mono/quote.zig` prevents reuse.
        fn quotedComparisons(w: *Self, buffer: ids.Buffer, arg: tree.Index) A.Error!void {
            const t = w.c.ast(buffer);
            var sides: ArrayList(tree.Index) = .empty;
            try sides.append(w.a, arg);
            while (sides.pop()) |side| {
                const x = t.as(.expr_binary, extent.comparisonOrAnd(t, side) orelse continue);
                if (x.op == .and_)
                    try sides.appendSlice(w.a, &.{ x.rhs, x.lhs })
                else
                    try w.quoted(extent.expressionText(w.a, t, w.c.view(buffer), side));
            }
        }

        /// The diagnostic reports missing token spellings when it needs the text.
        fn quoted(w: *Self, text: (A.Error || error{MissingTokenSpelling})![]const u8) A.Error!void {
            w.out.word(marks.quoted);
            w.out.bytes(text catch |err| return switch (err) {
                error.OutOfMemory => error.OutOfMemory,
                error.MissingTokenSpelling => {},
            });
        }

        /// What the expansion of a builtin macro left beside its call.
        fn builtin(w: *Self, p: Place, name: tree.Token) A.Error!void {
            const state = &w.c.builtins;
            if (state.offsets.get(p)) |x| {
                if (hashing) {
                    w.out.word(marks.input);
                    for (x.fields) |field| w.out.bytes(w.c.symbols.get(field));
                }
                try w.stack.append(w.a, x.ty);
            }
            if (!hashing) return;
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
                        w.mark(@intFromBool(v != .none));
                        if (!skip and v != .none) try w.stack.append(w.a, .{ .buffer = p.buffer, .node = v });
                    },
                    tree.Token => if (hashing) w.token(p, @backingInt(v)),
                    tree.OptToken => if (hashing) {
                        if (v.unwrap()) |at| w.token(p, @backingInt(at)) else w.out.word(marks.absent);
                    },
                    tree.Range => if (hashing) {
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
                        w.mark(n);
                    },
                    else => if (hashing) w.scalar(v),
                }
            }
            // The last one that is put there is read first.
            mem.reverse(Place, w.stack.items[above..]);
        }
    };
}
