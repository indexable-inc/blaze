//! Import worklist. A read subscribes to its binding, even on a miss. Globs
//! subscribe to module deltas, so adding one item never rescans a module.
const std = @import("std");
const ids = @import("../ids.zig");
const defs = @import("defs.zig");
const Symbols = @import("tt.zig").Symbols;
const Symbol = ids.Symbol;
const Def = ids.Def;
const Ns = defs.Namespace;
const Vis = defs.Visibility;
const A = std.mem.Allocator;
const Map = @import("../map.zig").Map;
const List = std.ArrayList;
const spaces = [_]Ns{ .types, .values, .macros };
const none = std.math.maxInt(u32);

/// Where a path begins. The edition that wrote its first token decides, not that of the crate.
pub const Start = enum {
    /// Its first name is looked up from the inside out.
    scope,
    /// The root of the crate: a path after `::`, or of a `use`, in edition 2015.
    root,
    /// The same path, that an old macro wrote into a crate of a later edition.
    root_or_extern,
    /// A crate: a path after `::` since edition 2018.
    @"extern",
};

pub const Use = struct {
    declaration: Def = .none,
    /// The public name of each segment, only for --rust-version.
    route: []Def = &.{},
    textual: ?Binding = null,
    scope: Def,
    path: []const Symbol,
    /// The crate that a leading `crate` names: the macro's own for `$crate`.
    root: Def,
    alias: ?Symbol = null,
    glob: bool = false,
    start: Start = .scope,
    vis: Vis,
    place: defs.Place,
    token: @import("../syntax/tree.zig").Token,
};

pub const Key = struct {
    scope: Def,
    ns: Ns,
    name: Symbol,

    const Context = struct {
        pub fn hash(_: Context, k: Key) u64 {
            const word = @as(u64, k.scope.raw()) << 32 | @backingInt(k.name);
            const wide = std.math.mulWide(
                u64,
                word ^ 0x9e37_79b9_7f4a_7c15,
                0xe703_7ed1_a0b4_28db + 2 * @as(u64, @backingInt(k.ns)),
            );
            return @as(u64, @truncate(wide)) ^ @as(u64, @truncate(wide >> 64));
        }

        pub fn eql(_: Context, a: Key, b: Key) bool {
            return a.scope == b.scope and a.name == b.name and a.ns == b.ns;
        }
    };
};
const Module = struct {
    associated: bool = false,
    parent: Def = .none,
    block: bool = false,
    /// `#![no_implicit_prelude]`, which also holds for the modules inside.
    bare: bool = false,
    /// Of a body that `splice.zig` reads into a crate that is done: its names are in the solver's tables, so an import
    /// that waits for one hears of it. Also a module, type or trait in the body, which a macro can fill later.
    late: bool = false,
    keys: List(Key) = .empty,
    globs: List(u32) = .empty,
};
const Prim = defs.Prim;
pub const Binding = struct {
    pub fn res(b: Binding) defs.Res {
        if (b.primitive) |p| return .{ .prim = p };
        return .{ .def = b.def };
    }

    /// A named reexport can have a different release from the item it names.
    via: Def = .none,
    primitive: ?Prim = null,
    def: Def,
    vis: Vis,
    problem: ?defs.Code = null,
};
/// How a slot reached its winner. Only the solver needs it.
const Chain = struct {
    weak: bool = true,
    first: u32 = none,
    watch: u32 = none,
};
/// The keys of all modules once nothing changes, and what won each.
const Settled = struct {
    keys: []const Key = &.{},
    winners: []const Winner = &.{},
    /// Open addressing: one more than the place of a key that has a winner, or zero.
    index: []u32 = &.{},
    /// Where each `use m::*` takes a name that `m` gets later.
    globs: []const Glob = &.{},

    const Glob = struct { from: Def, to: Def, vis: Vis };

    /// A compact `Binding` after solving.
    const Winner = extern struct {
        def: Def,
        via: Def = .none,
        /// None for a public one.
        restricted: Def,
        /// One more than its number, or zero for none.
        primitive: u16,
        problem: u16,

        fn of(b: Binding) Winner {
            std.debug.assert(b.vis == .public or b.vis.restricted != Def.none);
            return .{
                .def = b.def,
                .via = b.via,
                .restricted = if (b.vis == .public) .none else b.vis.restricted,
                .primitive = number(b.primitive),
                .problem = number(b.problem),
            };
        }

        fn number(x: anytype) u16 {
            return if (x) |e| @intCast(@backingInt(e) + 1) else 0;
        }
    };

    /// `keys` holds each key once.
    fn of(a: A, keys: []const Key, t: *const Table) !Settled {
        const index = try a.alloc(u32, try std.math.ceilPowerOfTwo(usize, keys.len + keys.len / 2 + 1));
        @memset(index, 0);
        const winners = try a.alloc(Winner, keys.len);
        for (keys, winners, 1..) |key, *w, number| {
            const b = t.winner(key) orelse {
                w.* = .{ .def = .none, .restricted = .none, .primitive = 0, .problem = 0 };
                continue;
            };
            w.* = .of(b);
            put(index, key, @intCast(number));
        }
        var globs: List(Glob) = .empty;
        for (t.uses.items) |u| {
            if (u.use.glob) {
                if (u.source) |from| try globs.append(a, .{ .from = from, .to = u.use.scope, .vis = u.use.vis });
            }
        }
        return .{ .keys = keys, .winners = winners, .index = index, .globs = globs.items };
    }

    fn put(index: []u32, key: Key, number: u32) void {
        var i = Key.Context.hash(.{}, key);
        while (index[@intCast(i & (index.len - 1))] != 0) i +%= 1;
        index[@intCast(i & (index.len - 1))] = number;
    }

    /// `key` is new.
    fn add(s: *Settled, a: A, key: Key, b: Binding) !void {
        const n = s.keys.len;
        const keys = try a.alloc(Key, n + 1);
        @memcpy(keys[0..n], s.keys);
        keys[n] = key;
        const winners = try a.alloc(Winner, n + 1);
        @memcpy(winners[0..n], s.winners);
        winners[n] = .of(b);
        s.keys = keys;
        s.winners = winners;
        // Whoever asks for a key that is not there needs an empty place to stop at.
        if (n + 1 < s.index.len - s.index.len / 8) return put(s.index, key, @intCast(n + 1));
        s.index = try a.alloc(u32, s.index.len * 2);
        @memset(s.index, 0);
        for (keys, winners, 1..) |k, w, number| {
            if (w.def != Def.none or w.primitive != 0 or w.problem != 0) put(s.index, k, @intCast(number));
        }
    }

    fn get(s: Settled, key: Key) ?Binding {
        var i = Key.Context.hash(.{}, key);
        while (true) : (i +%= 1) {
            const number = s.index[@intCast(i & (s.index.len - 1))];
            if (number == 0) return null;
            if (!Key.Context.eql(.{}, key, s.keys[number - 1])) continue;
            const w = s.winners[number - 1];
            return .{
                .def = w.def,
                .via = w.via,
                .vis = if (w.restricted == Def.none) .public else .{ .restricted = w.restricted },
                .primitive = if (w.primitive == 0) null else @fromBackingInt(w.primitive - 1),
                .problem = if (w.problem == 0) null else @fromBackingInt(@intCast(w.problem - 1)),
            };
        }
    }
};
const Subscription = packed struct(u64) { slot: u32, id: u32 };
const Candidate = struct {
    id: u32,
    binding: ?Binding,
    next: u32,
    glob: bool,
};
const Watch = struct { id: u32, next: u32 };
const Pending = struct {
    use: Use,
    source: ?Def = null,
    resolved: ?Def = null,
    primitive: ?Prim = null,
    problem: ?defs.Code = null,
    queued: bool = false,
};
const Event = union(enum) { check: u32, change: Key };
/// How a macro is called. A name that is one word skips the macros of the other sort.
pub const Sort = enum { call, attribute, both };
const Search = struct {
    route: []Def = &.{},
    anchor: ?Def = null,
    scope: Def,
    path: []const Symbol,
    start: Start,
    ns: Ns,
    use: ?u32 = null,
    sort: ?Sort = null,
};
const Answer = struct {
    binding: ?Binding = null,
    rest: u32 = 0,
    problem: ?defs.Code = null,
};

pub const Table = struct {
    /// Valid until `settle`.
    a: A,
    symbols: *Symbols,
    root: Def,
    crate_kw: Symbol,
    self_kw: Symbol,
    super_kw: Symbol,
    underscore: Symbol,
    prelude: ?Def = null,
    macro_prelude: ?Def = null,
    /// Edition 2015, where `no_implicit_prelude` leaves the macros of a `#[macro_use]` in the source, not the
    /// library's.
    old_macros: bool = false,
    open_items: bool = false,
    sealed_ctors: Map(Def, void) = .empty,
    macro_imports: Map(Symbol, Def) = .empty,
    /// Without a row: a macro of the compiler, which says its sort itself.
    sorts: Map(Def, Sort) = .empty,
    dependencies: Map(ids.Crate, *const Table) = .empty,
    faults: List(defs.Fault) = .empty,
    modules: Map(Def, Module) = .empty,
    externs: Map(Symbol, Def) = .empty,
    /// The roots among them that a path began at, until `settle`.
    named: Map(Def, void) = .empty,
    noting: bool = true,
    /// What `winner` reads from `settle` on, in place of `slots` and `winners`.
    settled: ?Settled = null,
    slots: std.HashMapUnmanaged(Key, u32, Key.Context, 80) = .empty,
    winners: List(?Binding) = .empty,
    chains: List(Chain) = .empty,
    uses: List(Pending) = .empty,
    positions: Map(defs.Place, u32) = .empty,
    watches: List(Watch) = .empty,
    watched: Map(Subscription, void) = .empty,
    candidates: List(Candidate) = .empty,
    events: List(Event) = .empty,

    pub fn init(a: A, symbols: *Symbols, root: Def) !Table {
        var t: Table = .{
            .a = a,
            .root = root,
            .symbols = symbols,
            .crate_kw = try sym(symbols, "crate"),
            .self_kw = try sym(symbols, "self"),
            .super_kw = try sym(symbols, "super"),
            .underscore = try sym(symbols, "_"),
        };
        try t.module(root, .none);
        return t;
    }

    pub fn module(t: *Table, def: Def, parent: Def) !void {
        (try t.ensureModule(def)).parent = parent;
    }

    pub fn associated(t: *Table, def: Def) void {
        t.modules.getPtr(def).?.associated = true;
    }

    pub fn block(t: *Table, def: Def, parent: Def) !void {
        const m = try t.ensureModule(def);
        m.parent = parent;
        m.block = true;
    }

    pub fn withoutPrelude(t: *const Table, def: Def) bool {
        var scope = def;
        while (t.home(scope).modules.get(scope)) |m| : (scope = m.parent) if (m.bare) return true;
        return false;
    }

    /// As in rustc, a module without the prelude still has the macros of the compiler from it.
    fn fromPrelude(t: *const Table, q: Search, found: ?Binding) ?Binding {
        const b = found orelse return null;
        if (q.ns == .macros and !t.home(b.def).sorts.contains(b.def)) return b;
        return if (t.withoutPrelude(q.scope)) null else b;
    }

    pub fn enclosingModule(t: *const Table, def: Def) Def {
        var scope = def;
        while (t.home(scope).modules.get(scope)) |m| {
            if (!m.block) break;
            scope = m.parent;
        }
        return scope;
    }

    pub fn blockBinding(t: *const Table, def: Def, ns: Ns, name: Symbol) bool {
        return t.winner(.{ .scope = def, .ns = ns, .name = name }) != null;
    }

    fn ensureModule(t: *Table, def: Def) !*Module {
        const entry = try t.modules.getOrPut(t.a, def);
        if (!entry.found_existing) entry.value_ptr.* = .{ .late = t.settled != null };
        return entry.value_ptr;
    }

    pub fn winner(t: *const Table, key: Key) ?Binding {
        if (t.settled) |s| if (s.get(key)) |b| return b;
        return t.winners.items[t.slots.get(key) orelse return null];
    }

    fn home(t: *const Table, scope: Def) *const Table {
        return if (scope.owner() == t.root.owner()) t else t.dependencies.get(scope.owner()) orelse t;
    }

    pub fn isModule(t: *const Table, scope: Def) bool {
        return t.home(scope).modules.contains(scope);
    }

    pub fn names(t: *const Table, scope: Def) []const Key {
        return if (t.home(scope).modules.get(scope)) |m| m.keys.items else &.{};
    }

    // Only the current crate changes. Imported tables require no subscriptions.
    pub fn borrow(t: *Table, other: *const Table) !void {
        try t.dependencies.put(t.a, other.root.owner(), other);
        var it = other.dependencies.iterator();
        while (it.next()) |e| try t.dependencies.put(t.a, e.key_ptr.*, e.value_ptr.*);
    }

    pub fn external(t: *Table, name: Symbol, def: Def) !void {
        try t.externs.put(t.a, name, def);

        try t.changed(.{ .scope = .none, .name = name, .ns = .types });
    }

    /// The crate that `name` begins a path with.
    pub fn @"extern"(t: *const Table, name: Symbol) !?Def {
        const root = t.externs.get(name) orelse return null;
        // Whoever reads names has a list: before `settle`, and in `splice.zig`.
        if (t.noting) try @constCast(t).named.put(t.a, root, {});
        return root;
    }

    /// The item of the scope that already has the name, also when it is the same one: `extern crate std;` twice.
    pub fn taken(t: *const Table, scope: Def, ns: Ns, name: Symbol) ?Def {
        if (name == t.underscore or name == .empty) return null;
        if (t.settled != null and !t.modules.get(scope).?.late) return null;
        const at = t.candidate(t.slots.get(.{ .scope = scope, .name = name, .ns = ns }) orelse return null, none) orelse
            return null;
        return if (t.candidates.items[at].binding) |b| b.def else null;
    }

    pub fn define(t: *Table, scope: Def, ns: Ns, name: Symbol, def: Def, vis: Vis) !void {
        if (name == t.underscore or name == .empty) return;
        const key: Key = .{ .scope = scope, .name = name, .ns = ns };
        if (t.settled != null and !t.modules.get(scope).?.late) return t.late(key, .{ .def = def, .vis = vis });
        // Also when it is the same one: `extern crate std;` twice.
        if (t.slots.get(key)) |slot| if (t.candidate(slot, none) != null)
            return t.faults.append(t.a, .{
                .place = .{ .buffer = @fromBackingInt(0), .node = .none },
                .token = @fromBackingInt(0),
                .code = .duplicate,
                .text = t.symbols.get(name),
            });
        try t.offer(key, none, .{ .def = def, .vis = vis });
    }

    /// Defines a name in a crate that is done, for `splice.zig`. Nothing that was read before mentions it, so no answer
    /// that was given changes. `error.NotSpliced` where the name means something already.
    fn late(t: *Table, first: Key, binding: Binding) error{ OutOfMemory, NotSpliced }!void {
        var todo: List(struct { scope: Def, vis: Vis }) = .empty;
        defer todo.deinit(t.a);
        try todo.append(t.a, .{ .scope = first.scope, .vis = binding.vis });
        while (todo.pop()) |x| {
            const key: Key = .{ .scope = x.scope, .ns = first.ns, .name = first.name };
            if (t.winner(key) != null) return error.NotSpliced;
            const around = t.query(x.scope, first.ns, &.{first.name}, .scope);
            if (around.problem != null) return error.NotSpliced;
            if (around.binding) |b| if (b.def != binding.def) return error.NotSpliced;
            const s = &t.settled.?;
            try s.add(t.a, key, .{ .def = binding.def, .vis = x.vis });
            const m = t.modules.getPtr(x.scope) orelse return error.NotSpliced;
            const keys = try t.a.alloc(Key, m.keys.items.len + 1);
            @memcpy(keys[0 .. keys.len - 1], m.keys.items);
            keys[keys.len - 1] = key;
            m.keys = .fromOwnedSlice(keys);
            for (s.globs) |g| if (g.from == x.scope and t.visible(x.vis, g.to))
                try todo.append(t.a, .{ .scope = g.to, .vis = if (t.wider(x.vis, g.vis)) g.vis else x.vis });
        }
    }

    /// Whether a `*` of this crate takes `name` from a module of `other`.
    pub fn takes(t: *const Table, other: *const Table, ns: Ns, name: Symbol) bool {
        for (t.settled.?.globs) |g| {
            if (g.from.owner() == other.root.owner()) {
                if (other.winner(.{ .scope = g.from, .ns = ns, .name = name })) |b| {
                    if (t.canImport(b.def, b.vis, g.to)) return true;
                }
            }
        }
        return false;
    }

    pub fn add(t: *Table, use: Use) !void {
        const id: u32 = @intCast(t.uses.items.len);
        try t.positions.put(t.a, use.place, id);
        var kept = use;
        if (use.alias == t.underscore) {
            // A name of its own that no source can write: nothing collides with
            // it, and the trait is in scope here and through a glob.
            var buf: [48]u8 = undefined;
            kept.alias = try sym(
                t.symbols,
                std.fmt.bufPrint(&buf, "_#{d}.{d}", .{ t.root.raw(), id }) catch unreachable,
            );
        }
        try t.uses.append(t.a, .{ .use = kept });
        try t.enqueue(id);
    }

    /// A macro in textual order in front of the import became known after it was read.
    pub fn emitted(t: *Table, id: u32, textual: Binding) !void {
        t.uses.items[id].use.textual = textual;
        try t.enqueue(id);
    }

    fn enqueue(t: *Table, id: u32) !void {
        if (t.uses.items[id].queued) return;
        t.uses.items[id].queued = true;
        try t.events.append(t.a, .{ .check = id });
    }

    /// Use the binding's visibility, since an alias can be narrower than its target.
    /// Blaze needs the constructor for patterns. Rust sees private fields instead.
    pub fn canImport(t: *const Table, d: Def, vis: Vis, from: Def) bool {
        if (!t.visible(vis, from)) return false;
        return t.open_items or d == Def.none or d.owner() == t.root.owner() or !t.home(d).sealed_ctors.contains(d);
    }

    pub fn visible(t: *const Table, vis: Vis, from: Def) bool {
        if (vis == .public) return true;
        var cur = from;
        while (cur != Def.none) {
            if (cur == vis.restricted) return true;
            cur = (t.modules.get(cur) orelse return false).parent;
            if (cur == from) return false;
        }
        return false;
    }

    pub fn wider(t: *const Table, a: Vis, b: Vis) bool {
        return a == .public or (b == .restricted and t.visible(a, b.restricted));
    }

    fn changed(t: *Table, key: Key) !void {
        if (t.slots.get(key)) |slot| {
            var i = t.chains.items[slot].watch;
            while (i != none) {
                const w = t.watches.items[i];
                try t.enqueue(w.id);
                i = w.next;
            }
        }
        if (t.modules.get(key.scope)) |m| {
            if (m.globs.items.len != 0) try t.events.append(t.a, .{ .change = key });
        }
    }

    fn getSlot(t: *Table, key: Key) !u32 {
        const entry = try t.slots.getOrPut(t.a, key);
        if (!entry.found_existing) {
            entry.value_ptr.* = @intCast(t.winners.items.len);
            try t.winners.append(t.a, null);
            try t.chains.append(t.a, .{});
        }
        return entry.value_ptr.*;
    }

    /// The binding that wins among candidates, in any order. A glob's are weak, and two of those may be one item.
    const Best = struct {
        binding: ?Binding = null,
        weak: bool = true,

        fn take(best: *Best, t: *const Table, c: Candidate) void {
            const b = c.binding orelse return;
            if (!best.weak and c.glob) return;
            if (best.binding == null or best.weak != c.glob) {
                best.binding = b;
                best.weak = c.glob;
            } else if (!best.weak or best.binding.?.def != b.def or best.binding.?.primitive != b.primitive) {
                best.binding.?.problem = if (best.weak) .ambiguous else .duplicate;
            } else if (t.wider(b.vis, best.binding.?.vis)) best.binding.?.vis = b.vis;
        }
    };

    /// What import `id` put on a slot, or an item with `none`. Few give the same name, and `Best` reads them all
    /// anyway.
    fn candidate(t: *const Table, at: u32, id: u32) ?u32 {
        var i = t.chains.items[at].first;
        while (i != none) : (i = t.candidates.items[i].next) if (t.candidates.items[i].id == id) return i;
        return null;
    }

    fn offer(t: *Table, key: Key, id: u32, binding: ?Binding) !void {
        const at = if (binding == null) t.slots.get(key) orelse return else try t.getSlot(key);
        const old = t.candidate(at, id);
        if (binding == null and old == null) return;
        const slot = &t.chains.items[at];
        if (old == null) {
            if (slot.first == none) {
                const m = try t.ensureModule(key.scope);
                try m.keys.append(t.a, key);
            }
            const new: u32 = @intCast(t.candidates.items.len);
            try t.candidates.append(t.a, .{
                .id = id,
                .next = slot.first,
                .glob = id != none and t.uses.items[id].use.glob,
                .binding = binding,
            });
            slot.first = new;
        } else {
            const prev = &t.candidates.items[old.?].binding;
            if (std.meta.eql(prev.*, binding)) return;
            prev.* = binding;
        }
        var best: Best = if (old != null) .{} else .{ .binding = t.winners.items[at], .weak = slot.weak };
        var i = slot.first;
        while (i != none) {
            const c = t.candidates.items[i];
            i = if (old != null) c.next else none;
            best.take(t, c);
        }
        slot.weak = best.weak;
        if (std.meta.eql(t.winners.items[at], best.binding)) return;
        t.winners.items[at] = best.binding;
        try t.changed(key);
    }

    /// What the import `id` itself put on `key`.
    fn offered(t: *const Table, key: Key, id: u32) ?Binding {
        if (t.uses.items[id].use.scope != key.scope) return null;
        const at = t.slots.get(key) orelse return null;
        return t.candidates.items[t.candidate(at, id) orelse return null].binding;
    }

    /// The winner that a slot has when nobody asks `id`.
    fn without(t: *const Table, at: u32, id: u32) ?Binding {
        const skip = t.candidate(at, id);
        var best: Best = .{};
        var i = t.chains.items[at].first;
        while (i != none) : (i = t.candidates.items[i].next) {
            if (i != skip) best.take(t, t.candidates.items[i]);
        }
        return best.binding;
    }

    /// An import does not see what it imports itself: `use alloc::alloc;` starts at the crate, also when it is read
    /// again.
    fn read(t: *const Table, key: Key, subscriber: ?u32) A.Error!?Binding {
        if (key.scope != Def.none and key.scope.owner() != t.root.owner()) {
            const b = t.home(key.scope).winner(key) orelse return null;
            if (b.vis != .public) return .{ .def = b.def, .vis = b.vis, .problem = .private };
            return b;
        }
        if (subscriber) |id| {
            // Only the mutable solver supplies a subscription.
            const table = @constCast(t);
            const at = try table.getSlot(key);
            const entry = try table.watched.getOrPut(t.a, .{ .slot = at, .id = id });
            if (!entry.found_existing) {
                const slot = &table.chains.items[at];
                try table.watches.append(t.a, .{ .id = id, .next = slot.watch });
                slot.watch = @intCast(t.watches.items.len - 1);
            }
            if (table.offered(key, id) != null) return table.without(at, id);
        }
        // A crate's name is a module: `use ::hex;` brings no macro `hex`.
        if (key.scope == Def.none) {
            return if (key.ns != .types)
                null
            else
                .{ .def = try t.@"extern"(key.name) orelse return null, .vis = .public };
        }
        return t.winner(key);
    }

    fn fits(t: *const Table, q: Search, found: ?Binding) ?Binding {
        const b = found orelse return null;
        const sort = q.sort orelse return b;
        if (q.path.len != 1 or b.problem != null or b.primitive != null or b.def == Def.none) return b;
        const kind = t.home(b.def).sorts.get(b.def) orelse return b;
        return if (kind == .both or kind == sort) b else null;
    }

    fn search(t: *const Table, q: Search) A.Error!Answer {
        if (q.path.len == 0) return .{};
        if (q.route.len != 0) {
            std.debug.assert(q.route.len >= q.path.len);
            @memset(q.route, Def.none);
        }
        var i: usize = 0;
        const first = q.path[0];
        var scope = q.scope;
        var lexical = q.start == .scope;
        if (first == t.crate_kw) {
            scope = q.anchor orelse t.root;
            lexical = false;
            i = 1;
        } else if (first == t.self_kw or first == t.super_kw) {
            lexical = false;
            scope = t.enclosingModule(scope);
            if (first == t.self_kw) i = 1;
            while (i < q.path.len and q.path[i] == t.super_kw) : (i += 1) {
                scope = t.enclosingModule((t.home(scope).modules.get(scope) orelse return .{}).parent);
                if (scope == Def.none) return .{};
            }
        } else switch (q.start) {
            .scope => {},
            .root, .root_or_extern => scope = t.root,
            .@"extern" => scope = .none,
        }
        return t.tail(q, scope, i, lexical);
    }

    pub fn afterFirst(t: *const Table, scope: Def, first: Def, ns: Ns, path: []const Symbol) A.Error!Answer {
        return t.tail(.{ .scope = scope, .ns = ns, .path = path, .start = .scope }, first, 1, false);
    }

    fn tail(t: *const Table, q: Search, start_scope: Def, consumed: usize, lexical: bool) A.Error!Answer {
        const first = q.path[0];
        var i = consumed;
        var scope = start_scope;
        var found: Binding = .{ .def = scope, .vis = .public };
        while (i < q.path.len) : (i += 1) {
            const ns = if (i + 1 == q.path.len) q.ns else Ns.types;
            var key: Key = .{ .scope = scope, .ns = ns, .name = q.path[i] };
            var result = t.fits(q, try t.read(key, q.use));
            while (result == null and lexical and i == 0) {
                const m = t.home(key.scope).modules.get(key.scope) orelse break;
                if (!m.block) break;
                key.scope = m.parent;
                result = t.fits(q, try t.read(key, q.use));
            }
            if (result == null and i == 0 and ns == .types and (lexical or q.start == .root_or_extern)) {
                key.scope = .none;
                result = t.fits(q, try t.read(key, q.use));
            }
            if (result == null and lexical and i == 0 and ns == .macros and q.use == null) {
                if (t.macro_imports.get(key.name)) |d| {
                    result = t.fits(q, .{ .def = d, .vis = .{ .restricted = t.root } });
                }
                if (!t.old_macros) result = t.fromPrelude(q, result);
            }
            if (result == null and lexical and i == 0 and t.prelude != null) {
                key.scope = t.prelude.?;
                result = t.fromPrelude(q, t.fits(q, try t.read(key, q.use)));
            }
            if (result == null and lexical and i == 0 and ns == .macros and t.macro_prelude != null and q.use == null) {
                key.scope = t.macro_prelude.?;
                result = t.fromPrelude(q, t.fits(q, try t.read(key, null)));
            }
            if (result == null and i == 0 and lexical and ns == .types and q.use != null) {
                const word = t.symbols.get(first);
                if (std.meta.stringToEnum(Prim, word)) |prim| {
                    if (prim != .never) {
                        result = .{ .def = .none, .primitive = prim, .vis = .public };
                    }
                }
            }
            if (result == null and i > 0 and q.use == null and q.ns != .macros) {
                if (t.home(scope).modules.get(scope)) |m| {
                    if (m.associated) return .{ .binding = found, .rest = @intCast(q.path.len - i) };
                }
            }
            found = result orelse return .{};
            if (found.problem) |issue| return .{ .problem = issue };
            if (!t.canImport(found.def, found.vis, q.scope)) return .{ .problem = .private };
            if (q.route.len != 0) q.route[i] = if (found.via == Def.none) found.def else found.via;
            scope = found.def;
            if (i + 1 < q.path.len and !t.isModule(scope)) {
                return .{ .binding = found, .rest = @intCast(q.path.len - i - 1) };
            }
        }
        return .{ .binding = found };
    }

    /// The binding a use in `from` could name, including a restricted re-export.
    pub fn importable(t: *const Table, from: Def, key: Key) ?Def {
        const b = t.home(key.scope).winner(key) orelse return null;
        if (b.problem != null or b.primitive != null or !t.visible(b.vis, from)) return null;
        return b.def;
    }

    pub fn lookup(t: *const Table, scope: Def, ns: Ns, name: Symbol) ?defs.Res {
        const b = t.home(scope).winner(.{ .scope = scope, .ns = ns, .name = name }) orelse return null;
        if (b.problem != null or !t.canImport(b.def, b.vis, .none)) return null;
        return b.res();
    }

    fn query(t: *const Table, scope: Def, ns: Ns, path: []const Symbol, start: Start) Answer {
        // No subscriptions, no allocations.
        return t.search(.{ .scope = scope, .ns = ns, .path = path, .start = start }) catch unreachable;
    }

    // A hygienic crate prefix changes the search root, not the caller's visibility.
    pub fn fromRoot(t: *const Table, scope: Def, root: Def, ns: Ns, path: []const Symbol) ?defs.Partial {
        const a = t.search(.{ .scope = scope, .anchor = root, .ns = ns, .path = path, .start = .scope }) catch
            unreachable;
        return .{ .res = (a.binding orelse return null).res(), .unresolved = a.rest };
    }

    pub fn resolve(t: *const Table, scope: Def, ns: Ns, path: []const Symbol, start: Start) ?defs.Partial {
        return t.resolveThrough(scope, ns, path, start, &.{});
    }

    pub fn resolveThrough(
        t: *const Table,
        scope: Def,
        ns: Ns,
        path: []const Symbol,
        start: Start,
        route: []Def,
    ) ?defs.Partial {
        const a = t.search(.{ .scope = scope, .ns = ns, .path = path, .start = start, .route = route }) catch
            unreachable; // A lookup without subscriptions allocates nothing.
        return .{ .res = (a.binding orelse return null).res(), .unresolved = a.rest };
    }

    pub fn macro(t: *const Table, scope: Def, sort: Sort, path: []const Symbol, start: Start) ?defs.Partial {
        const a = t.search(.{ .scope = scope, .ns = .macros, .path = path, .start = start, .sort = sort }) catch
            unreachable;
        return .{ .res = (a.binding orelse return null).res(), .unresolved = a.rest };
    }

    pub fn problem(t: *const Table, scope: Def, ns: Ns, path: []const Symbol, start: Start) ?defs.Code {
        return t.query(scope, ns, path, start).problem;
    }

    pub fn imported(t: *const Table, place: defs.Place) ?defs.Partial {
        const id = t.positions.get(place) orelse return null;
        const u = t.uses.items[id];
        return .{ .res = if (u.primitive) |p| .{ .prim = p } else if (u.resolved) |d| .{ .def = d } else .err };
    }

    fn spread(t: *Table, id: u32, key: Key) !void {
        const pending = t.uses.items[id];
        if (pending.source != key.scope) return;
        const u = pending.use;
        const b = t.home(key.scope).winner(key);
        var binding: ?Binding = null;
        if (b) |v| {
            if (t.canImport(v.def, v.vis, u.scope)) {
                binding = v;
                if (t.wider(v.vis, u.vis)) binding.?.vis = u.vis;
            }
        }
        try t.offer(.{ .scope = u.scope, .ns = key.ns, .name = key.name }, id, binding);
    }

    /// Whether `b` is the function that a procedural macro of another crate is written as. An import gives the macro
    /// alone.
    fn behindMacro(t: *const Table, ns: Ns, b: Binding) bool {
        return ns == .values and
            b.primitive == null and
            b.def.owner() != t.root.owner() and
            t.home(b.def).sorts.contains(b.def);
    }

    fn check(t: *Table, id: u32) !void {
        const p = &t.uses.items[id];
        const u = p.use;
        p.queued = false;
        p.problem = null;
        p.resolved = null;
        p.primitive = null;
        if (u.path.len == 0) return;
        const path = t.leads(u);
        const self_leaf = path.len != u.path.len;
        const name = u.alias orelse path[path.len - 1];
        var failure: ?defs.Code = null;
        // One namespace that may be exported is enough. The others are imported as widely as they are seen.
        var narrow = false;
        var exported = false;
        for (spaces) |ns| {
            if ((u.glob or self_leaf) and ns != .types) break;
            const route: []Def = if (p.resolved == null) u.route else &.{};
            const a: Answer = if (ns == .macros and u.textual != null)
                .{ .binding = u.textual }
            else
                try t.search(.{
                    .scope = u.scope,
                    .anchor = u.root,
                    .ns = ns,
                    .path = path,
                    .start = u.start,
                    .use = id,
                    .route = route,
                });
            if (a.problem) |issue| failure = issue;
            var imported_binding: ?Binding = null;
            if (a.binding) |b| {
                if (a.rest == 0 and !t.behindMacro(ns, b)) {
                    if (u.glob) {
                        if (t.isModule(b.def) and b.def != u.scope) p.resolved = b.def;
                    } else {
                        if (p.resolved == null) {
                            p.resolved = b.def;
                            p.primitive = b.primitive;
                        }
                        imported_binding = .{
                            .def = b.def,
                            .primitive = b.primitive,
                            .vis = u.vis,
                            .via = u.declaration,
                        };
                        if (!t.wider(b.vis, u.vis)) {
                            imported_binding.?.vis = b.vis;
                            narrow = true;
                        } else exported = true;
                    }
                }
            }
            if (!u.glob) try t.offer(.{ .scope = u.scope, .name = name, .ns = ns }, id, imported_binding);
        }
        if (narrow and !exported) p.problem = .private;
        if (p.resolved == null) p.problem = failure orelse .unresolved_import;
        if (u.glob and u.start == .scope) {
            // `use a::*;` where `a` has another `a`: the path could mean either.
            const first: Key = .{ .scope = u.scope, .ns = .types, .name = path[0] };
            if (t.offered(first, id)) |mine| {
                const one = try t.search(.{
                    .scope = u.scope,
                    .anchor = u.root,
                    .ns = .types,
                    .path = path[0..1],
                    .start = .scope,
                    .use = id,
                });
                if (one.binding) |seen| {
                    if (seen.def != mine.def) {
                        p.problem = .ambiguous;
                    }
                }
            }
        }
        if (u.glob and p.resolved != p.source) {
            if (p.source) |old| {
                for (t.names(old)) |key| try t.offer(.{ .scope = u.scope, .name = key.name, .ns = key.ns }, id, null);
            }
            p.source = p.resolved;
            if (p.source) |src| {
                if (src.owner() == t.root.owner()) try t.modules.getPtr(src).?.globs.append(t.a, id);
                for (t.names(src)) |key| try t.spread(id, key);
            }
        }
    }

    pub fn solve(t: *Table) !void {
        var i: usize = 0;
        while (i < t.events.items.len) : (i += 1) {
            // A self-invalidating alias cycle cannot yield a usable fixed point.
            if (i > 64 * (1 + t.uses.items.len + t.candidates.items.len + t.watches.items.len)) {
                const last = for (0..t.events.items.len - i) |k| {
                    if (t.events.items[i + k] == .check) break t.events.items[i + k].check;
                } else 0;
                const u = t.uses.items[last].use;
                try t.faults.append(t.a, .{
                    .place = u.place,
                    .token = u.token,
                    .code = .gap,
                    .text = "unstable import cycle",
                });
                break;
            }
            switch (t.events.items[i]) {
                .check => |id| try t.check(id),
                .change => |key| for (t.modules.get(key.scope).?.globs.items) |id| try t.spread(id, key),
            }
        }
        t.events.clearRetainingCapacity();
    }

    /// Keep what a lookup reads, at its exact size. The solver's tables go with `t.a`.
    /// The crate has recorded every import on its place by now.
    pub fn settle(t: *Table, keep: A) !void {
        t.externs = try t.externs.clone(keep);
        t.named = .empty;
        t.noting = false;
        t.dependencies = try t.dependencies.clone(keep);
        t.macro_imports = try t.macro_imports.clone(keep);
        t.sorts = try t.sorts.clone(keep);
        t.sealed_ctors = try t.sealed_ctors.clone(keep);
        t.modules = try t.modules.clone(keep);
        var n: usize = 0;
        var it = t.modules.valueIterator();
        while (it.next()) |m| n += m.keys.items.len;
        const keys = try keep.alloc(Key, n);
        var used: usize = 0;
        it = t.modules.valueIterator();
        while (it.next()) |m| {
            const own = keys[used..][0..m.keys.items.len];
            @memcpy(own, m.keys.items);
            used += own.len;
            m.keys = .fromOwnedSlice(own);
            m.globs = .empty;
        }
        t.settled = try .of(keep, keys, t);
        t.slots = .empty;
        t.winners = .empty;
        t.uses = .empty;
        t.positions = .empty;
        t.chains = .empty;
        t.watches = .empty;
        t.watched = .empty;
        t.candidates = .empty;
        t.events = .empty;
        t.faults = .empty;
        t.a = undefined;
    }

    /// The path of what `u` names: `a::{self}` is `a`.
    fn leads(t: *const Table, u: Use) []const Symbol {
        const itself = u.path.len > 1 and u.path[u.path.len - 1] == t.self_kw;
        return u.path[0 .. u.path.len - @intFromBool(itself)];
    }

    /// Whether `id` names what an item or an import before it has named: the first of two is no mistake.
    fn follows(t: *const Table, key: Key, id: u32) bool {
        const at = t.slots.get(key) orelse return false;
        if (t.candidate(at, id) == null) return false;
        var i = t.chains.items[at].first;
        while (i != none) : (i = t.candidates.items[i].next) {
            const c = t.candidates.items[i];
            if (!c.glob and c.binding != null and (c.id == none or c.id < id)) return true;
        }
        return false;
    }

    pub fn finish(t: *Table) !void {
        try t.solve();
        for (t.uses.items, 0..) |p, id| {
            const u = p.use;
            var issue = p.problem;
            if (!u.glob and u.path.len != 0) {
                const path = t.leads(u);
                const name = u.alias orelse path[path.len - 1];
                for (spaces) |ns| {
                    const key: Key = .{ .scope = u.scope, .ns = ns, .name = name };
                    const b = t.winner(key) orelse continue;
                    if (b.problem == .duplicate and t.follows(key, @intCast(id))) issue = .duplicate;
                }
            }
            if (issue) |code| {
                try t.faults.append(t.a, .{
                    .place = u.place,
                    .token = u.token,
                    .code = code,
                    .text = if (u.path.len == 0) "empty import" else t.symbols.get(u.path[u.path.len - 1]),
                });
            }
        }
    }
};

fn sym(s: *Symbols, text: []const u8) !Symbol {
    return try s.intern(text);
}

test "rust.names imports wake late aliases, retract shadowed globs and preserve privacy" {
    const testing = std.testing;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const s = try a.create(Symbols);
    try s.init(a);
    defer s.deinit();
    const c: ids.Crate = @fromBackingInt(1);
    const root = try Def.init(c, 0);
    const left = try Def.init(c, 1);
    const right = try Def.init(c, 2);
    const x = try Def.init(c, 3);
    const y = try Def.init(c, 4);
    var t = try Table.init(a, s, root);
    const l = try sym(s, "l");
    const r = try sym(s, "r");
    const item = try sym(s, "item");
    const alias = try sym(s, "alias");
    const secret = try sym(s, "hidden");
    try t.module(left, root);
    try t.module(right, root);
    try t.define(root, .types, l, left, .public);
    try t.define(root, .types, r, right, .public);
    const at: defs.Place = .{ .buffer = @fromBackingInt(0), .node = .none };
    const glob: Use = .{
        .scope = root,
        .root = root,
        .path = &.{l},
        .glob = true,
        .vis = .public,
        .place = at,
        .token = @fromBackingInt(0),
    };
    var single = glob;
    single.glob = false;
    single.path = &.{item};
    single.alias = alias;
    single.place.node = @fromBackingInt(1);
    try t.add(single);
    try t.add(glob);
    var other = glob;
    other.place.node = @fromBackingInt(2);
    other.path = &.{r};
    try t.add(other);
    try t.solve();
    try t.define(left, .values, item, x, .public);
    try t.define(left, .types, secret, x, .{ .restricted = left });
    try t.solve();
    try testing.expectEqual(x, t.lookup(root, .values, alias).?.def);
    try testing.expectEqual(defs.Code.private, t.problem(right, .types, &.{ t.crate_kw, l, secret }, .scope).?);
    try testing.expect(t.lookup(root, .types, secret) == null);
    try t.define(right, .values, item, y, .public);
    try t.solve();
    try testing.expectEqual(defs.Code.ambiguous, t.problem(root, .values, &.{item}, .scope).?);
    try testing.expect(t.lookup(root, .values, alias) == null);
    try t.define(root, .values, item, y, .public);
    try t.define(root, .types, item, x, .public);
    try t.finish();
    try testing.expectEqual(0, t.faults.items.len);
    try testing.expectEqual(x, t.imported(single.place).?.res.def);
    try testing.expectEqual(y, t.lookup(root, .values, alias).?.def);
    try testing.expectEqual(1, t.resolve(root, .values, &.{ alias, item }, .scope).?.unresolved);

    const dep = try Def.init(@fromBackingInt(2), 0);
    var consumer = try Table.init(a, s, dep);
    try consumer.external(alias, root);
    try consumer.borrow(&t);
    try testing.expectEqual(y, consumer.resolve(dep, .values, &.{ alias, item }, .@"extern").?.res.def);
    consumer.prelude = root;
    try testing.expectEqual(x, consumer.resolve(dep, .types, &.{item}, .scope).?.res.def);
    // A private item beside a public one of the same name does not stop the export of the public one.
    const both = try sym(s, "both");
    const out = try sym(s, "out");
    const narrow = try sym(s, "narrow");
    try consumer.define(dep, .types, both, x, .{ .restricted = dep });
    try consumer.define(dep, .values, both, y, .public);
    try consumer.define(dep, .values, secret, y, .{ .restricted = dep });
    for ([_]Symbol{ both, secret }, [_]Symbol{ out, narrow }, 10..) |from, to, node| {
        try consumer.add(.{
            .scope = dep,
            .root = dep,
            .path = try a.dupe(Symbol, &.{from}),
            .alias = to,
            .vis = .public,
            .place = .{ .buffer = at.buffer, .node = @fromBackingInt(@as(u32, @intCast(node))) },
            .token = @fromBackingInt(0),
        });
    }
    try consumer.solve();
    try testing.expectEqual(null, consumer.uses.items[0].problem);
    try testing.expectEqual(defs.Code.private, consumer.uses.items[1].problem.?);
    try testing.expectEqual(dep, consumer.winner(.{ .scope = dep, .ns = .types, .name = out }).?.vis.restricted);
    try testing.expectEqual(.public, consumer.winner(.{ .scope = dep, .ns = .values, .name = out }).?.vis);
    // An import may begin in the prelude too.
    const own = try sym(s, "own");
    try consumer.add(.{
        .scope = dep,
        .root = dep,
        .path = &.{item},
        .alias = own,
        .vis = .public,
        .place = at,
        .token = @fromBackingInt(0),
    });
    try consumer.solve();
    try testing.expectEqual(y, consumer.lookup(dep, .values, own).?.def);
    try testing.expect(consumer.resolve(dep, .types, &.{alias}, .root) == null);
    try testing.expectEqual(root, consumer.resolve(dep, .types, &.{alias}, .scope).?.res.def);
    try testing.expectEqual(root, consumer.resolve(dep, .types, &.{alias}, .root_or_extern).?.res.def);
    try testing.expectEqual(root, consumer.resolve(dep, .types, &.{alias}, .@"extern").?.res.def);
    // What is kept says the same of every key.
    for ([_]*Table{ &consumer, &t }) |table| {
        const slots = table.slots;
        const winners = table.winners.items;
        try table.settle(a);
        var it = slots.iterator();
        while (it.next()) |e| try testing.expectEqualDeep(winners[e.value_ptr.*], table.winner(e.key_ptr.*));
        try testing.expectEqual(null, table.winner(.{ .scope = dep, .ns = .macros, .name = own }));
    }
}
