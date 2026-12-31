//! Checked bodies and graphs of one crate as bytes that every program can read. A program numbers its crates, terms and
//! symbols as it meets them, so a record has numbers of its own, by the order in which it met them, and tables that say
//! what they are. `Writer` makes a record of what a program found out, `Record` reads one in place.
//! Two programs that found out the same about a crate make the same bytes.
const std = @import("std");
const ids = @import("../ids.zig");
const ty = @import("ty.zig");
const squeeze = @import("../../fast/squeeze.zig");
const IdMap = @import("../map.zig").Map;
const Symbols = @import("../symbols.zig").Symbols;
const Def = ids.Def;
const Symbol = ids.Symbol;
const Term = ty.Term;
const Arg = ty.Arg;
const Kind = ty.Kind;
const A = std.mem.Allocator;
pub const Sum = std.hash.Wyhash;
const ArrayList = std.ArrayList;
const atomic = std.atomic;
const math = std.math;
const mem = std.mem;
const assert = std.debug.assert;
const meta = std.meta;

fn numbered(comptime T: type) bool {
    return T == Term or T == Arg or T == Def or T == Symbol;
}

/// A crate has one file for what each stage finds out, so that a change to a later one keeps those of the earlier.
pub const Part = enum(u2) { checked, graph, contracts };
pub const Records = [std.enums.values(Part).len]?*Record;
/// `asked` is one row at item 0.
pub const Topic = enum(u32) { checked, graph, graph_in_const, asked, instance, names, contracts };
/// Stands for all of a program's own crates, where definitions go by names that an edit elsewhere leaves alone.
pub const own_key: Key = @splat(0xff);
const own_crate = math.maxInt(u11);
/// Restricts serialized definitions to crates strictly below `limit`, plus one optional isolated target crate `extra`.
pub const CrateScope = struct {
    limit: usize,
    extra: ?usize = null,

    pub fn allowsCrate(s: CrateScope, crate: usize) bool {
        return crate < s.limit or (s.extra != null and crate == s.extra.?);
    }

    pub fn allowsDef(s: CrateScope, d: Def) bool {
        return d == Def.none or (!d.isMade() and s.allowsCrate(d.crate));
    }

    pub fn restricts(s: CrateScope, total_crates: usize) bool {
        if (s.limit >= total_crates) return false;
        if (s.extra) |extra| {
            if (s.limit + 1 == total_crates and extra == s.limit) return false;
        }
        return true;
    }
};

/// The definitions of a program's own crates, which are those from `below` on, with a name for each.
pub const Own = struct {
    offsets: []const usize,
    below: usize,
    names: []const u128,
    /// Optional crate scope. Any definition outside `scope` is rejected with `error.CrateOutOfBounds`.
    scope: ?CrateScope = null,

    fn position(o: Own, d: Def) ?usize {
        if (d.isMade() or d == Def.none or d.crate >= o.offsets.len) return null;
        const at = o.offsets[d.crate] + d.index;
        return if (at < o.below) null else at - o.below;
    }
};
/// Where the bytes of one answer are. Sorted by `item`, then by `topic`.
pub const Row = extern struct {
    item: u32,
    topic: Topic,
    /// Counts from the start of the bodies.
    at: u64,
    len: u32,
    /// Bytes at the start that are read once. A graph's columns follow and are read by each instance.
    front: u32,
    sum: u64,

    fn before(_: void, x: Row, y: Row) bool {
        return order(.{ x.item, x.topic }, y) == .lt;
    }

    fn order(key: struct { u32, Topic }, y: Row) math.Order {
        const items = math.order(key[0], y.item);
        return if (items != .eq) items else math.order(@backingInt(key[1]), @backingInt(y.topic));
    }
};

/// Names a crate in every program: `verdicts.zig` gives a crate the key of all that it is made from.
pub const Key = [32]u8;
const magic: u64 = 0x32797064_6f625a42;
pub const Header = extern struct {
    /// Of all that follows, up to the bodies.
    sum: u64 = 0,
    magic: u64 = magic,
    key: Key,
    /// Of the sources of the stages whose answers `asked` holds.
    above: Key,
    crates: u32,
    symbols: u32,
    terms: u32,
    rows: u32,
    text: u32,
    term_bytes: u32,
    bodies: u64,

    pub fn plan(h: *const Header) [7]usize {
        // The keys, the ends of the symbols and their text, the ends of the terms and their bytes, the rows, the
        // bodies.
        const sizes = [_]usize{
            @as(usize, h.crates) * @sizeOf(Key), @as(usize, h.symbols) * 4,
            h.text,                              @as(usize, h.terms) * 4,
            h.term_bytes,                        @as(usize, h.rows) * @sizeOf(Row),
        };
        var at: [7]usize = undefined;
        at[0] = @sizeOf(Header);
        for (sizes, 0..) |size, i| at[i + 1] = mem.alignForward(usize, at[i] + size, 8);
        return at;
    }
};

/// Whether `bytes` begins a structurally valid `Record` header for `key` whose declared size equals `total_bytes`.
pub fn headerMatches(bytes: []align(8) const u8, key: Key, total_bytes: usize) bool {
    if (bytes.len < @sizeOf(Header) or total_bytes < @sizeOf(Header)) return false;
    const head: *const Header = @ptrCast(bytes.ptr);
    if (head.magic != magic or !mem.eql(u8, &head.key, &key)) return false;
    const at = head.plan();
    return at[6] <= total_bytes and total_bytes - at[6] == head.bodies;
}

/// Memoized variant of `termInScope` sharing `cache` (allocated in `cache_a`) across rows for one `scope`.
/// Iterative (no recursion on type depth); relies on `ty.Types` being an immutable DAG.
pub fn termInScopeCached(
    cache_a: A,
    work_a: A,
    ts: ty.Types,
    root: Term,
    scope: CrateScope,
    cache: *IdMap(Term, bool),
) A.Error!bool {
    if (ty.isKnown(root)) return true;
    if (cache.get(root)) |ok| return ok;
    const Frame = struct { t: Term, checked: bool };
    var stack: ArrayList(Frame) = .empty;
    defer stack.deinit(work_a);
    try stack.append(work_a, .{ .t = root, .checked = false });
    while (stack.pop()) |frame| {
        if (ty.isKnown(frame.t)) continue;
        assert(!frame.t.isLocal());
        if (cache.get(frame.t) != null) continue;
        const kind = ts.get(frame.t);
        if (!frame.checked) {
            var direct_ok = true;
            switch (kind) {
                .list => {},
                inline else => |x| if (@typeInfo(@TypeOf(x)) == .@"struct")
                    inline for (comptime meta.fieldNames(@TypeOf(x))) |name| {
                        if (@FieldType(@TypeOf(x), name) == Def and !scope.allowsDef(@field(x, name))) {
                            direct_ok = false;
                        }
                    },
            }
            if (!direct_ok) {
                try cache.put(cache_a, frame.t, false);
                continue;
            }
            try stack.append(work_a, .{ .t = frame.t, .checked = true });
            switch (kind) {
                .list => |items| for (items) |x| {
                    const child = x.term();
                    if (!ty.isKnown(child) and cache.get(child) == null) {
                        try stack.append(work_a, .{ .t = child, .checked = false });
                    }
                },
                inline else => |x| if (@typeInfo(@TypeOf(x)) == .@"struct")
                    inline for (comptime meta.fieldNames(@TypeOf(x))) |name| {
                        const F = @FieldType(@TypeOf(x), name);
                        if (F == Term) {
                            const child = @field(x, name);
                            if (!ty.isKnown(child) and cache.get(child) == null) {
                                try stack.append(work_a, .{ .t = child, .checked = false });
                            }
                        }
                        if (F == Arg) {
                            const child = @field(x, name).term();
                            if (!ty.isKnown(child) and cache.get(child) == null) {
                                try stack.append(work_a, .{ .t = child, .checked = false });
                            }
                        }
                    },
            }
        } else {
            var all_ok = true;
            switch (kind) {
                .list => |items| for (items) |x| {
                    const child = x.term();
                    if (!ty.isKnown(child) and !cache.get(child).?) {
                        all_ok = false;
                        break;
                    }
                },
                inline else => |x| if (@typeInfo(@TypeOf(x)) == .@"struct")
                    inline for (comptime meta.fieldNames(@TypeOf(x))) |name| {
                        const F = @FieldType(@TypeOf(x), name);
                        if (F == Term) {
                            const child = @field(x, name);
                            if (!ty.isKnown(child) and !cache.get(child).?) all_ok = false;
                        }
                        if (F == Arg) {
                            const child = @field(x, name).term();
                            if (!ty.isKnown(child) and !cache.get(child).?) all_ok = false;
                        }
                    },
            }
            try cache.put(cache_a, frame.t, all_ok);
        }
    }
    return cache.get(root).?;
}

/// Returns whether every `Def` reachable inside `root` is `Def.none` or permitted by `scope`.
/// Iterative (no recursion on type depth).
pub fn termInScope(a: A, ts: ty.Types, root: Term, scope: CrateScope) A.Error!bool {
    var cache: IdMap(Term, bool) = .empty;
    defer cache.deinit(a);
    return termInScopeCached(a, a, ts, root, scope, &cache);
}

/// Returns whether every `Def` reachable inside `root` is `Def.none` or lies strictly below crate `limit`.
pub fn termInLimit(a: A, ts: ty.Types, root: Term, limit: usize) A.Error!bool {
    return termInScope(a, ts, root, .{ .limit = limit });
}

pub const Writer = struct {
    /// Freed all at once.
    a: A,
    ts: ty.Types,
    text: *const Symbols,
    crates: ArrayList(u11) = .empty,
    crate_of: IdMap(u32, u32) = .empty,
    symbols: ArrayList(Symbol) = .empty,
    symbol_of: IdMap(Symbol, u32) = .empty,
    term_ends: ArrayList(u32) = .empty,
    term_bytes: ArrayList(u8) = .empty,
    term_of: IdMap(Term, u32) = .empty,
    rows: ArrayList(Row) = .empty,
    bodies: ArrayList(u8) = .empty,
    above: Key = @splat(0),
    /// Names the definitions of the program's own crates. The caller writes `own_names` as a row.
    own: ?Own = null,
    own_names: ArrayList(u128) = .empty,
    own_of: IdMap(u32, u32) = .empty,
    /// `squeeze` asks for numbers where nothing can fail.
    failed: ?error{ OutOfMemory, GapMadeItem, TooManyDefinitions, CrateOutOfBounds } = null,

    const Bytes = squeeze.WriterBy(*Writer);
    pub const Error = error{ OutOfMemory, GapMadeItem, TooManyDefinitions, CrateOutOfBounds, GapBodySize, TornRecord };

    pub fn moves(comptime V: type) bool {
        return numbered(V);
    }

    pub fn out(w: *Writer, comptime V: type, v: V) V {
        if (w.failed != null) return v;
        return w.number(V, v) catch |err| {
            w.failed = err;
            return v;
        };
    }

    fn number(w: *Writer, comptime V: type, v: V) !V {
        if (V == Term) return w.term(v);
        if (V == Arg) return .of(v.sort, try w.term(v.term()));
        if (V == Def) {
            if (v == Def.none) return v;
            if (v.isMade()) return error.GapMadeItem;
            if (w.own) |own| {
                if (own.scope) |scope| if (!scope.allowsCrate(v.crate)) return error.CrateOutOfBounds;
            }
            const mine = if (w.own) |own| own.position(v) else null;
            const slot = try w.crate_of.getOrPut(w.a, if (mine != null) own_crate else v.crate);
            if (!slot.found_existing) {
                slot.value_ptr.* = @intCast(w.crates.items.len);
                try w.crates.append(w.a, if (mine != null) own_crate else v.crate);
            }
            if (mine) |at| {
                const known = try w.own_of.getOrPut(w.a, @intCast(at));
                if (!known.found_existing) {
                    known.value_ptr.* = @intCast(w.own_names.items.len);
                    try w.own_names.append(w.a, w.own.?.names[at]);
                }
                return .init(
                    @fromBackingInt(slot.value_ptr.*),
                    math.cast(@FieldType(Def, "index"), known.value_ptr.*) orelse return error.TooManyDefinitions,
                );
            }
            return .init(@fromBackingInt(slot.value_ptr.*), v.index);
        }
        if (v == .empty) return v;
        const slot = try w.symbol_of.getOrPut(w.a, v);
        if (!slot.found_existing) {
            try w.symbols.append(w.a, v);
            slot.value_ptr.* = @intCast(w.symbols.items.len);
        }
        return @fromBackingInt(slot.value_ptr.*);
    }

    fn term(w: *Writer, t: Term) error{ OutOfMemory, GapMadeItem, TooManyDefinitions, CrateOutOfBounds }!Term {
        if (ty.isKnown(t)) return t;
        assert(!t.isLocal());
        if (w.term_of.get(t)) |n| return @fromBackingInt(n);
        const kind = w.ts.get(t);
        // The parts come first, so that a reader ends, and so that nothing is added while this one is written.
        switch (kind) {
            .list => |items| for (items) |x| {
                _ = try w.term(x.term());
            },
            inline else => |x| if (@typeInfo(@TypeOf(x)) == .@"struct")
                inline for (comptime meta.fieldNames(@TypeOf(x))) |name| {
                    const F = @FieldType(@TypeOf(x), name);
                    if (F == Term) _ = try w.term(@field(x, name));
                    if (F == Arg) _ = try w.term(@field(x, name).term());
                },
        }
        var b: Bytes = .{ .by = w, .a = w.a, .bytes = w.term_bytes };
        const at = b.bytes.items.len;
        try b.one(Kind, &kind);
        w.term_bytes = b.bytes;
        // A term with a number, whose bytes name nothing, would pass in the next body that has it.
        if (w.failed) |err| {
            w.term_bytes.shrinkRetainingCapacity(at);
            return err;
        }
        try w.term_ends.append(w.a, math.cast(u32, w.term_bytes.items.len) orelse return error.OutOfMemory);
        const n: u32 = @intCast(ty.known_terms + w.term_ends.items.len - 1);
        try w.term_of.put(w.a, t, n);
        const mine: Term = @fromBackingInt(n);
        if (mine.isLocal()) return error.OutOfMemory;
        return mine;
    }

    fn hasNumbered(comptime T: type) bool {
        if (numbered(T)) return true;
        return switch (@typeInfo(T)) {
            .pointer => |p| hasNumbered(p.child),
            .optional => |o| hasNumbered(o.child),
            .array => |arr| hasNumbered(arr.child),
            .@"struct" => |s| if (s.layout == .@"packed") false else inline for (comptime meta.fieldNames(T)) |name| {
                if (hasNumbered(@FieldType(T, name))) break true;
            } else false,
            .@"union" => inline for (comptime meta.fieldNames(T)) |name| {
                if (hasNumbered(@FieldType(T, name))) break true;
            } else false,
            else => false,
        };
    }

    fn hasPointer(comptime T: type) bool {
        return switch (@typeInfo(T)) {
            .pointer => true,
            .optional => |o| hasPointer(o.child),
            .@"struct", .@"union" => inline for (comptime meta.fieldNames(T)) |name| {
                if (hasPointer(@FieldType(T, name))) break true;
            } else false,
            else => false,
        };
    }

    /// Pre-interns all `Term`, `Arg`, `Def`, and `Symbol` values reachable in `x` in the exact encounter order of
    /// `squeeze.WriterBy(*Writer).one`, skipping non-numbered subtrees at compile time.
    pub fn intern(w: *Writer, comptime T: type, x: *const T) void {
        w.internNext(T, x);
    }

    fn internNext(w: *Writer, comptime T: type, x: *const T) void {
        if (comptime !hasNumbered(T)) return;
        w.internValue(T, x);
        if (comptime hasPointer(T)) w.internBehind(T, x);
    }

    fn internValue(w: *Writer, comptime T: type, v: *const T) void {
        if (comptime !hasNumbered(T)) return;
        if (comptime numbered(T)) {
            _ = w.out(T, v.*);
            return;
        }
        switch (@typeInfo(T)) {
            .array => |arr| for (v) |*inner| w.internValue(arr.child, inner),
            .optional => |o| if (v.*) |*inner| w.internValue(o.child, inner),
            .@"struct" => |s| if (s.layout != .@"packed") inline for (comptime meta.fieldNames(T)) |name| {
                w.internValue(@FieldType(T, name), &@field(v, name));
            },
            .@"union" => switch (v.*) {
                inline else => |*x| w.internValue(meta.Child(@TypeOf(x)), x),
            },
            else => {},
        }
    }

    fn internBehind(w: *Writer, comptime T: type, v: *const T) void {
        if (comptime !hasNumbered(T)) return;
        switch (@typeInfo(T)) {
            .pointer => |p| if (p.size == .slice) {
                if (comptime hasPointer(p.child)) {
                    for (v.*) |*x| w.internNext(p.child, x);
                } else {
                    for (v.*) |*x| w.internValue(p.child, x);
                }
            } else w.internNext(p.child, v.*),
            .optional => |o| if (v.*) |*inner| w.internBehind(o.child, inner),
            .@"struct" => inline for (comptime meta.fieldNames(T)) |name| {
                if (comptime hasPointer(@FieldType(T, name))) w.internBehind(@FieldType(T, name), &@field(v, name));
            },
            .@"union" => switch (v.*) {
                inline else => |*x| if (comptime hasPointer(meta.Child(@TypeOf(x))))
                    w.internBehind(meta.Child(@TypeOf(x)), x),
            },
            else => {},
        }
    }

    /// Read-only view of an interned `Writer` for lock-free parallel encoding.
    pub const Lookup = struct {
        w: *const Writer,

        pub const RowBytes = squeeze.WriterBy(*const Lookup);

        pub fn moves(comptime V: type) bool {
            return numbered(V);
        }

        pub fn out(l: *const Lookup, comptime V: type, v: V) V {
            if (V == Term) {
                if (ty.isKnown(v)) return v;
                assert(!v.isLocal());
                return @fromBackingInt(l.w.term_of.get(v).?);
            }
            if (V == Arg) return .of(v.sort, l.out(Term, v.term()));
            if (V == Def) {
                if (v == Def.none) return v;
                assert(!v.isMade());
                const mine = if (l.w.own) |own| own.position(v) else null;
                const crate_slot = l.w.crate_of.get(if (mine != null) own_crate else v.crate).?;
                if (mine) |at| {
                    const idx = l.w.own_of.get(@intCast(at)).?;
                    const def: Def = .{ .crate = @intCast(crate_slot), .index = @intCast(idx) };
                    assert(def != Def.none);
                    return def;
                }
                const def: Def = .{ .crate = @intCast(crate_slot), .index = v.index };
                assert(def != Def.none);
                return def;
            }
            if (v == .empty) return v;
            return @fromBackingInt(l.w.symbol_of.get(v).?);
        }

        pub fn bytes(l: *const Lookup, a: A) RowBytes {
            return .{ .by = l, .a = a };
        }
    };

    pub fn lookup(w: *const Writer) Lookup {
        assert(w.failed == null);
        return .{ .w = w };
    }

    /// Pre-sizes term and definition interning tables from a prior record's dimensions to avoid repeated rehashes.
    pub fn reserveFrom(w: *Writer, prev: *const Record) A.Error!void {
        const terms = prev.head.terms;
        if (terms != 0) {
            try w.term_of.ensureTotalCapacity(w.a, terms + terms / 8);
            try w.term_ends.ensureTotalCapacity(w.a, terms + terms / 8);
            try w.term_bytes.ensureTotalCapacity(w.a, prev.head.term_bytes + prev.head.term_bytes / 8);
        }
        if (prev.own) |own| {
            if (own.len != 0) {
                const cap: u32 = @intCast(own.len + own.len / 8);
                try w.own_of.ensureTotalCapacity(w.a, cap);
                try w.own_names.ensureTotalCapacity(w.a, cap);
            }
        }
    }

    /// `a` is where the bytes grow.
    pub fn bytes(w: *Writer, a: A) Bytes {
        return .{ .by = w, .a = a };
    }

    /// Keeps the answer that `parts` hold. The first of them is read once, and the others by each instance.
    pub fn row(w: *Writer, item: u32, topic: Topic, parts: []const []const u8) !void {
        if (w.failed) |err| return err;
        const at = w.bodies.items.len;
        for (parts) |x| try w.bodies.appendSlice(w.a, x);
        const all = w.bodies.items[at..];
        try w.rows.append(w.a, .{
            .item = item,
            .topic = topic,
            .at = at,
            .len = math.cast(u32, all.len) orelse return error.GapBodySize,
            .front = @intCast(parts[0].len),
            .sum = Sum.hash(at, all),
        });
    }

    fn finishInto(
        w: *Writer,
        out_a: A,
        key: Key,
        keys: []const Key,
        bodies_len: u64,
        tail: ?[]const u8,
    ) ![]align(8) const u8 {
        mem.sortUnstable(Row, w.rows.items, {}, Row.before);
        const crates = try w.a.alloc(Key, w.crates.items.len);
        for (w.crates.items, crates) |n, *to| to.* = if (w.own != null and n == own_crate) own_key else keys[n];
        var text: ArrayList(u8) = .empty;
        const ends = try w.a.alloc(u32, w.symbols.items.len);
        for (w.symbols.items, ends) |x, *end| {
            try text.appendSlice(w.a, w.text.get(x));
            end.* = math.cast(u32, text.items.len) orelse return error.GapBodySize;
        }
        var head: Header = .{
            .key = key,
            .above = w.above,
            .crates = @intCast(crates.len),
            .symbols = @intCast(ends.len),
            .terms = @intCast(w.term_ends.items.len),
            .rows = @intCast(w.rows.items.len),
            .text = @intCast(text.items.len),
            .term_bytes = @intCast(w.term_bytes.items.len),
            .bodies = bodies_len,
        };
        const at = head.plan();
        const extra = if (tail) |t| t.len else 0;
        const buf = try out_a.alignedAlloc(u8, .@"8", at[6] + extra);
        @memset(buf[0..at[6]], 0);
        const parts = [_][]const u8{
            mem.sliceAsBytes(crates), mem.sliceAsBytes(ends),
            text.items,               mem.sliceAsBytes(w.term_ends.items),
            w.term_bytes.items,       mem.sliceAsBytes(w.rows.items),
        };
        for (parts, at[0..6]) |x, start| @memcpy(buf[start..][0..x.len], x);
        if (tail) |t| @memcpy(buf[at[6]..], t);
        @memcpy(buf[0..@sizeOf(Header)], mem.asBytes(&head));
        head.sum = Sum.hash(0, buf[8..at[6]]);
        @memcpy(buf[0..8], mem.asBytes(&head.sum));
        return buf;
    }

    /// Serializes only the header and index tables into `out_a` for scatter-gather callers that supply `bodies_len`
    /// body bytes directly as trailing slices without copying them into one contiguous buffer.
    pub fn finishHead(w: *Writer, out_a: A, key: Key, keys: []const Key, bodies_len: u64) ![]align(8) const u8 {
        return w.finishInto(out_a, key, keys, bodies_len, null);
    }

    /// The whole file. `keys` names each crate of the program, by its number there.
    pub fn finish(w: *Writer, key: Key, keys: []const Key) ![]align(8) const u8 {
        return w.finishInto(w.a, key, keys, w.bodies.items.len, w.bodies.items);
    }
};

/// A file of `Writer.finish`, read in place, with the numbers of one program. Many threads read it.
pub const Record = struct {
    ts: ty.Types,
    text: *Symbols,
    head: *const Header,
    crates: []const u11,
    symbol_ends: []const u32,
    symbol_text: []const u8,
    term_ends: []const u32,
    term_bytes: []const u8,
    rows: []const Row,
    bodies: []const u8,
    /// The numbers in the program, one more, or 0 where nobody asked. Threads that ask at once find the same.
    symbols: []atomic.Value(u32),
    terms: []atomic.Value(u32),
    /// What `own_names` of the writer are in this program. A name that is gone is `Def.none`.
    own: ?[]const Def = null,
    /// Answers that could not be read and were made again.
    missed: atomic.Value(u32) = .init(0),

    pub const Error = ty.Error || error{ TornRecord, OutOfStep };
    /// One reader of a record. Nobody else learns that it failed.
    pub const Reading = struct {
        of: *Record,
        /// `squeeze` asks for numbers where nothing can fail.
        failed: ?Error = null,

        const Bytes = squeeze.ReaderBy(*Reading);

        pub fn moves(comptime V: type) bool {
            return numbered(V);
        }

        pub fn in(r: *Reading, comptime V: type, v: V) V {
            return r.of.number(V, v) catch |err| {
                r.failed = err;
                return if (V == Term) .err else if (V == Arg) .of(.ty, .err) else if (V == Def) .none else .empty;
            };
        }

        /// After each read of a `Bytes`.
        pub fn sound(r: *const Reading) Error!void {
            if (r.failed) |err| return err;
        }

        pub fn reader(r: *Reading, bytes: []const u8) Bytes {
            return .{ .by = r, .bytes = bytes };
        }
    };

    /// `of` finds the crate with a key in the program. `bytes` outlives the record.
    pub fn open(
        a: A,
        bytes: []align(8) const u8,
        key: Key,
        ts: ty.Types,
        text: *Symbols,
        of: *const std.AutoHashMapUnmanaged(Key, u11),
    ) (Error || error{ OtherRecord, MissingCrate })!*Record {
        if (bytes.len < @sizeOf(Header)) return error.TornRecord;
        const head: *const Header = @ptrCast(bytes.ptr);
        if (head.magic != magic) return error.TornRecord;
        const at = head.plan();
        if (at[6] > bytes.len or bytes.len - at[6] != head.bodies or head.sum != Sum.hash(0, bytes[8..at[6]])) {
            return error.TornRecord;
        }
        if (!mem.eql(u8, &head.key, &key)) return error.OtherRecord;
        const crates = try a.alloc(u11, head.crates);
        for (crates, 0..) |*to, i| {
            const name = bytes[at[0] + i * @sizeOf(Key) ..][0..@sizeOf(Key)];
            to.* = if (mem.eql(u8, name, &own_key)) own_crate else of.get(name.*) orelse return error.MissingCrate;
        }
        const r = try a.create(Record);
        r.* = .{
            .ts = .{ .global = ts.global },
            .text = text,
            .head = head,
            .crates = crates,
            .symbol_ends = @ptrCast(@alignCast(bytes[at[1]..][0 .. @as(usize, head.symbols) * 4])),
            .symbol_text = bytes[at[2]..][0..head.text],
            .term_ends = @ptrCast(@alignCast(bytes[at[3]..][0 .. @as(usize, head.terms) * 4])),
            .term_bytes = bytes[at[4]..][0..head.term_bytes],
            .rows = @ptrCast(@alignCast(bytes[at[5]..][0 .. @as(usize, head.rows) * @sizeOf(Row)])),
            .bodies = bytes[at[6]..],
            .symbols = try a.alloc(atomic.Value(u32), head.symbols),
            .terms = try a.alloc(atomic.Value(u32), head.terms),
        };
        @memset(r.symbols, .init(0));
        @memset(r.terms, .init(0));
        return r;
    }

    fn number(r: *Record, comptime V: type, v: V) Error!V {
        if (V == Term) return r.term(v);
        if (V == Arg) return .of(v.sort, try r.term(v.term()));
        if (V == Def) {
            if (v == Def.none) return v;
            if (v.crate >= r.crates.len) return error.TornRecord;
            if (r.own) |own| {
                if (r.crates[v.crate] == own_crate) {
                    if (v.index >= own.len or own[v.index] == Def.none) return error.TornRecord;
                    return own[v.index];
                }
            }
            return .{ .index = v.index, .crate = r.crates[v.crate] };
        }
        if (v == .empty) return v;
        const i = @backingInt(v) - 1;
        if (i >= r.symbols.len) return error.TornRecord;
        const known = r.symbols[i].load(.monotonic);
        if (known != 0) return @fromBackingInt(known - 1);
        const x = try r.text.intern(try slice(r.symbol_text, r.symbol_ends, i));
        r.symbols[i].store(@backingInt(x) + 1, .monotonic);
        return x;
    }

    fn slice(bytes: []const u8, ends: []const u32, i: usize) Error![]const u8 {
        const from = if (i == 0) 0 else ends[i - 1];
        if (from > ends[i] or ends[i] > bytes.len) return error.TornRecord;
        return bytes[from..ends[i]];
    }

    fn term(r: *Record, t: Term) Error!Term {
        if (ty.isKnown(t)) return t;
        const i = @backingInt(t) - ty.known_terms;
        if (i >= r.terms.len) return error.TornRecord;
        const known = r.terms[i].load(.monotonic);
        if (known != 0) return @fromBackingInt(known - 1);
        var buffer: [1024]u8 align(8) = undefined;
        var room: std.heap.BufferFirstAllocator = .init(&buffer, r.ts.allocator());
        const a = room.allocator();
        var reading: Reading = .{ .of = r };
        var b = reading.reader(try slice(r.term_bytes, r.term_ends, i));
        var kind = try b.one(a, Kind);
        try reading.sound();
        defer if (kind == .list) a.free(kind.list);
        if (kind == .dynamic) kind.dynamic.preds = try r.sorted(a, kind.dynamic.preds);
        const x = try r.ts.make(kind);
        r.terms[i].store(@backingInt(x) + 1, .monotonic);
        return x;
    }

    /// The traits of an object with its auto traits in the order of this program's numbers.
    fn sorted(r: *Record, a: A, list: ty.List) ty.Error!ty.List {
        const items = try a.dupe(Arg, r.ts.items(list));
        defer a.free(items);
        const from = for (items, 0..) |x, i| {
            if (r.ts.tag(x.term()) == .exists_auto) break i;
        } else return list;
        mem.sortUnstable(Arg, items[from..], r.ts, struct {
            fn less(ts: ty.Types, x: Arg, y: Arg) bool {
                return ts.get(x.term()).exists_auto.trait.raw() < ts.get(y.term()).exists_auto.trait.raw();
            }
        }.less);
        return r.ts.list(items);
    }

    /// An answer that cannot be read is one that the file does not have.
    pub fn miss(r: *Record, comptime V: type, read: Error!V) ty.Error!V {
        return read catch |err| switch (err) {
            error.OutOfMemory, error.GapTermSpace => |e| e,
            error.TornRecord, error.OutOfStep => {
                _ = r.missed.fetchAdd(1, .monotonic);
                return null;
            },
        };
    }

    /// Reads a value that one `one` of `squeeze` wrote.
    pub fn one(r: *Record, a: A, comptime V: type, bytes: []const u8) Error!V {
        var reading: Reading = .{ .of = r };
        var b = reading.reader(bytes);
        const v = try b.one(a, V);
        try reading.sound();
        return v;
    }

    pub const Found = struct { front: []const u8, rest: []const u8 };

    /// The bytes of an answer as `Writer.row` got them, or null where the file has none or a damaged one.
    pub fn find(r: *const Record, item: u32, topic: Topic) ?Found {
        const x = &r.rows[std.sort.binarySearch(Row, r.rows, .{ item, topic }, Row.order) orelse return null];
        if (x.at > r.bodies.len or x.len > r.bodies.len - x.at or x.front > x.len) return null;
        const bytes = r.bodies[x.at..][0..x.len];
        if (Sum.hash(x.at, bytes) != x.sum) return null;
        return .{ .front = bytes[0..x.front], .rest = bytes[x.front..] };
    }
};
