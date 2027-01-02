//! One expansion arena. Discard the expansion on any error.
//! Tags follow with_api! in the pinned bridge/mod.rs, in declaration order.
const std = @import("std");
const builtin = @import("builtin");
const b = @import("bridge.zig");
const nfc = @import("../syntax/nfc.zig");
const runs = @import("../syntax/lex_runs.zig");
const S = []const u8;
const ArrayList = std.ArrayList;
const math = std.math;
const mem = std.mem;
const Trees = ArrayList(b.Tree);
const Map = std.StringHashMapUnmanaged;
pub const Op = enum(u8) {
    track_env_var,
    track_path,
    literal_from_str,
    emit_diagnostic,
    ts_drop,
    ts_clone,
    ts_is_empty,
    ts_expand_expr,
    ts_from_str,
    ts_to_string,
    ts_from_token_tree,
    ts_concat_trees,
    ts_concat_streams,
    ts_into_trees,
    span_debug,
    span_parent,
    span_source,
    span_byte_range,
    span_start,
    span_end,
    span_line,
    span_column,
    span_file,
    span_local_file,
    span_join,
    span_subspan,
    span_resolved_at,
    span_source_text,
    span_save_span,
    span_recover_proc_macro_span,
    symbol_normalize_and_validate_ident,
};

pub const Location = struct {
    file: S,
    local: ?S,
    start: u64,
    end: u64,
    line: u64,
    column: u64,
    parent: ?b.Span,
    source: b.Span,
    /// Spans with the same number have the same hygiene. 0 is that of the source as written, 1 to 3 are of the
    /// spans that every call gets, and what macros wrote is above.
    context: u32,
    /// Tells the call apart from every other call of its crate, for the spans that every call gets. Else 0.
    call: u64 = 0,
    /// The span of the macro variable that this token came through, or 0. See `transcribe.Variables`.
    variable: u32 = 0,
};

/// Part of a file. What stands between two tokens of one is in it, as no token has it.
pub const Region = struct {
    file: S,
    start: u64,
    text: S,

    /// In order of file and start, no two touching.
    pub fn find(all: []const Region, file: S, start: u64, end: u64) ?S {
        const Key = struct { file: S, start: u64 };
        const after = std.sort.upperBound(Region, all, Key{ .file = file, .start = start }, struct {
            fn order(key: Key, r: Region) math.Order {
                const files = mem.order(u8, key.file, r.file);
                return if (files == .eq) math.order(key.start, r.start) else files;
            }
        }.order);
        if (after == 0) return null;
        const r = all[after - 1];
        if (!mem.eql(u8, r.file, file) or end < start or end - r.start > r.text.len) return null;
        return r.text[@intCast(start - r.start)..@intCast(end - r.start)];
    }
};

pub const Diagnostic = struct {
    level: enum(u8) { err, warning, note, help },
    message: S,
    spans: []const b.Span,
    parent: ?usize,
};

/// A span the guest made: from the start of `place` to the end of `end`, with the hygiene of `context`. All three were
/// sent. `skip` and `cut` bytes at its two ends are not in it.
pub const Derived = struct {
    place: b.Span,
    end: b.Span,
    context: b.Span,
    skip: u32 = 0,
    cut: u32 = 0,

    fn sent(d: Derived) bool {
        return d.place == d.context and d.place == d.end and d.skip == 0 and d.cut == 0;
    }
};

/// The last context that is not of what a macro wrote.
pub const mixed_context = 3;

pub const Server = struct {
    diagnostics: ArrayList(Diagnostic) = .empty,
    saved: ArrayList(b.Span) = .empty,

    call_site: ?b.Span = null,
    a: mem.Allocator,
    /// Of the lists in `streams`, which are freed as soon as nothing refers to them: a macro makes and takes apart
    /// far more of them than it keeps.
    lists: mem.Allocator,
    spans: []const Location,
    regions: []const Region = &.{},
    /// How many spans were sent when their places were not.
    unplaced: usize = 0,
    derived: ArrayList(Derived) = .empty,
    derivations: std.AutoHashMapUnmanaged(Derived, b.Span) = .empty,
    env: Map(?S) = .empty,
    roots: []const S = &.{},
    paths: Map(void) = .empty,
    tracked_env: Map(void) = .empty,
    tracked_paths: Map(void) = .empty,
    refused: S = "",
    // A consumed handle stays dead. Nested groups keep the underlying
    // stream index and get fresh handles whenever exposed to the client.
    handles: ArrayList(?u32) = .empty,
    streams: ArrayList(Trees) = .empty,
    /// How many handles and groups refer to each stream.
    references: ArrayList(u32) = .empty,
    unused: ArrayList(u32) = .empty,
    remaining: usize = 2_000_000,

    fn sameRootPrefix(path: S, root: S) bool {
        if (path.len < root.len) return false;
        for (path[0..root.len], root) |a_ch, b_ch| {
            const a_sep = a_ch == '/' or a_ch == '\\';
            const b_sep = b_ch == '/' or b_ch == '\\';
            if (a_sep and b_sep) continue;
            if (std.ascii.toLower(a_ch) != std.ascii.toLower(b_ch)) return false;
        }
        if (path.len == root.len) return true;
        if (root.len > 0 and (root[root.len - 1] == '/' or root[root.len - 1] == '\\')) return true;
        return path[root.len] == '/' or path[root.len] == '\\';
    }

    fn granted(s: *const Server, path: S) bool {
        if (builtin.os.tag != .windows) {
            if (path.len == 0 or mem.findAny(u8, path, "\x00\\") != null) return false;
            const absolute = path[0] == '/';
            var parts = mem.splitScalar(u8, path[@intFromBool(absolute)..], '/');
            while (parts.next()) |part| {
                if (part.len == 0 or mem.eql(u8, part, "..")) return false;
            }
            if (!absolute) return s.roots.len > 0;
            for (s.roots) |root| {
                if (mem.eql(u8, path, root) or (mem.startsWith(u8, path, root) and path[root.len] == '/')) return true;
            }
            return false;
        }
        if (path.len == 0 or mem.findScalar(u8, path, 0) != null) return false;
        if (path[0] == '\\') return false;
        const drive_abs = path.len >= 3 and
            std.ascii.isAlphabetic(path[0]) and
            path[1] == ':' and
            (path[2] == '\\' or path[2] == '/');
        if (!drive_abs and path.len >= 2 and path[1] == ':') return false;
        const posix_abs = path[0] == '/';
        const absolute = drive_abs or posix_abs;
        const rest = path[if (drive_abs) 3 else if (posix_abs) 1 else 0..];
        var parts = mem.splitAny(u8, rest, "/\\");
        while (parts.next()) |part| {
            if (part.len == 0 or mem.eql(u8, part, "..")) return false;
        }
        if (!absolute) return s.roots.len > 0;
        for (s.roots) |root| {
            if (sameRootPrefix(path, root)) return true;
        }
        return false;
    }

    fn diagnostic(s: *Server, r: *b.Reader, parent: ?usize, depth: u8) anyerror!void {
        if (depth > 64 or s.diagnostics.items.len >= 65536) return error.MacroDiagnosticLimit;
        const level = try r.number(u8);
        if (level > 3) return error.InvalidDiagnosticLevel;
        const message = try s.a.dupe(u8, try r.text());
        const count = try r.number(u64);
        if (count > r.rest.len / 4) return error.TruncatedBridgeFrame;
        const spans = try s.a.alloc(b.Span, @intCast(count));
        for (spans) |*id| {
            id.* = try r.handle(b.Span);
            _ = try s.origin(id.*);
        }
        const index = s.diagnostics.items.len;
        try s.diagnostics.append(s.a, .{
            .level = @fromBackingInt(level),
            .message = message,
            .parent = parent,
            .spans = spans,
        });
        const children = try r.number(u64);
        if (children > r.rest.len / 25) return error.TruncatedBridgeFrame;
        for (0..@as(usize, @intCast(children))) |_| try s.diagnostic(r, index, depth + 1);
    }

    fn identifier(w: *b.Writer, text: S) !void {
        var valid = text.len != 0;
        var i: usize = 0;
        while (i < text.len) {
            const ch = text[i];
            const len = if (ch >= 128) wide: {
                const rune = runs.rune(text[i..]);
                if (rune.kind != .start and !(i != 0 and rune.kind == .continuation)) valid = false;
                break :wide rune.len;
            } else ascii: {
                if (ch != '_' and !std.ascii.isAlphabetic(ch) and !(i != 0 and std.ascii.isDigit(ch))) valid = false;
                break :ascii 1;
            };
            i += len;
        }
        if (valid and !try nfc.plain(text)) return error.UnsupportedMacroIdentifierNormalization;
        try w.flag(!valid);
        if (valid) try w.text(text);
    }

    pub fn charge(s: *Server, n: usize) !void {
        s.remaining = math.sub(usize, s.remaining, n) catch return error.MacroTokenBudgetExceeded;
    }

    fn expose(s: *Server, index: u32) !b.Stream {
        if (s.handles.items.len >= math.maxInt(u32)) return error.TooManyBridgeHandles;
        try s.handles.append(s.a, index);
        return @fromBackingInt(@as(u32, @intCast(s.handles.items.len)));
    }

    pub fn store(s: *Server, trees: Trees) !b.Stream {
        const index = math.cast(u32, s.streams.items.len) orelse return error.TooManyBridgeStreams;
        try s.streams.append(s.a, trees);
        try s.references.append(s.a, 1);
        return s.expose(index);
    }

    /// Only for a server that does not leave its lists to an arena.
    pub fn deinit(s: *Server) void {
        for (s.streams.items) |*list| list.deinit(s.lists);
    }

    /// Another handle of a stream.
    fn again(s: *Server, index: u32) !b.Stream {
        s.references.items[index] += 1;
        return s.expose(index);
    }

    /// Gives up one reference.
    pub fn release(s: *Server, index: u32) !void {
        try s.unused.append(s.a, index);
        while (s.unused.pop()) |i| {
            s.references.items[i] -= 1;
            if (s.references.items[i] != 0) continue;
            for (s.streams.items[i].items) |tree| {
                if (tree == .group) if (tree.group.stream) |inner| try s.unused.append(s.a, @backingInt(inner));
            }
            s.streams.items[i].clearAndFree(s.lists);
        }
    }

    /// Adds the trees of a stream to `list`, for one reference to it.
    fn absorb(s: *Server, list: *Trees, index: u32) !void {
        const from = &s.streams.items[index];
        if (s.references.items[index] != 1) {
            try list.appendSlice(s.lists, from.items);
            for (from.items) |tree| {
                if (tree == .group) {
                    if (tree.group.stream) |inner| {
                        s.references.items[@backingInt(inner)] += 1;
                    }
                }
            }
            return s.release(index);
        }
        s.references.items[index] = 0;
        if (list.capacity == 0) {
            list.* = from.*;
            from.* = .empty;
        } else {
            try list.appendSlice(s.lists, from.items);
            from.clearAndFree(s.lists);
        }
    }

    pub fn finish(s: *Server, id: b.Stream) ![]const b.Tree {
        const index = try s.resolve(id, true);
        return s.streams.items[index].items;
    }

    /// With `consume` the reference of the handle is the caller's.
    pub fn resolve(s: *Server, id: b.Stream, consume: bool) !u32 {
        const n = @backingInt(id);
        if (n == 0 or n > s.handles.items.len) return error.UnknownBridgeStream;
        const ptr = &s.handles.items[n - 1];
        const index = ptr.* orelse return error.ConsumedBridgeStream;
        if (consume) ptr.* = null;
        return index;
    }

    pub fn sent(s: *const Server) usize {
        return if (s.spans.len != 0) s.spans.len else s.unplaced;
    }

    fn origin(s: *const Server, span: b.Span) !Derived {
        const n = @backingInt(span);
        const count = s.sent();
        if (n == 0 or n > count + s.derived.items.len) return error.UnknownBridgeSpan;
        return if (n <= count) .{ .place = span, .end = span, .context = span } else s.derived.items[n - 1 - count];
    }

    fn location(s: *const Server, span: b.Span) !Location {
        const o = try s.origin(span);
        if (s.spans.len == 0) return error.MacroNeedsPositions;
        var loc = s.spans[@backingInt(o.place) - 1];
        if (o.end != o.place) {
            const last = s.spans[@backingInt(o.end) - 1];
            loc.end = last.end;
            loc.source = span;
        }
        if (o.skip != 0 or o.cut != 0) {
            loc.source = span;
            const before = Region.find(s.regions, loc.file, loc.start, loc.start + o.skip) orelse
                return error.UnsupportedBridgeMethod;
            const line = if (mem.findScalarLast(u8, before, '\n')) |at| at + 1 else 0;
            if (line != 0) {
                loc.line += mem.countScalar(u8, before, '\n');
                loc.column = 1;
            }
            loc.column += std.unicode.utf8CountCodepoints(before[line..]) catch return error.InvalidMacroPosition;
            loc.start += o.skip;
            loc.end = math.sub(u64, loc.end, o.cut) catch return error.InvalidMacroPosition;
        }
        if (o.context != o.place) {
            const from = s.spans[@backingInt(o.context) - 1];
            loc.parent = from.parent;
            loc.context = from.context;
            loc.call = from.call;
            loc.source = if (from.source == o.context) span else from.source;
        }
        return loc;
    }

    fn resolvedAt(s: *Server, span: b.Span, at: b.Span) !b.Span {
        const from = try s.origin(span);
        var to = from;
        to.context = (try s.origin(at)).context;
        return s.derive(to);
    }

    /// From byte `first` of `span` to its byte `last`.
    fn within(s: *Server, span: b.Span, first: u64, last: u64) !b.Span {
        const o = try s.origin(span);
        const loc = try s.location(span);
        const length = loc.end - loc.start;
        var to = o;
        // Where one token has it all, no other is named, so that equal spans are the same.
        if (first == length) {
            const end = s.spans[@backingInt(o.end) - 1];
            to.place = o.end;
            to.skip = math.cast(u32, end.end - end.start - o.cut) orelse return error.InvalidMacroPosition;
        } else to.skip = math.cast(u32, o.skip + first) orelse return error.InvalidMacroPosition;
        if (last == 0) {
            const start = s.spans[@backingInt(o.place) - 1];
            to.end = o.place;
            to.cut = math.cast(u32, start.end - start.start - o.skip) orelse return error.InvalidMacroPosition;
        } else to.cut = math.cast(u32, o.cut + (length - last)) orelse return error.InvalidMacroPosition;
        return s.derive(to);
    }

    /// `rustc_expand` gives an answer only for a literal, with a sign or without, and for a call of a macro that makes
    /// one. Null if it gives none.
    fn constant(s: *Server, index: u32) !?b.Stream {
        var trees = s.streams.items[index].items;
        while (trees.len == 1 and trees[0] == .group and trees[0].group.delimiter == .none) {
            trees = s.streams.items[@backingInt(trees[0].group.stream orelse return null)].items;
        }
        const signed = trees.len == 2 and trees[0] == .punct and trees[0].punct.ch == '-';
        const plain = trees.len == 1 and trees[0] == .ident and trees[0].ident.prefix == .normal and
            (mem.eql(u8, trees[0].ident.symbol, "true") or mem.eql(u8, trees[0].ident.symbol, "false"));
        if (plain or ((trees.len == 1 or signed) and trees[trees.len - 1] == .literal)) return try s.input(trees);
        for (trees) |t| switch (t) {
            // Only the compiler knows what the call gives.
            .punct => |p| if (p.ch == '!') return error.UnsupportedBridgeMethod,
            .group => return error.UnsupportedBridgeMethod,
            .ident, .literal => {},
        };
        return null;
    }

    /// `rustc_span::Span::to`, and null for two files.
    fn joined(s: *Server, x: b.Span, y: b.Span) !?b.Span {
        var first = try s.location(x);
        var second = try s.location(y);
        if (!mem.eql(u8, first.file, second.file)) return null;
        var from = try s.origin(x);
        var to = try s.origin(y);
        // A token that a macro was given stands for its variable where the other end is of that macro.
        if (first.context != second.context) {
            const one = try s.variable(from);
            const other = try s.variable(to);
            const own = first.context;
            if (other != null and other.?.at.context == own) {
                second, to = .{ other.?.at, other.?.from };
            } else if (one != null and one.?.at.context == second.context) {
                first, from = .{ one.?.at, one.?.from };
            } else if (one != null and other != null and one.?.at.context == other.?.at.context) {
                first, from = .{ one.?.at, one.?.from };
                second, to = .{ other.?.at, other.?.from };
            } else return if (own == 0) y else x;
        }
        const start = if (second.start < first.start) to else from;
        return try s.derive(.{
            .place = start.place,
            .end = if (second.end > first.end) to.end else from.end,
            .context = start.context,
            .skip = start.skip,
            .cut = if (second.end > first.end) to.cut else from.cut,
        });
    }

    fn variable(s: *const Server, o: Derived) !?struct { at: Location, from: Derived } {
        if (!o.sent()) return null;
        const id = s.spans[@backingInt(o.place) - 1].variable;
        if (id == 0) return null;
        const span: b.Span = @fromBackingInt(id);
        return .{ .at = try s.location(span), .from = try s.origin(span) };
    }

    fn derive(s: *Server, pair: Derived) !b.Span {
        if (pair.sent()) return pair.place;
        const slot = try s.derivations.getOrPut(s.a, pair);
        if (!slot.found_existing) {
            try s.charge(1);
            try s.derived.append(s.a, pair);
            slot.value_ptr.* = @fromBackingInt(@as(u32, @intCast(s.sent() + s.derived.items.len)));
        }
        return slot.value_ptr.*;
    }

    fn importTree(s: *Server, tree: b.Tree) !b.Tree {
        var value = tree;
        switch (value) {
            .group => |*g| {
                _ = try s.origin(g.open);
                _ = try s.origin(g.close);
                _ = try s.origin(g.entire);
                if (g.stream) |id| g.stream = @fromBackingInt(try s.resolve(id, true));
            },
            .punct => |p| _ = try s.origin(p.span),
            .ident => |*i| {
                _ = try s.origin(i.span);
                i.symbol = try s.a.dupe(u8, i.symbol);
            },
            .literal => |*l| {
                _ = try s.origin(l.span);
                l.symbol = try s.a.dupe(u8, l.symbol);
                if (l.suffix) |suffix| l.suffix = try s.a.dupe(u8, suffix);
            },
        }
        return value;
    }

    fn made(s: *Server, r: *b.Reader) !b.Tree {
        const tree = try r.tree();
        if (tree == .group and tree.group.delimiter == .fragment) return error.InvalidBridgeTag;
        return s.importTree(tree);
    }

    pub fn input(s: *Server, items: []const b.Tree) !b.Stream {
        try s.charge(items.len);
        var list = try Trees.initCapacity(s.lists, items.len);
        for (items) |tree| list.appendAssumeCapacity(try s.importTree(tree));
        return s.store(list);
    }

    fn bound(r: *b.Reader) !union(enum) { included: u64, excluded: u64, unbounded } {
        return switch (try r.number(u8)) {
            0 => .{ .included = try r.number(u64) },
            1 => .{ .excluded = try r.number(u64) },
            2 => .unbounded,
            else => error.InvalidBridgeTag,
        };
    }

    fn optionalText(w: *b.Writer, value: ?S) !void {
        try w.flag(value == null);
        if (value) |text| try w.text(text);
    }

    pub fn dispatch(s: *Server, request: S, output: []u8) !S {
        var r = b.Reader{ .rest = request };
        var w = b.Writer{ .rest = output };
        const tag = try r.number(u8);
        if (tag >= std.meta.fieldNames(Op).len) return error.UnknownBridgeMethod;
        const op: Op = @fromBackingInt(tag);
        try w.number(u8, 0); // Result::Ok
        switch (op) {
            .track_env_var => {
                const key = try r.text();
                s.refused = key;
                const expected = s.env.getEntry(key) orelse return error.UndeclaredMacroEnvironment;
                const value: ?S = if (try r.flag()) null else try r.text();
                if ((value == null) != (expected.value_ptr.* == null) or
                    (value != null and !mem.eql(u8, value.?, expected.value_ptr.*.?)))
                {
                    return error.MacroEnvironmentMismatch;
                }
                try s.tracked_env.put(s.a, expected.key_ptr.*, {});
            },
            .track_path => {
                const path = try r.text();
                s.refused = path;
                if (!s.paths.contains(path) and !s.granted(path)) return error.UndeclaredMacroPath;
                if (!s.tracked_paths.contains(path)) try s.tracked_paths.put(s.a, try s.a.dupe(u8, path), {});
            },
            .ts_drop => try s.release(try s.resolve(try r.handle(b.Stream), true)),
            .ts_clone, .ts_is_empty, .ts_into_trees => {
                const index = try s.resolve(try r.handle(b.Stream), op == .ts_into_trees);
                const trees = s.streams.items[index].items;
                if (op == .ts_is_empty) {
                    try w.flag(trees.len == 0);
                } else if (op == .ts_clone) {
                    try w.handle(try s.again(index));
                } else {
                    try w.number(u64, trees.len);
                    for (trees) |tree| {
                        var value = tree;
                        if (value == .group) {
                            if (value.group.delimiter == .fragment) value.group.delimiter = .none;
                            if (value.group.stream) |inner| value.group.stream = try s.again(@backingInt(inner));
                        }
                        try w.tree(value);
                    }
                    try s.release(index);
                }
            },
            .ts_from_token_tree => {
                try s.charge(1);
                var list = try Trees.initCapacity(s.lists, 1);
                list.appendAssumeCapacity(try s.made(&r));
                try w.handle(try s.store(list));
            },
            .ts_concat_trees, .ts_concat_streams => {
                var list: Trees = .empty;
                if (!try r.flag()) {
                    const index = try s.resolve(try r.handle(b.Stream), true);
                    if (s.references.items[index] != 1) try s.charge(s.streams.items[index].items.len);
                    try s.absorb(&list, index);
                }
                const count = try r.number(u64);
                if (count > r.rest.len / 4) return error.TruncatedBridgeFrame;
                for (0..@as(usize, @intCast(count))) |_| {
                    if (op == .ts_concat_trees) {
                        try s.charge(1);
                        try list.append(s.lists, try s.made(&r));
                    } else {
                        const index = try s.resolve(try r.handle(b.Stream), true);
                        try s.charge(s.streams.items[index].items.len);
                        try s.absorb(&list, index);
                    }
                }
                try w.handle(try s.store(list));
            },
            .span_debug,
            .span_parent,
            .span_source,
            .span_byte_range,
            .span_line,
            .span_column,
            .span_file,
            .span_local_file,
            .span_source_text,
            => {
                const span = try r.handle(b.Span);
                const loc = try s.location(span);
                switch (op) {
                    .span_parent => {
                        try w.flag(loc.parent == null);
                        if (loc.parent) |id| try w.handle(id);
                    },
                    .span_source => try w.handle(loc.source),
                    // As rustc writes it. Macros hash it to name what one call makes (defmt), so no two calls of a
                    // crate have the same: rustc counts bytes over all files, and here the file is in the number.
                    .span_debug => {
                        const base = (std.hash.Wyhash.hash(0, loc.file) >> 32) << 28;
                        const number = if (loc.call != 0) loc.call else loc.context;
                        try w.text(try std.fmt.allocPrint(s.a, "#{d} bytes({d}..{d})", .{
                            number,
                            base + loc.start,
                            base + loc.end,
                        }));
                    },
                    .span_byte_range => {
                        try w.number(u64, loc.start);
                        try w.number(u64, loc.end);
                    },
                    .span_line => try w.number(u64, loc.line),
                    .span_column => try w.number(u64, loc.column),
                    .span_file => try w.text(loc.file),
                    .span_local_file => try optionalText(&w, loc.local),
                    .span_source_text => {
                        s.refused = @tagName(op);
                        // Its ends are too far apart for one region.
                        try optionalText(
                            &w,
                            Region.find(s.regions, loc.file, loc.start, loc.end) orelse
                                return error.UnsupportedBridgeMethod,
                        );
                    },
                    else => unreachable,
                }
            },
            .emit_diagnostic => try s.diagnostic(&r, null, 0),
            .symbol_normalize_and_validate_ident => try identifier(&w, try r.text()),
            .span_save_span => {
                const span = try r.handle(b.Span);
                _ = try s.origin(span);
                try w.number(u64, s.saved.items.len);
                try s.saved.append(s.a, span);
            },
            .span_recover_proc_macro_span => {
                const index = try r.number(u64);
                if (index >= s.saved.items.len) return error.UnknownSavedSpan;
                try w.handle(s.saved.items[@intCast(index)]);
            },
            .literal_from_str, .ts_from_str => {
                const span = s.call_site orelse return error.MissingMacroCallSite;
                _ = try s.origin(span);
                const text = try r.text();
                if (op == .literal_from_str) {
                    try @import("text.zig").parseLiteral(&w, text, span);
                } else {
                    try @import("text.zig").parse(s, &w, text, span);
                }
            },
            .ts_to_string => try @import("text.zig").print(s, &w, try s.resolve(try r.handle(b.Stream), false)),
            .span_resolved_at => {
                const span = try r.handle(b.Span);
                try w.handle(try s.resolvedAt(span, try r.handle(b.Span)));
            },
            .span_join => {
                s.refused = @tagName(op);
                const first = try r.handle(b.Span);
                const span = try s.joined(first, try r.handle(b.Span));
                try w.flag(span == null);
                if (span) |id| try w.handle(id);
            },
            .span_start => {
                s.refused = @tagName(op);
                try w.handle(try s.within(try r.handle(b.Span), 0, 0));
            },
            .span_end => {
                s.refused = @tagName(op);
                const span = try r.handle(b.Span);
                const loc = try s.location(span);
                try w.handle(try s.within(span, loc.end - loc.start, loc.end - loc.start));
            },
            .span_subspan => {
                s.refused = @tagName(op);
                const span = try r.handle(b.Span);
                const loc = try s.location(span);
                const length = loc.end - loc.start;
                // Past the last number there is no span either.
                const first = switch (try bound(&r)) {
                    .included => |n| n,
                    .excluded => |n| n +| 1,
                    .unbounded => 0,
                };
                const last = switch (try bound(&r)) {
                    .included => |n| n +| 1,
                    .excluded => |n| n,
                    .unbounded => length,
                };
                const found = first < last and last <= length;
                try w.flag(!found);
                if (found) try w.handle(try s.within(span, first, last));
            },
            .ts_expand_expr => {
                s.refused = @tagName(op);
                const literal = try s.constant(try s.resolve(try r.handle(b.Stream), false));
                try w.flag(literal == null);
                if (literal) |id| try w.handle(id);
            },
        }
        if (r.rest.len != 0) return error.TrailingBridgeData;
        s.refused = "";
        return output[0 .. output.len - w.rest.len];
    }
};

test "rust.host bridge streams consume handles and validate tracked inputs" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const span: b.Span = @fromBackingInt(1);
    var s = Server{
        .a = arena.allocator(),
        .lists = arena.allocator(),
        .spans = &.{.{
            .start = 4,
            .end = 5,
            .line = 2,
            .column = 3,
            .source = span,
            .parent = null,
            .file = "input",
            .local = null,
            .context = 0,
        }},
        .regions = &.{.{ .file = "input", .start = 4, .text = "+" }},
    };
    var bytes: [512]u8 = undefined;
    const one = "\x01\x00\x00\x00";
    const two = "\x02\x00\x00\x00";
    const count = one ++ "\x00\x00\x00\x00";
    const punct = "\x01+\x00" ++ one;
    try t.expectEqualSlices(u8, "\x00" ++ one, try s.dispatch("\x0a" ++ punct, &bytes));
    try t.expectEqualSlices(u8, "\x00" ++ two, try s.dispatch("\x05" ++ one, &bytes));
    _ = try s.dispatch("\x0b\x00" ++ one ++ count ++ punct, &bytes);
    try t.expectError(error.ConsumedBridgeStream, s.dispatch("\x04" ++ one, &bytes));
    try t.expectEqualSlices(u8, "\x00" ++ count ++ punct, try s.dispatch("\x0d" ++ two, &bytes));
    const group = try s.input(&.{.{ .group = .{
        .open = span,
        .close = span,
        .entire = span,
        .stream = @fromBackingInt(3),
        .delimiter = .paren,
    } }});
    try t.expectEqual(4, @backingInt(group));
    const frame = try s.dispatch("\x0d\x04\x00\x00\x00", &bytes);
    var items: [2]b.Tree = undefined;
    const decoded = try b.decode(frame[1..], &items);
    try t.expectEqual(5, @backingInt(decoded[0].group.stream.?));
    try t.expectEqual(2, (try b.decode((try s.dispatch("\x0d\x05\x00\x00\x00", &bytes))[1..], &items)).len);
    try t.expectEqualSlices(u8, "\x00\x00" ++ count ++ "+", try s.dispatch("\x1b" ++ one, &bytes));
    try t.expectError(error.UnknownBridgeSpan, s.dispatch("\x1b" ++ two, &bytes));
    var unplaced = Server{ .a = arena.allocator(), .lists = arena.allocator(), .spans = &.{}, .unplaced = 2 };
    // The same pair is the same span, and a span resolved at itself is itself.
    for ([_]S{
        two ++ one,
        two ++ one,
        "\x03\x00\x00\x00" ++ one,
        one ++ one,
    }, [_]S{ "\x03", "\x03", "\x03", "\x01" }) |request, id| {
        const answer = try unplaced.dispatch(try mem.concat(arena.allocator(), u8, &.{ "\x1a", request }), &bytes);
        try t.expectEqualSlices(u8, &.{ 0, id[0], 0, 0, 0 }, answer);
    }
    var places: [5]Location = undefined;
    for (&places, 0.., [_]u32{ 0, 0, 5, 6, 2 }) |*loc, i, context| {
        loc.* = .{
            .file = "f",
            .local = null,
            .start = 10 * i,
            .end = 10 * i + 5,
            .line = 1,
            .column = 10 * i + 1,
            .parent = null,
            .source = @fromBackingInt(@as(u32, @intCast(i + 1))),
            .context = context,
        };
    }
    var placed = Server{
        .a = arena.allocator(),
        .lists = arena.allocator(),
        .spans = &places,
        .regions = &.{.{ .file = "f", .start = 0, .text = "wor\nd /* x */ords     " }},
    };
    const three = "\x03\x00\x00\x00";
    const join = "\x18";
    // A join is the same span from either end, and has the text of neither.
    for ([_]S{ one ++ two, two ++ one }) |pair| {
        try t.expectEqualSlices(
            u8,
            "\x00\x00\x06\x00\x00\x00",
            try placed.dispatch(try mem.concat(arena.allocator(), u8, &.{ join, pair }), &bytes),
        );
    }
    const all = try placed.location(@fromBackingInt(6));
    try t.expectEqual(0, all.start);
    try t.expectEqual(15, all.end);
    // What stands between the two is in the text.
    try t.expectEqualStrings("wor\nd /* x */or", (try placed.dispatch("\x1b\x06\x00\x00\x00", &bytes))[10..]);
    // Of two contexts the one that is not the source's stays, then the first.
    for ([_]S{
        one ++ three,                three ++ one, three ++ "\x05\x00\x00\x00",
        "\x05\x00\x00\x00" ++ three,
    }, [_]u8{ 3, 3, 3, 5 }) |pair, id| {
        try t.expectEqualSlices(
            u8,
            &.{ 0, 0, id, 0, 0, 0 },
            try placed.dispatch(try mem.concat(arena.allocator(), u8, &.{ join, pair }), &bytes),
        );
    }
    const four = "\x04\x00\x00\x00";
    // Places 0 to 5 and 10 to 15, joined. An end is empty, and a part of a part counts from its own start.
    var two_lines = places[0..2].*;
    two_lines[1].line = 2;
    two_lines[1].column = 7;
    var cuts = Server{
        .a = arena.allocator(),
        .lists = arena.allocator(),
        .spans = &two_lines,
        .regions = placed.regions,
    };
    const both = try cuts.derive(.{
        .place = @fromBackingInt(1),
        .end = @fromBackingInt(2),
        .context = @fromBackingInt(1),
    });
    for ([_]struct { u64, u64, u64, u64, u64, u64 }{
        .{ 0, 0, 0, 0, 1, 1 },
        .{ 15, 15, 15, 15, 2, 12 },
        .{ 2, 6, 2, 6, 1, 3 },
        .{ 5, 14, 5, 14, 2, 2 },
    }) |x| {
        const loc = try cuts.location(try cuts.within(both, x[0], x[1]));
        try t.expectEqual([4]u64{ x[2], x[3], x[4], x[5] }, [4]u64{ loc.start, loc.end, loc.line, loc.column });
    }
    const inner = try cuts.location(try cuts.within(try cuts.within(both, 2, 14), 3, 4));
    try t.expectEqual([2]u64{ 5, 6 }, [2]u64{ inner.start, inner.end });
    const far = "\x00\x00\x00\x00\x00\x00\x00\x00";
    try t.expectEqualSlices(
        u8,
        "\x00\x01",
        try cuts.dispatch("\x19" ++ one ++ "\x01\x02" ++ far[1..] ++ "\x01\x03" ++ far[1..], &bytes),
    );
    try t.expectEqualSlices(u8, "\x00\x01", try cuts.dispatch("\x19" ++ one ++ "\x02\x00\x05" ++ far[1..], &bytes));
    try t.expectEqual(0, (try cuts.dispatch("\x19" ++ one ++ "\x02\x00\x04" ++ far[1..], &bytes))[1]);
    // `- 1` and what only a macro call could make constant.
    const text_span: b.Span = @fromBackingInt(1);
    const minus: b.Tree = .{ .punct = .{ .ch = '-', .joint = false, .span = text_span } };
    const digit: b.Tree = .{ .literal = .{ .kind = .integer, .symbol = "1", .suffix = null, .span = text_span } };
    const named: b.Tree = .{ .ident = .{ .symbol = "a", .prefix = .normal, .span = text_span } };
    const bang: b.Tree = .{ .punct = .{ .ch = '!', .joint = false, .span = text_span } };
    for ([_][]const b.Tree{
        &.{ minus, digit },
        &.{digit},
        &.{named},
        &.{ digit, minus, digit },
    }, [_]bool{ true, true, false, false }) |trees, known| {
        try t.expectEqual(known, try cuts.constant(try cuts.resolve(try cuts.input(trees), false)) != null);
    }
    try t.expectError(
        error.UnsupportedBridgeMethod,
        cuts.constant(try cuts.resolve(try cuts.input(&.{ named, bang }), false)),
    );
    // Two that macros made: the first, unless one was given to the macro that made the other, or both to one.
    for ([_][3]u32{
        .{ 0, 0, 3 },
        .{ 4, 0, 6 },
        .{ 0, 3, 7 },
        .{ 5, 5, 5 },
        .{ 5, 0, 3 },
    }, [_]u32{ 0, 6, 5, 2, 0 }) |x, context| {
        places[2].variable = x[0];
        places[3].variable = x[1];
        const got = try placed.dispatch(join ++ three ++ four, &bytes);
        try t.expectEqual(0, got[1]);
        const id = mem.readInt(u32, got[2..6], .little);
        if (context == 0) {
            try t.expectEqual(x[2], id);
        } else {
            try t.expectEqual(context, (try placed.location(@fromBackingInt(id))).context);
        }
    }
    places[2].variable = 0;
    places[3].variable = 0;
    places[1].file = "g";
    try t.expectEqualSlices(u8, "\x00\x01", try placed.dispatch(join ++ one ++ two, &bytes));
    try t.expectError(error.MacroNeedsPositions, unplaced.dispatch("\x14" ++ one, &bytes));
    // Two calls at one place differ, and so does one place in two files.
    var seen: [4]S = undefined;
    for (&seen, [_]u64{ 7, 8, 7, 7 }, [_]S{ "f", "f", "g", "f" }) |*text, call, file| {
        places[0].call = call;
        places[0].file = file;
        text.* = try arena.allocator().dupe(u8, (try placed.dispatch("\x0e" ++ one, &bytes))[9..]);
    }
    try t.expectEqualStrings(seen[0], seen[3]);
    try t.expect(!mem.eql(u8, seen[0], seen[1]) and !mem.eql(u8, seen[0], seen[2]));
    try t.expect(mem.startsWith(u8, seen[0], "#7 bytes("));
    for ([_]S{
        "\u{d9e}",
        "\u{e9}1",
        "1\u{e9}",
        "\u{b7}a",
        "a\u{b7}",
    }, [_]bool{ true, true, false, false, true }) |name, valid| {
        var ask = b.Writer{ .rest = try arena.allocator().alloc(u8, 32) };
        const all_of = ask.rest;
        try ask.number(u8, @backingInt(Op.symbol_normalize_and_validate_ident));
        try ask.text(name);
        const answer = try s.dispatch(all_of[0 .. all_of.len - ask.rest.len], &bytes);
        try t.expectEqual(!valid, answer[1] != 0);
        if (valid) try t.expectEqualStrings(name, answer[10..]);
    }
    try t.expectError(error.UndeclaredMacroPath, s.dispatch("\x01" ++ count ++ "x", &bytes));
    try t.expectError(error.UndeclaredMacroEnvironment, s.dispatch("\x00" ++ count ++ "v\x01", &bytes));
    s.roots = &.{"/root"};
    try t.expect(s.granted("file") and s.granted("/root/child"));
    for ([_]S{ "/root2", "/root/../private", "../private", "/root//child" }) |path| try t.expect(!s.granted(path));
    if (builtin.os.tag == .windows) {
        s.roots = &.{"C:\\root"};
        for ([_]S{ "C:\\root\\child", "c:/root/child", "sub\\file" }) |path| try t.expect(s.granted(path));
        for ([_]S{ "C:\\root2", "C:\\root\\..\\secret", "C:rel", "\\\\server\\share", "C:\\root\\\\child" }) |path| {
            try t.expect(!s.granted(path));
        }
        s.roots = &.{"C:\\"};
        try t.expect(s.granted("C:\\child") and s.granted("c:/child"));
        s.roots = &.{"/root"};
    }
    try s.env.put(s.a, "v", null);
    try s.paths.put(s.a, "x", {});
    _ = try s.dispatch("\x00" ++ count ++ "v\x01", &bytes);
    _ = try s.dispatch("\x01" ++ count ++ "x", &bytes);
    try t.expect(s.tracked_env.contains("v") and s.tracked_paths.contains("x"));
}
