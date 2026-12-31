//! Check the complete session before mono selects the new statements. The source is in memory.
//! In particular, a module or include! in a cell cannot read the compiler's files.
const std = @import("std");
const check = @import("../rust/check.zig");
const mono = @import("../rust/mono/mod.zig");
const names = @import("../rust/names/crate.zig");
const cfg = @import("../rust/names/cfg.zig");
const report = @import("report.zig");
const Library = @import("library.zig").Library;
const executable = @import("../codegen/executable.zig");
const A = std.mem.Allocator;
const S = []const u8;
const sources = @import("sources");
const Rows = @import("rows.zig").Rows;
const Source = live_source.Source;
const live_source = @import("../rust/live_source.zig");
const ArrayList = std.ArrayList;
const Io = std.Io;
const mem = std.mem;

const session_name = "session";

// The session root cannot open files. Only dependency modules have this reader.
fn embedded(_: A, path: S) !S {
    inline for (.{ "channel", "rows", session_name }) |name| {
        if (mem.cutPrefix(u8, path, "blaze-" ++ name ++ "/src/")) |relative| {
            for (@field(sources, name)) |file| {
                if (!mem.eql(u8, relative, file.name)) continue;
                return file.text;
            }
        }
    }
    return error.FileNotFound;
}

/// Byte offsets in the generated crate. The client knows which cells they belong to.
pub const Fault = struct {
    generated: ?report.Where = null,
    message: S,
    code: ?S = null,
    start: ?u32 = null,
    end: ?u32 = null,
    related: ?u32 = null,
    open_type: bool = false,
    /// The answer can still be shown, by a borrow that ends with the cell.
    temporary: bool = false,
};

fn noFile(_: A, _: S) !S {
    return error.FileNotFound;
}

fn locate(root: *const names.Crate, site: ?check.Site) !?names.Spot {
    const at = site orelse return null;
    if (at.crate != root) return null;
    return root.find(at.place, at.token);
}

fn diagnostics(a: A, root: *const names.Crate, lines: report.Lines) ![]const Fault {
    var faults: ArrayList(Fault) = .empty;
    for ([_][]report.Line{ lines.wrong, lines.open }) |group| {
        for (group) |line| {
            const f = line.fault.*;
            const open = f.cause == .typed and
                (f.cause.typed == .type_annotations_needed or f.cause.typed == .write_the_type);
            var text: Io.Writer.Allocating = .init(a);
            if (!f.certain) try text.writer.writeAll("not checked: ");
            try report.describe(&text.writer, f);
            if (open) {
                try text.writer.writeAll(
                    ". Give the binding a type in this cell, for example `let mut v: Vec<i32> = Vec::new();`",
                );
            }
            var fault: Fault = .{
                .message = text.written(),
                .code = if (report.diagnosticCode(f)) |code| try std.fmt.allocPrint(a, "E{d:0>4}", .{code}) else null,
                .open_type = open,
                .temporary = switch (f.cause) {
                    .flow => |code| code == .temporary,
                    .typed => |code| code == .unmarked_keep,
                    else => false,
                },
            };
            if (try locate(root, f.at)) |spot| {
                fault.start = spot.offset;
                fault.end = std.math.cast(u32, spot.offset + spot.len) orelse return error.SessionTooLarge;
            } else if (line.spot) |spot| {
                fault.generated = .{ .file = line.file, .line = spot.line() };
            }
            if (try locate(root, f.related)) |spot| fault.related = spot.offset;
            try faults.append(a, fault);
        }
    }
    if (faults.items.len == 0) return error.IncompleteCellCheck;
    return faults.items;
}

/// Program queries live for one proposal. The library below them keeps its
/// own symbols and instances, including across a refused proposal.
pub const Base = struct {
    arena: std.heap.ArenaAllocator,
    lib: Library,

    pub fn open(backing: A, io: Io, cli: bool) !*Base {
        const base = try backing.create(Base);
        errdefer backing.destroy(base);
        base.arena = .init(backing);
        errdefer base.arena.deinit();
        const a = base.arena.allocator();
        const pinned = try @import("../rust/session.zig").pinned(a);
        base.lib = if (cli)
            try Library.openLive(a, backing, io, pinned, .own)
        else
            try Library.open(a, backing, io, pinned, .own, null, null);
        errdefer base.lib.close();
        _ = try base.lib.index(a, backing, 1);
        return base;
    }

    pub fn close(base: *Base, backing: A) void {
        base.lib.close();
        base.arena.deinit();
        backing.destroy(base);
    }
};

pub const Repairs = struct {
    rows: *Rows,
    input: S,
    src: Source,
    retry_temporary: bool,

    // Edits use half-open ranges. Even their end may be at the end of
    // the input. A replacement must stay on one side of the result binding.
    fn local(r: Repairs, edit: *check.Edit, imports: bool) bool {
        if (!mem.eql(u8, edit.file, "src/main.bl") or edit.start > edit.end) return false;
        const i = r.src.starts.len - 1;
        const first: usize = r.src.starts[i];
        const split = first + r.src.ranges[i].split;
        const inserted = r.src.ranges[i].inserted;
        if (imports and edit.start == edit.end and edit.start < first) {
            // A method's trait import was tried at the enclosing brace.
            edit.start = 0;
            edit.end = 0;
        } else {
            const base = if (edit.start >= split + inserted)
                first + inserted
            else if (edit.end <= split)
                first
            else
                return false;
            if (edit.start < base or edit.end > base + r.input.len) return false;
            edit.start -= base;
            edit.end -= base;
        }
        edit.original = r.input;
        return true;
    }

    fn collect(r: Repairs, a: A, lines: report.Lines, db: *const @import("../rust/session.zig").Database) !void {
        const cell = r.rows.cell orelse return;
        const i = r.src.starts.len - 1;
        const start: usize = r.src.starts[i];
        var trials: Rows = .{ .a = a, .cell = .{
            .start = start,
            .end = start + r.input.len + r.src.ranges[i].inserted,
            .limit = cell.limit,
            .enabled = cell.enabled,
        } };
        try report.tryFixes(a, ".", lines.wrong, &trials, db);
        r.rows.tried = trials.tried;
        for ([_][]report.Line{ lines.wrong, lines.open }) |group| {
            for (group) |line| {
                var fixes: ArrayList(check.Fix) = .empty;
                next: for (line.fault.fixes) |fix| {
                    if (fix.outcome == .untried) continue;
                    const edits = try a.dupe(check.Edit, fix.edits);
                    for (edits) |*edit| if (!r.local(edit, fix.producer == .imports)) continue :next;
                    var mapped = fix;
                    mapped.edits = edits;
                    try fixes.append(a, mapped);
                }
                try r.rows.add(.{ .fixes = fixes.items });
            }
        }
    }
};

/// Only the last window of successful cells influences promotion. No pointer
/// into an old cell's compiler arena survives a commit or undo.
pub const Heat = struct {
    keys: [256]u64 = undefined,
    len: usize = 0,
    next: usize = 0,

    /// Replace only the generated window, never a manually imported profile.
    pub fn save(h: *const Heat, io: Io, cwd: Io.Dir) !void {
        if (h.len == 0) return;
        cwd.access(io, "package.bl", .{}) catch try cwd.access(io, "Cargo.toml", .{});
        var buffer: [8192]u8 = undefined;
        var w = Io.Writer.fixed(&buffer);
        for (h.keys[0..h.len]) |key| try w.print("1\t{x:0>16}\tlive\n", .{key});
        try @import("commands.zig").publishSamples(io, cwd, "live-samples", w.buffered());
    }

    pub fn record(h: *Heat, layout: Layout, samples: S) void {
        var at: usize = 0;
        while (at + 4 <= samples.len) : (at += 4) {
            const delta = mem.readInt(i32, samples[at..][0..4], .little);
            const pc = @as(i64, layout.entry) + delta;
            if (pc < 0 or pc >= layout.end) continue;
            var lo: usize = 0;
            var hi = layout.offsets.len;
            while (lo < hi) {
                const mid = lo + (hi - lo) / 2;
                if (layout.offsets[mid] <= pc) lo = mid + 1 else hi = mid;
            }
            if (lo == 0) continue;
            const key = layout.keys[lo - 1];
            if (key == 0) continue;
            h.keys[h.next] = key;
            h.next = (h.next + 1) % h.keys.len;
            h.len = @min(h.len + 1, h.keys.len);
        }
    }
};

pub const Layout = struct {
    entry: u32,
    end: u64,
    offsets: []const u32,
    keys: []const u64,
};

pub const Feedback = struct {
    a: A,
    heat: *const Heat,
    layout: Layout = undefined,
};

pub fn build(
    lib: *const Library,
    a: A,
    backing: A,
    io: Io,
    source: S,
    product: ?*mono.Product,
    dir: S,
    path: S,
    cli: bool,
    repairs: ?Repairs,
    learned: ?*Feedback,
) ![]const Fault {
    if (source.len > 64 << 20) return error.SessionTooLarge;
    if (product != null and executable.Target.host != .aarch64_macos) return error.GapModuleTarget;
    var front = try lib.program(a, backing);
    defer front.lane.deinit();
    var flags: ArrayList(S) = .empty;
    var values: ArrayList(cfg.Value) = .empty;
    for (try @import("../rust/package/cfg.zig").flags(lib.triple, .target)) |flag| {
        if (mem.indexOfScalar(u8, flag, '=')) |i| {
            try values.append(a, .{ .key = flag[0..i], .value = mem.trim(u8, flag[i + 1 ..], "\"") });
        } else try flags.append(a, flag);
    }
    if (cli) try flags.append(a, "live_rows");
    const config: cfg.Set = .{ .flags = flags.items, .values = values.items };
    const first = front.crates.items.len;
    var deps: []const names.Dependency = &.{};
    inline for (.{ "channel", "rows", session_name }) |name| {
        const sampling = comptime mem.eql(u8, name, session_name);
        if (cli or sampling) {
            const imports = deps;
            const dep = try front.add(.{
                .id = @fromBackingInt(@as(u32, @intCast(front.crates.items.len))),
                .symbols = front.symbols,
                .libraries = try front.preludes(imports),
                .deps = imports,
                .name = "blaze_" ++ name,
                .file = "blaze-" ++ name ++ (if (sampling) "/src/live.bl" else "/src/lib.bl"),
                .read = embedded,
                .edition = live_source.edition,
                .cfg = config,
            });
            const link: names.Dependency = .{ .name = dep.options.name, .crate = dep };
            deps = try mem.concat(a, names.Dependency, &.{ if (sampling) deps else &.{}, &.{link} });
        }
    }
    const root = try front.add(.{
        .id = @fromBackingInt(@as(u32, @intCast(front.crates.items.len))),
        .symbols = front.symbols,
        .libraries = try front.preludes(deps),
        .deps = deps,
        .name = session_name,
        .file = "src/main.bl",
        .source = source,
        .read = noFile,
        .edition = live_source.edition,
        .cfg = config,
    });
    var db = try front.queries(1);
    defer @import("../rust/body/stored.zig").dismiss(&db);
    if (root.table.resolve(root.table.root, .values, &.{try root.intern("__blaze_body")}, .scope)) |found| {
        if (found.unresolved == 0 and found.res == .def) db.session_body = found.res.def;
    }
    const roots = try a.alloc(check.Root, front.crates.items.len - first);
    for (roots, front.crates.items[first..]) |*target, crate| target.* = .{ .crate = crate };
    const result = try check.program(a, backing, &db, roots, .{}, null, .graph, null);
    if (result.status() != 0) {
        const lines = try report.collect(a, ".", result);
        const errors = try diagnostics(a, root, lines);
        if (repairs) |r| {
            if (!r.retry_temporary or !errors[0].temporary) try r.collect(a, lines, &db);
        }
        return errors;
    }
    const out = product orelse return &.{};
    const feedback = learned.?;
    out.bytes = source.len;
    mono.fromDatabase(a, &db, root, null, out, null) catch |err| {
        const why = out.said.fault orelse return err;
        const faults = try a.alloc(Fault, 1);
        faults[0] = .{ .message = try a.dupe(u8, why) };
        return faults;
    };
    if (try mono.unlinked(&out.module)) |missing| {
        const faults = try a.alloc(Fault, 1);
        faults[0] = .{ .message = try std.fmt.allocPrint(a, "Cannot link `{s}` from `{s}` in this cell.", .{
            missing.name,
            missing.library.?,
        }) };
        return faults;
    }
    var hits: usize = 0;
    var q = db.worker(a, 0);
    const program = try @import("commands.zig").sampleProgram(a, &q, out, .aarch64_macos);
    const keys = try feedback.a.alloc(u64, program.symbols.len);
    var counts: std.AutoHashMapUnmanaged(u64, u64) = .empty;
    for (feedback.heat.keys[0..feedback.heat.len]) |key| {
        const slot = try counts.getOrPut(a, key);
        if (!slot.found_existing) slot.value_ptr.* = 0;
        slot.value_ptr.* += 1;
    }
    var hot = false;
    for (keys, out.module.functions.items, 0..) |*key, *f, id| {
        key.* = program.body(id);
        f.profile_count = counts.get(key.*) orelse continue;
        hot = hot or f.profile_count >= 3;
    }
    var image = try @import("../codegen/native.zig").build(a, io, dir, .aarch64_macos, &out.module, &hits, .{
        .name = "module",
        .goal = if (hot) .speed else .build,
    });
    defer image.deinit(a);
    const code = &image.aarch64_macos;
    const offsets = code.fn_byte_offsets.items;
    const Entry = struct { offset: u32, key: u64, id: usize };
    const entries = try a.alloc(Entry, offsets.len);
    for (offsets, 0..) |off, i| {
        entries[i] = .{ .offset = off, .key = if (i < keys.len) keys[i] else 0, .id = i };
    }
    mem.sort(Entry, entries, {}, struct {
        fn lessThan(_: void, l: Entry, r: Entry) bool {
            if (l.offset != r.offset) return l.offset < r.offset;
            return l.id < r.id;
        }
    }.lessThan);
    const sorted_offsets = try feedback.a.alloc(u32, entries.len);
    const sorted_keys = try feedback.a.alloc(u64, entries.len);
    for (entries, sorted_offsets, sorted_keys) |e, *off, *key| {
        off.* = e.offset;
        key.* = e.key;
    }
    feedback.layout = .{
        .entry = offsets[out.entry],
        .end = @as(u64, code.code_words) * 4,
        .offsets = sorted_offsets,
        .keys = sorted_keys,
    };
    try executable.writeCell(&image, a, io, path, out.entry);
    return &.{};
}

test "rust.live repairs map both sides of result binding and reject edits to earlier cells" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const input = "let y = x; f(y)";
    const src = try live_source.generateCli(a, &.{ "let x = 1;", input }, "", &.{});
    var rows: Rows = .{ .a = a };
    const repairs: Repairs = .{ .rows = &rows, .input = input, .src = src, .retry_temporary = false };
    for ([_]S{ "x;", "f(y)" }) |part| {
        const start = mem.lastIndexOf(u8, src.text, part) orelse return error.TestUnexpectedResult;
        var edit: check.Edit = .{ .file = "src/main.bl", .start = start, .end = start + part.len, .text = "" };
        try t.expect(repairs.local(&edit, false));
        try t.expectEqualStrings(input, edit.original);
        try t.expectEqualStrings(part, edit.original[edit.start..edit.end]);
    }
    var earlier: check.Edit = .{ .file = "src/main.bl", .start = src.starts[0], .end = src.starts[0], .text = "mut " };
    try t.expect(!repairs.local(&earlier, false));
    var spanning: check.Edit = .{
        .file = "src/main.bl",
        .start = src.starts[1],
        .end = src.starts[1] + src.ranges[1].split + src.ranges[1].inserted,
        .text = "",
    };
    try t.expect(!repairs.local(&spanning, false));
}

test "live samples resolve both sides of entry and exclude private code" {
    const layout = Layout{ .keys = &.{ 10, 20 }, .offsets = &.{ 4, 16 }, .entry = 16, .end = 32 };
    var heat = Heat{};
    for ([_]i32{ -16, -12, -1, 0, 15, 16 }) |delta| {
        var bytes: [4]u8 = undefined;
        mem.writeInt(i32, &bytes, delta, .little);
        heat.record(layout, &bytes);
    }
    try std.testing.expectEqualSlices(u64, &.{ 10, 10, 20, 20 }, heat.keys[0..heat.len]);
}
