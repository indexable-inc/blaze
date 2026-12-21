const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const verify_bundle = @import("../ir/verify_bundle.zig");
const workspace = @import("../sema/workspace/mod.zig");
const resolve = @import("../sema/resolve/mod.zig");
const lower = @import("../sema/lower.zig");
const macho = @import("../codegen/macho.zig");
const report = @import("../report/mod.zig");
const emitReport = @import("common.zig").emitReport;
const diagnose = @import("common.zig").diagnose;
const elapsedMs = @import("common.zig").elapsedMs;
const Bytes = @import("common.zig").Bytes;

pub fn writeBundle(gpa: Allocator, io: Io, dest: Bytes, bundle: Bytes, show_stats: bool) !void {
    const summary = try verify_bundle.verifyBundle(gpa, bundle);
    const file = try Io.Dir.createFileAbsolute(io, dest, .{});
    defer file.close(io);
    try file.writeStreamingAll(io, bundle);
    if (show_stats) std.debug.print("blaze ixtb1: out={s} bytes={d} functions={d} calls={d} code_len={d}\n", .{ dest, bundle.len, summary.fn_count, summary.call_edges, summary.total_code_len });
}

pub const BuildView = struct {
    arena: Allocator,
    io: Io,
    path: Bytes,
    triple: Bytes,
    mode: Bytes,
    files: usize,
    hits: u64,
    total: u64,
    hint: ?report.Hint,
    times: [5]Io.Clock.Timestamp,

    pub fn emit(self: BuildView, io: Io, generated: Io.Clock.Timestamp) !void {
        const end = Io.Clock.Timestamp.now(self.io, .boot);
        const t = self.times;
        const name = std.fs.path.basename(self.path);
        const bytes = (try Io.Dir.cwd().statFile(self.io, self.path, .{})).size;
        const kb = @as(f64, @floatFromInt(bytes)) / 1024;
        const a = self.arena;
        const fmt = std.fmt.allocPrint;
        try emitReport(io, .{
            .header = .{
                .command = "build",
                .subject = name,
                .summary = try fmt(a, "Built `{s}` {s}", .{ name, self.mode }),
                .status = .ok,
                .total_ms = elapsedMs(t[0], end),
                .target_triple = self.triple,
            },
            .phases = &.{
                .{ .name = "lex", .kind = .lex, .duration_ms = elapsedMs(t[0], t[1]) },
                .{ .name = "sema", .kind = .sema, .duration_ms = elapsedMs(t[1], t[2]) },
                .{ .name = "lower", .kind = .lower, .duration_ms = elapsedMs(t[2], t[3]) },
                .{ .name = "opt", .kind = .opt, .duration_ms = elapsedMs(t[3], t[4]) },
                .{ .name = "cg", .kind = .codegen, .duration_ms = elapsedMs(t[4], generated) },
                .{ .name = "link", .kind = .link, .duration_ms = elapsedMs(generated, end) },
            },
            .metrics = &.{
                .{ .label = "Files", .value = try fmt(a, "{d}", .{self.files}) },
                .{ .label = "L1D Hit", .value = if (self.total == 0) "n/a" else try fmt(a, "{d:.1}%", .{100 * @as(f64, @floatFromInt(self.hits)) / @as(f64, @floatFromInt(self.total))}) },
                .{ .label = "Output", .value = if (kb < 1024) try fmt(a, "{d:.2} KB", .{kb}) else try fmt(a, "{d:.2} MB", .{kb / 1024}) },
                .{ .label = "Target", .value = self.triple, .tone = .ok },
                .{ .label = "Mode", .value = self.mode, .tone = .ok },
            },
            .hints = if (self.hint) |h| &.{h} else &.{},
        });
    }
};

pub fn verifyContracts(tmp: Allocator, io: Io, dest: Bytes, bundle: Bytes, json: Bytes, specs: []const verify_bundle.ContractSpec, bin: ?Bytes) !void {
    const data = try verify_bundle.emitContractSpecJson(tmp, bundle, specs);
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = json, .data = data });
    if (bin) |exe| {
        const result = try std.process.run(tmp, io, .{ .argv = &.{ exe, dest } });
        if (result.term != .exited or result.term.exited != 0) return diagnose("external verification failed ({any}): {s}{s}", .{ result.term, result.stderr, result.stdout });
        std.debug.print("verified externally (receipt): {s}\n", .{result.stdout});
    } else return diagnose("contracts are not proved: wrote {s} and {s}, but no proof checker is set (use --ix-bin or BLAZE_IX_BIN)", .{ dest, json });
}

const debug = @import("../codegen/debug_sidecar.zig");
const extents = @import("../store/extents.zig");
const hash = extents.hash;

fn debugStore(io: Io, env: std.process.Environ) !Io.Dir {
    const home = workspace.lookupEnv(env, "HOME") orelse return error.MissingHome;
    const parent = try Io.Dir.openDirAbsolute(io, home, .{});
    defer parent.close(io);
    return parent.createDirPathOpen(io, ".blaze/store/debug-v1", .{});
}

// A source-only edit can move declarations without changing executable bytes.
// Atomically replace the verified extent for this output and image pair.
fn debugKey(a: Allocator, io: Io, path: Bytes, img: Bytes) !Bytes {
    const real = try Io.Dir.cwd().realPathFileAlloc(io, path, a);
    return std.fmt.allocPrint(a, "{x}-{x}", .{ hash(real), hash(img) });
}

pub fn writeDsym(a: Allocator, io: Io, path: Bytes, uuid: [16]u8, index: debug.SidecarIndex) !void {
    const bytes = try debug.emitDsymMacho(a, uuid, index);
    const dir = try std.mem.concat(a, u8, &.{ path, ".dSYM/Contents/Resources/DWARF" });
    try Io.Dir.cwd().createDirPath(io, dir);
    try @import("../store/publication.zig").write(io, .cwd(), try std.fs.path.join(a, &.{ dir, std.fs.path.basename(path) }), &.{bytes}, .{});
}

// SSA has function provenance but no instruction spans. Keep one declaration
// row per source function and leave generated helper addresses unmapped.
pub fn saveDebug(a: Allocator, io: Io, env: std.process.Environ, path: Bytes, img: Bytes, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, l: *const lower.LoweredModule, origins: []const u32, offsets: []const u32) !void {
    const layout = try macho.debugLayout(img);
    var files: std.ArrayList(Bytes) = .empty;
    var ranges: std.ArrayList(debug.Range) = .empty;
    const Source = struct { id: u32, starts: std.ArrayList(u32) = .empty };
    var sources: std.AutoHashMapUnmanaged(u32, Source) = .empty;
    for (offsets, 0..) |off, i| {
        if (i >= origins.len or origins[i] >= l.fn_specs.items.len) continue;
        const spec = l.fn_specs.items[origins[i]];
        if (spec.kind != .fn_item or spec.item_id >= res.items.len) continue;
        const file = res.items.items(.file_id)[spec.item_id];
        const node = res.items.items(.ast_node)[spec.item_id];
        if (file >= ws.files.len) return error.InvalidDebugSource;
        const ast = ws.files.items(.ast)[file];
        if (node >= ast.nodes.len) return error.InvalidDebugSource;
        const tok = ast.nodes.items(.main_tok)[node];
        const starts = ws.files.items(.lexed)[file].tokens.items(.start);
        const src = ws.files.items(.src)[file];
        if (tok >= starts.len or starts[tok] > src.len) return error.InvalidDebugSource;
        const pos = starts[tok];
        const entry = try sources.getOrPut(a, file);
        const source = entry.value_ptr;
        if (!entry.found_existing) {
            source.* = .{ .id = @intCast(files.items.len) };
            try files.append(a, ws.interner.get(ws.files.items(.path)[file]));
            try source.starts.append(a, 0);
            for (src, 0..) |c, j| if (c == '\n') {
                try source.starts.append(a, @intCast(j + 1));
            };
        }
        const lines = source.starts.items;
        var lo: usize = 0;
        var hi = lines.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (lines[mid] <= pos) lo = mid + 1 else hi = mid;
        }
        const rows = try a.alloc(debug.Row, 1);
        rows[0] = .{ .pc_off = 0, .file_id = source.id, .line = @intCast(lo), .col = pos - lines[lo - 1] + 1 };
        const end = if (i + 1 < offsets.len) offsets[i + 1] else layout.text_size;
        if (end <= off or end > layout.text_size) return error.InvalidFunctionOffset;
        const code: usize = layout.text_offset;
        try ranges.append(a, .{ .base_pc = layout.text_addr + off, .size = @intCast(end - off), .map = .{ .id = hash(img[code + off .. code + end]), .name = l.module.functions.items[i].name, .rows = rows } });
    }
    if (ranges.items.len == 0) return error.NoDebugFunctions;
    const index = try debug.SidecarIndex.init(files.items, ranges.items);
    var out = Io.Writer.Allocating.init(a);
    const w = &out.writer;
    try w.writeLeb128(index.files.len);
    for (index.files) |f| {
        try w.writeAll(f);
        try w.writeByte(0);
    }
    for (index.ranges) |r| {
        try w.writeLeb128(r.base_pc - layout.text_addr);
        try w.writeLeb128(r.size);
        try w.writeAll(&r.map.id);
        try w.writeAll(r.map.name);
        try w.writeByte(0);
        const row = r.map.rows[0];
        try w.writeLeb128(row.file_id);
        try w.writeLeb128(row.line);
        try w.writeLeb128(row.col);
    }
    const store = try debugStore(io, env);
    defer store.close(io);
    try extents.write(a, io, store, try debugKey(a, io, path, img), &.{.{ .bytes = out.written(), .compress = true }});
    try writeDsym(a, io, path, layout.uuid, index);
}

pub fn readDebug(a: Allocator, io: Io, env: std.process.Environ, path: Bytes, img: Bytes, layout: macho.DebugLayout) !debug.SidecarIndex {
    const store = try debugStore(io, env);
    defer store.close(io);
    var hit = extents.open(a, io, store, try debugKey(a, io, path, img)) catch |err| switch (err) {
        error.FileNotFound => return diagnose("no debug index for {s}, rebuild with --dsym", .{path}),
        else => return err,
    };
    defer hit.deinit();
    if (hit.values.len != 1) return error.InvalidDebugIndex;
    // The index borrows its names from these bytes, so they must outlive the mapping.
    var rd = Io.Reader.fixed(try a.dupe(u8, hit.values[0]));
    const count = try rd.takeLeb128(u32);
    if (count > rd.bufferedLen()) return error.InvalidDebugSource;
    const files = try a.alloc(Bytes, count);
    for (files) |*f| f.* = try rd.takeSentinel(0);
    var ranges: std.ArrayList(debug.Range) = .empty;
    while (rd.bufferedLen() != 0) {
        const off = try rd.takeLeb128(u32);
        const size = try rd.takeLeb128(u32);
        if (@as(u64, off) + size > layout.text_size) return error.InvalidFunctionOffset;
        const id = (try rd.take(32))[0..32].*;
        const name = try rd.takeSentinel(0);
        const rows = try a.alloc(debug.Row, 1);
        rows[0] = .{ .pc_off = 0, .file_id = try rd.takeLeb128(u32), .line = try rd.takeLeb128(u32), .col = try rd.takeLeb128(u32) };
        try ranges.append(a, .{ .base_pc = try std.math.add(u64, layout.text_addr, off), .size = size, .map = .{ .id = id, .name = name, .rows = rows } });
    }
    return debug.SidecarIndex.init(files, ranges.items);
}
