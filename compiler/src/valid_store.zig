//! ZBA2 v3. Lengths are little-endian u32 except the total byte count.
//! Root items are already a range in extra_data, indexed by node zero.
//! All borrowed wire views expire with the Blob mapping.
const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const cwd = Io.Dir.cwd;
const workspace = @import("sema/workspace/mod.zig");
const Workspace = workspace.Workspace;
const discovery = @import("sema/workspace/discovery.zig");
const lexer = @import("front/lexer.zig");
const parser = @import("front/parser/mod.zig");
const macro = @import("front/macro/mod.zig");
const cas = @import("cas.zig");
const slice = @import("store/item_slice.zig");
const Bytes = []const u8;
const join = std.fs.path.join;
const bad = error.InvalidZbast;

const codec = @import("store/valid_codec.zig");
const publication = @import("store/publication.zig");
const Edge = codec.Edge;
const Reader = codec.Reader;
const Writer = codec.Writer;
const narrow = codec.narrow;
pub const ValId = cas.ContentId;
/// Caller owns cache_path.
pub const ImportResult = struct { val_id: ValId, file_count: u32, item_count: u32, elapsed_ms: f64, cache_path: []u8 };
pub const PatchResult = struct { old_val_id: ValId, new_val_id: ValId, patched_items: u32, patched_files: u32, untouched_files: u32, elapsed_ms: f64 };
pub const ExportResult = struct { file_count: u32, total_bytes: usize };

pub fn formatValId(id: ValId) [67]u8 {
    return "b3:".* ++ cas.formatHex(id);
}
pub fn parseValId(text: Bytes) ?ValId {
    if (text.len != 67 or !std.mem.startsWith(u8, text, "b3:")) return null;
    var id: ValId = undefined;
    _ = std.fmt.hexToBytes(&id, text[3..]) catch return null;
    return id;
}
pub fn isValId(text: Bytes) bool {
    return parseValId(text) != null;
}

fn cacheDir(a: Allocator, override: ?Bytes, home: ?Bytes) ![]u8 {
    if (override) |p| return a.dupe(u8, p);
    if (home) |h| return join(a, &.{ h, ".blaze/cache/zig-v1" });
    return a.dupe(u8, "/tmp/blaze-cache-zig-v1");
}
pub fn resolveCacheDir(gpa: Allocator, environ: std.process.Environ) ![]u8 {
    if (@import("builtin").os.tag == .windows) return cacheDir(gpa, workspace.envVar("BLAZE_CACHE_DIR"), workspace.lookupEnv(environ, "HOME"));
    return cacheDir(gpa, environ.getPosix("BLAZE_CACHE_DIR"), environ.getPosix("HOME"));
}
fn cachePath(a: Allocator, cache_root: Bytes, id: ValId) ![]u8 {
    return join(a, &.{ cache_root, "zbast", &(cas.formatHex(id) ++ ".zbast".*) });
}
fn now(io: Io) i96 {
    return Io.Clock.awake.now(io).toNanoseconds();
}
fn elapsed(io: Io, start: i96) f64 {
    return @as(f64, @floatFromInt(now(io) - start)) / 1e6;
}
const crate_fields = .{ "root_file", "file_start", "file_len", "dep_start", "dep_len" };

fn lookup(a: Allocator, io: Io, cache_root: Bytes, id: ValId) !codec.Blob {
    const path = try cachePath(a, cache_root, id);
    defer a.free(path);
    return codec.Blob.open(a, io, path, id) catch |err| switch (err) {
        error.FileNotFound => error.MissingZbast,
        else => err,
    };
}

fn finish(w: *Writer, a: Allocator, io: Io, cache_root: Bytes, n: u32, nc: u32, count: u32, tests: bool, start: i96) !ImportResult {
    const id = try w.seal(n, nc, count, tests);
    const path = try cachePath(a, cache_root, id);
    errdefer a.free(path);
    try publication.write(io, cwd(), path, &.{w.buf.items}, .{ .make_path = true });
    return .{ .val_id = id, .file_count = n, .item_count = count, .elapsed_ms = elapsed(io, start), .cache_path = path };
}
pub fn loadWorkspace(gpa: Allocator, io: Io, cache_root: Bytes, val_id: ValId, include_tests: bool) !Workspace {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const blob = try lookup(arena.allocator(), io, cache_root, val_id);
    defer blob.deinit();
    if (blob.tests != include_tests) return error.IncludeTestsMismatch;
    if (blob.nc > blob.graph.len / (9 + 4 * crate_fields.len)) return bad;
    var path_bytes: usize = 0;
    for (blob.files) |f| path_bytes += f.path.len;
    var ws = Workspace{
        .interner = try cas.StringInterner.initCapacity(gpa, blob.files.len + 2 * @as(usize, blob.nc), path_bytes + blob.graph.len),
        .include_tests = include_tests,
    };
    errdefer ws.deinit(gpa);
    try ws.files.ensureTotalCapacity(gpa, blob.files.len);
    try ws.crates.ensureTotalCapacity(gpa, blob.nc);
    var r = Reader{ .b = blob.graph };
    for (0..try r.num()) |_| {
        _ = try r.str();
        _ = try r.str();
    }
    for (0..blob.nc) |_| {
        var c: workspace.CrateRow = undefined;
        c.name = try ws.interner.intern(gpa, try r.str());
        c.edition = try ws.interner.intern(gpa, try r.str());
        c.sysroot_tier = std.enums.fromInt(workspace.SysrootTier, try r.byte()) orelse return bad;
        inline for (crate_fields) |f| @field(c, f) = try r.num();
        if (c.root_file != workspace.NONE and c.root_file >= blob.files.len) return bad;
        ws.recordSysrootTier(c.sysroot_tier);
        ws.crates.appendAssumeCapacity(c);
    }
    for (0..try r.num()) |_| {
        const from = try r.num();
        const to = try r.num();
        if (from >= blob.nc or to >= blob.nc) return bad;
        const alias = try ws.interner.intern(gpa, try r.str());
        try ws.crate_dep_edges.append(gpa, .{ .from = from, .to = to, .alias = alias });
    }
    for (0..try r.num()) |_| {
        const cid = try r.num();
        if (cid >= blob.nc) return bad;
        try ws.crate_dag_order.append(gpa, cid);
    }
    for (&ws.sysroot_present) |*v| v.* = try r.flag();
    try r.end();
    for (blob.files) |f| try f.restore(gpa, &ws);
    for (blob.edges) |e| {
        const idx: u32 = @truncate(e.key);
        if (idx >= ws.files.items(.ast)[e.key >> 32].nodes.len) return bad;
        try ws.mod_files.put(gpa, e.key, e.child);
    }
    return ws;
}

fn safe(path: Bytes) !Bytes {
    if (std.mem.eql(u8, path, "<memory>")) return "memory.rs";
    const p = if (std.fs.path.isAbsolute(path)) std.fs.path.basename(path) else path;
    var it = std.mem.splitScalar(u8, p, '/');
    while (it.next()) |part| {
        if (part.len == 0 or std.mem.eql(u8, part, ".") or std.mem.eql(u8, part, "..") or std.mem.findAny(u8, part, "\\:\x00") != null) return error.InvalidExportPath;
    }
    return p;
}
fn relative(path: Bytes, base: ?Bytes) !Bytes {
    if (base) |b| {
        if (std.mem.startsWith(u8, path, b) and path.len > b.len and path[b.len] == '/') return safe(path[b.len + 1 ..]);
    }
    if (std.mem.startsWith(u8, path, "./")) return safe(path[2..]);
    return safe(path);
}
pub fn importPath(gpa: Allocator, io: Io, cache_root: Bytes, path: Bytes, opts: workspace.LoadOptions) !ImportResult {
    const start = now(io);
    var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, opts);
    defer ws.deinit(gpa);
    const single = workspace.isSource(path);
    var base = if (single) std.fs.path.dirname(path) orelse "." else path;
    if (single and std.mem.eql(u8, std.fs.path.basename(base), "src")) {
        const parent = std.fs.path.dirname(base) orelse ".";
        if (!try hasManifest(gpa, io, base) and try hasManifest(gpa, io, parent)) base = parent;
    }
    return save(gpa, io, cache_root, &ws, opts.include_tests, base, single, start);
}
fn hasManifest(a: Allocator, io: Io, dir: Bytes) !bool {
    const path = try join(a, &.{ dir, "Cargo.toml" });
    defer a.free(path);
    cwd().access(io, path, .{}) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return true;
}
pub fn saveWorkspace(gpa: Allocator, io: Io, cache_root: Bytes, ws: *const Workspace, include_tests: bool) !ImportResult {
    return save(gpa, io, cache_root, ws, include_tests, null, false, now(io));
}
fn save(gpa: Allocator, io: Io, cache_root: Bytes, ws: *const Workspace, tests: bool, base: ?Bytes, single: bool, start: i96) !ImportResult {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var w = try Writer.init(a);
    try w.num(0);
    try w.num(0);
    // Rebuild generated declarations with the loading compiler. They have
    // no input path, and their deferred syntax trees are not source files.
    const file_count = ws.sourceFileCount();
    const generated = @intFromBool(ws.library_file != null);
    const crate_count = ws.crates.len - generated;
    const order = ws.crate_dag_order.items[generated..];
    var manifests: u32 = 0;
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    // Archive paths always use '/', even when the caller passes a native
    // Windows directory. Only disk operations use the original spelling.
    const prefix = if (single) try discovery.sourcePath(a, base.?) else null;
    if (base) |dir| {
        for (0..file_count + 1) |i| {
            var parent: ?Bytes = if (i == 0) "" else std.fs.path.dirname(try relative(ws.interner.get(ws.files.items(.path)[i - 1]), prefix));
            while (parent) |p| : (parent = std.fs.path.dirname(p)) {
                const rel = discovery.logicalPath(try join(a, &.{ p, "Cargo.toml" }));
                if ((try seen.getOrPut(a, rel)).found_existing) break;
                const data = cwd().readFileAlloc(io, try join(a, &.{ dir, rel }), a, .limited(32 * 1024 * 1024)) catch |err| switch (err) {
                    error.FileNotFound => continue,
                    else => return err,
                };
                try w.str(rel);
                try w.str(data);
                manifests += 1;
            }
        }
    }
    std.mem.writeInt(u32, w.buf.items[68..72], manifests, .little);
    for (0..crate_count) |i| {
        const c = ws.crates.get(i);
        try w.str(ws.interner.get(c.name));
        try w.str(ws.interner.get(c.edition));
        try w.byte(@backingInt(c.sysroot_tier));
        inline for (crate_fields) |f| try w.num(@field(c, f));
    }
    try w.num(ws.crate_dep_edges.items.len);
    for (ws.crate_dep_edges.items) |dep| {
        try w.num(dep.from);
        try w.num(dep.to);
        try w.str(ws.interner.get(dep.alias));
    }
    try w.num(order.len);
    try w.words(order);
    for (ws.sysroot_present) |v| try w.byte(@intFromBool(v));
    std.mem.writeInt(u32, w.buf.items[64..68], try narrow(w.buf.items.len - 68), .little);
    const edges = try a.alloc(Edge, ws.mod_files.count());
    var it = ws.mod_files.iterator();
    for (edges) |*e| {
        const entry = it.next().?;
        const k = entry.key_ptr.*;
        const f = ws.files.get(k >> 32);
        const tok = f.ast.nodes.items(.main_tok)[@as(u32, @truncate(k))];
        e.* = .{ .key = k, .child = entry.value_ptr.*, .name = f.lexed.slice(f.src, tok + 1) };
    }
    try codec.writeEdges(&w, edges);
    var total: u32 = 0;
    for (0..file_count) |i| {
        const f = ws.files.get(i);
        const path = ws.interner.get(f.path);
        const rel = try relative(path, prefix);
        var original = f.src;
        if (base) |dir| {
            const disk = if (single or std.fs.path.isAbsolute(path)) path else try join(a, &.{ dir, path });
            original = try cwd().readFileAlloc(io, disk, a, .limited(32 * 1024 * 1024));
            // The workspace discards pre-expansion text. Reject a racing edit
            // instead of pairing unrelated export bytes with an older AST.
            if (!std.mem.eql(u8, original, f.src)) {
                const cfg = macro.CfgEnv{ .is_test = tests };
                const expanded = try macro.MacroEngine.expandSource(a, original, &cfg, .{ .io = io, .base_dir = std.fs.path.dirname(disk) orelse "." }) orelse return error.SourceChanged;
                if (!std.mem.eql(u8, expanded, f.src)) return error.SourceChanged;
            }
        }
        total = try std.math.add(u32, total, try w.file(rel, f.crate_id, original, f.src, f.content_id, &f.lexed, &f.ast));
    }
    return finish(&w, gpa, io, cache_root, try narrow(file_count), try narrow(crate_count), total, tests, start);
}

pub fn exportRs(gpa: Allocator, io: Io, cache_root: Bytes, id: ValId, out_dir: Bytes) !ExportResult {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const blob = try lookup(a, io, cache_root, id);
    defer blob.deinit();
    var r = Reader{ .b = blob.graph };
    const count = try r.num();
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    var total: usize = 0;
    var root = try cwd().createDirPathOpen(io, out_dir, .{});
    defer root.close(io);
    for (0..blob.files.len + count) |i| {
        const path = try safe(if (i < count) try r.str() else blob.files[i - count].path);
        const data = if (i < count) try r.str() else blob.files[i - count].original;
        if ((try seen.getOrPut(a, path)).found_existing) return error.DuplicateExportPath;
        try project(root, io, path, data);
        total += data.len;
    }
    return .{ .file_count = try narrow(blob.files.len), .total_bytes = total };
}
test "store API" {
    std.testing.refAllDecls(@This());
    // Cross the SIMD scratch limit with an odd tree and a partial final block.
    const a = std.testing.allocator;
    const bytes = try a.alloc(u8, 64 + 256 * 1024 + 37);
    defer a.free(bytes);
    for (bytes, 0..) |*b, i| b.* = @truncate(i ^ (i >> 10));
    const key = cas.hashRaw(&("blaze.zbast.v3:".* ++ bytes[0..32].*));
    var expected: ValId = undefined;
    std.crypto.hash.Blake3.hash(bytes[64..], &expected, .{ .key = key });
    try std.testing.expectEqualSlices(u8, &expected, &try codec.digest(a, bytes));
}

const Edit = struct { start: u32, end: u32, text: Bytes };
fn splice(a: Allocator, src: Bytes, edits: []const Edit) !Bytes {
    var n = src.len;
    for (edits) |e| n = try std.math.add(usize, n - (e.end - e.start), e.text.len);
    _ = try narrow(n);
    const dest = try a.alloc(u8, n);
    var tail = src.len;
    var i = edits.len;
    while (i > 0) {
        i -= 1;
        const e = edits[i];
        const gap = src[e.end..tail];
        n -= gap.len;
        @memcpy(dest[n..][0..gap.len], gap);
        n -= e.text.len;
        @memcpy(dest[n..][0..e.text.len], e.text);
        tail = e.start;
    }
    @memcpy(dest[0..n], src[0..tail]);
    return dest;
}

// A larger function body can move subsequent mod nodes. Retain links by name.
const Module = struct {
    file: usize,
    name: Bytes,
};
const ModuleContext = struct {
    pub fn hash(_: ModuleContext, key: Module) u64 {
        return std.hash.Wyhash.hash(key.file, key.name);
    }
    pub fn eql(_: ModuleContext, left: Module, right: Module) bool {
        return left.file == right.file and std.mem.eql(u8, left.name, right.name);
    }
};
const ModuleIndex = std.HashMapUnmanaged(Module, ?u32, ModuleContext, std.hash_map.default_max_load_percentage);
fn relink(index: *ModuleIndex, edges: []Edge, fid: usize, ast: *const parser.Ast, l: *const lexer.LexResult, src: Bytes, tests: bool) !void {
    if (edges.len == 0) return;
    for (edges) |e| index.putAssumeCapacity(.{ .file = fid, .name = e.name }, null);
    for (ast.rootItems()) |node| {
        if (ast.nodes.items(.tag)[node] != .item_mod or ast.nodes.items(.rhs)[node] != parser.null_node) continue;
        if (ast.cfg_disabled_nodes.contains(node) or (!tests and ast.cfg_test_nodes.contains(node))) continue;
        const tok = ast.nodes.items(.main_tok)[node] + 1;
        if (tok >= l.tokens.len) continue;
        const slot = index.getPtr(.{ .file = fid, .name = l.slice(src, tok) }) orelse continue;
        if (slot.* == null) slot.* = node;
    }
    for (edges) |*e| {
        const node = index.get(.{ .file = fid, .name = e.name }).? orelse return error.ModuleGraphChanged;
        e.key = (@as(u64, fid) << 32) | node;
    }
}

pub fn patchValId(gpa: Allocator, io: Io, cache_root: Bytes, old_id: ValId, delta_path: Bytes) !PatchResult {
    const start = now(io);
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const blob = try lookup(a, io, cache_root, old_id);
    defer blob.deinit();
    if (blob.files.len == 0) return error.EmptyWorkspace;
    const delta = try cwd().readFileAlloc(io, delta_path, a, .limited(32 * 1024 * 1024));
    const sliced = try slice.sliceSource(a, delta);
    var replacements: std.StringHashMapUnmanaged(Bytes) = .empty;
    for (sliced.items.items) |s| {
        const name = s.nameSlice(delta);
        if (name.len != 0) try replacements.put(a, name, s.fullSlice(delta));
    }
    const changes = try a.alloc(?Bytes, blob.files.len);
    @memset(changes, null);
    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    var matched: u32 = 0;
    for (blob.files, changes) |f, *change| {
        edits.clearRetainingCapacity();
        var r = Reader{ .b = f.items };
        var prev: u32 = 0;
        for (0..f.count) |_| {
            _ = try r.byte();
            const begin = try r.num();
            const end = try r.num();
            const ns = try r.num();
            const ne = try r.num();
            _ = try r.take(4 * 4 + 64);
            if (begin < prev or begin > end or end > f.original.len or ns > ne or ne > f.original.len) return bad;
            prev = end;
            if (replacements.get(f.original[ns..ne])) |text| try edits.append(a, .{ .start = begin, .end = end, .text = text });
        }
        if (edits.items.len != 0) {
            change.* = try splice(a, f.original, edits.items);
            matched = try std.math.add(u32, matched, try narrow(edits.items.len));
        }
    }
    if (matched == 0) {
        changes[0] = try std.mem.concat(a, u8, &.{ blob.files[0].original, "\n", delta });
        matched = try narrow(sliced.items.items.len);
    }
    var w = try Writer.init(a);
    try w.str(blob.graph);
    const edge_start = w.buf.items.len;
    try codec.writeEdges(&w, blob.edges);
    const edge_end = w.buf.items.len;
    var total: u32 = 0;
    var patched: u32 = 0;
    // writeEdges sorts by file then node. Relinking only changes the low word.
    var remaining = blob.edges;
    var modules: ModuleIndex = .empty;
    try modules.ensureTotalCapacity(a, try narrow(blob.edges.len));
    for (blob.files, changes, 0..) |f, change, fid| {
        const original = change orelse {
            try w.str(f.raw);
            total = try std.math.add(u32, total, f.count);
            continue;
        };
        patched += 1;
        const cfg = macro.CfgEnv{ .is_test = blob.tests };
        const src = try macro.MacroEngine.expandSource(a, original, &cfg, .{ .io = io, .base_dir = std.fs.path.dirname(f.path) orelse "." }) orelse original;
        const l = try lexer.lex(a, src);
        const ast = try parser.parseWithCfg(a, src, &l.tokens, &cfg);
        while (remaining.len != 0 and remaining[0].key >> 32 < fid) remaining = remaining[1..];
        var count: usize = 0;
        while (count < remaining.len and remaining[count].key >> 32 == fid) count += 1;
        try relink(&modules, remaining[0..count], fid, &ast, &l, src, blob.tests);
        total = try std.math.add(u32, total, try w.file(f.path, f.cid, original, src, cas.hashDomain("blaze.src.v1", src), &l, &ast));
    }
    // Only node IDs changed. Rewrite the sorted table directly in its original span.
    var table = Writer{ .a = a, .buf = .initBuffer(w.buf.items[edge_start..edge_end]) };
    try codec.writeEdges(&table, blob.edges);
    std.debug.assert(table.buf.items.len == edge_end - edge_start);
    const result = try finish(&w, a, io, cache_root, try narrow(blob.files.len), blob.nc, total, blob.tests, start);
    return .{ .old_val_id = old_id, .new_val_id = result.val_id, .patched_items = matched, .patched_files = patched, .untouched_files = result.file_count - patched, .elapsed_ms = result.elapsed_ms };
}

test "ZBA2 round trip, item patch and integrity" {
    const t = std.testing;
    const a = t.allocator;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(io, ".", a);
    defer a.free(base);
    const input = try join(a, &.{ base, "input" });
    defer a.free(input);
    const output = try join(a, &.{ base, "output" });
    defer a.free(output);
    const delta = try join(a, &.{ base, "delta.rs" });
    defer a.free(delta);
    var tmp_buffer: [4096]u8 = undefined;
    const manifest = "[package]\nname = \"sample\"\nversion = \"0.1.0\"\nedition = \"2021\"\n";
    try publication.write(io, cwd(), try std.fmt.bufPrint(&tmp_buffer, "{s}/Cargo.toml", .{input}), &.{manifest}, .{ .make_path = true });
    try publication.write(io, cwd(), try std.fmt.bufPrint(&tmp_buffer, "{s}/src/lib.rs", .{input}), &.{"fn one() {}\nmod child;\nfn two() {}\n"}, .{ .make_path = true });
    try publication.write(io, cwd(), try std.fmt.bufPrint(&tmp_buffer, "{s}/src/child.rs", .{input}), &.{"#[cfg(any())] #[derive(Clone)] struct Foo;\n"}, .{ .make_path = true });
    try t.expectError(error.MissingZbast, loadWorkspace(a, io, base, @splat(0), false));
    const saved = try importPath(a, io, base, input, .{ .jobs = 1 });
    defer a.free(saved.cache_path);
    try t.expectEqual(saved.val_id, parseValId(&formatValId(saved.val_id)).?);
    try t.expectEqual(2, saved.file_count);
    try publication.write(io, cwd(), delta, &.{"fn one() { let a = 123; }\nfn two() { one(); }"}, .{ .make_path = true });
    const p = try patchValId(a, io, base, saved.val_id, delta);
    var scratch = std.heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    const before = try lookup(scratch.allocator(), io, base, saved.val_id);
    defer before.deinit();
    const after = try lookup(scratch.allocator(), io, base, p.new_val_id);
    defer after.deinit();
    for (before.files, after.files) |old, new| {
        if (std.mem.eql(u8, old.path, "src/child.rs")) try t.expectEqualSlices(u8, old.raw, new.raw);
    }
    const single = try importPath(a, io, base, try std.fmt.bufPrint(&tmp_buffer, "{s}/src/lib.rs", .{input}), .{});
    defer a.free(single.cache_path);
    const one = try lookup(scratch.allocator(), io, base, single.val_id);
    defer one.deinit();
    try t.expectEqualStrings("src/lib.rs", one.files[0].path);
    var graph = Reader{ .b = one.graph };
    try t.expectEqual(1, try graph.num());
    try t.expectEqual(2, p.patched_items);
    try t.expectEqual(1, p.untouched_files);
    var ws = try loadWorkspace(a, io, base, p.new_val_id, false);
    defer ws.deinit(a);
    try t.expectEqual(2, ws.totalFns());
    try t.expectEqual(1, ws.mod_files.count());
    var children = ws.mod_files.valueIterator();
    const child = ws.files.items(.ast)[children.next().?.*];
    try t.expect(child.cfg_disabled_nodes.contains(child.rootItems()[0]));
    _ = try exportRs(a, io, base, p.new_val_id, output);
    const out = try tmp.dir.readFileAlloc(io, "output/src/lib.rs", a, .limited(1024));
    defer a.free(out);
    try t.expectEqualStrings("fn one() { let a = 123; }\nmod child;\nfn two() { one(); }\n", out);
    const cargo = try tmp.dir.readFileAlloc(io, "output/Cargo.toml", a, .limited(1024));
    defer a.free(cargo);
    try t.expectEqualStrings(manifest, cargo);
    const bytes = try cwd().readFileAlloc(io, saved.cache_path, a, .unlimited);
    defer a.free(bytes);
    bytes[bytes.len - 1] ^= 1;
    try publication.write(io, cwd(), saved.cache_path, &.{bytes}, .{ .make_path = true });
    try t.expectError(error.ValIdMismatch, loadWorkspace(a, io, base, saved.val_id, false));
}

// Open one component at a time so a pre-existing symlink cannot redirect export.
fn project(root: Io.Dir, io: Io, path: Bytes, data: Bytes) !void {
    var dir = root;
    var owned = false;
    defer if (owned) dir.close(io);
    var parts = std.mem.splitScalar(u8, path, '/');
    var leaf = parts.next().?;
    while (parts.next()) |next| {
        const child = try dir.createDirPathOpen(io, leaf, .{ .open_options = .{ .follow_symlinks = false } });
        if (owned) dir.close(io);
        dir = child;
        owned = true;
        leaf = next;
    }
    try publication.write(io, dir, leaf, &.{data}, .{ .make_path = false });
}

test "ZBA2 in-memory save and append" {
    const t = std.testing;
    const a = t.allocator;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(io, ".", a);
    defer a.free(base);
    var ws = try Workspace.loadFromSource(a, "sample", "fn initial() {}");
    defer ws.deinit(a);
    const saved = try saveWorkspace(a, io, base, &ws, false);
    defer a.free(saved.cache_path);
    const delta = try join(a, &.{ base, "delta.rs" });
    defer a.free(delta);
    try publication.write(io, cwd(), delta, &.{"fn extra() {}"}, .{ .make_path = true });
    const patched = try patchValId(a, io, base, saved.val_id, delta);
    var loaded = try loadWorkspace(a, io, base, patched.new_val_id, false);
    defer loaded.deinit(a);
    try t.expectEqual(2, loaded.totalFns());
    try t.expectEqualStrings("fn initial() {}\nfn extra() {}", loaded.files.items(.src)[0]);
    try t.expect(!isValId("b3:bad"));
    try t.expectError(error.InvalidExportPath, safe("../escape.rs"));
}
