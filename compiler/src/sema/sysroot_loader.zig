//! Discover the Blaze sysroot and Rust library independently of the caller's cwd.
const std = @import("std");
const workspace = @import("workspace/mod.zig");
const Workspace = workspace.Workspace;
const Allocator = std.mem.Allocator;
const Io = std.Io;
const path = std.fs.path;

const Tree = enum { sysroot, library };

fn searchParents(gpa: Allocator, io: Io, start: []const u8, tree: Tree) !?[]u8 {
    const absolute = try Io.Dir.cwd().realPathFileAlloc(io, start, gpa);
    defer gpa.free(absolute);
    var dir: []const u8 = absolute;
    while (true) {
        const candidate = try path.join(gpa, &.{ dir, switch (tree) {
            .sysroot => "compiler/sysroot/lib.bl",
            .library => "library",
        } });
        errdefer gpa.free(candidate);
        const found = switch (tree) {
            .sysroot => try workspace.pathExists(io, candidate),
            .library => try isVendoredLibrary(io, candidate),
        };
        if (found) return candidate;
        gpa.free(candidate);
        dir = path.dirname(dir) orelse return null;
    }
}

fn isVendoredLibrary(io: Io, candidate: []const u8) !bool {
    var library = Io.Dir.cwd().openDir(io, candidate, .{}) catch |err| switch (err) {
        error.FileNotFound, error.NotDir => return false,
        else => return err,
    };
    defer library.close(io);
    const Marker = struct { name: []const u8, kind: Io.File.Kind };
    var valid = true;
    for ([_]Marker{
        .{ .name = ".cargo/config.toml", .kind = .file },
        .{ .name = "vendor", .kind = .directory },
    }) |marker| {
        const stat = library.statFile(io, marker.name, .{}) catch |err| switch (err) {
            error.FileNotFound => return false,
            else => return err,
        };
        if (stat.kind != marker.kind) valid = false;
    }
    return valid;
}

fn discover(gpa: Allocator, io: Io, start_dir: []const u8, tree: Tree) !?[]u8 {
    if (try searchParents(gpa, io, start_dir, tree)) |found| return found;
    const exe_dir = try std.process.executableDirPathAlloc(io, gpa);
    defer gpa.free(exe_dir);
    return searchParents(gpa, io, exe_dir, tree);
}

/// Caller owns the path. An explicit BLAZE_SYSROOT directory or lib.bl
/// takes precedence, and an invalid override is an error.
pub fn locateSysroot(gpa: Allocator, io: Io, start_dir: []const u8) !?[]u8 {
    if (workspace.envVar("BLAZE_SYSROOT")) |value| {
        const file = if (std.mem.eql(u8, path.basename(value), "lib.bl"))
            try gpa.dupe(u8, value)
        else
            try path.join(gpa, &.{ value, "lib.bl" });
        defer gpa.free(file);
        const absolute = try Io.Dir.cwd().realPathFileAlloc(io, file, gpa);
        defer gpa.free(absolute);
        return try gpa.dupe(u8, absolute);
    }
    return discover(gpa, io, start_dir, .sysroot);
}

/// Caller owns the returned library directory.
pub fn locateLibrary(gpa: Allocator, io: Io, start_dir: []const u8) !?[]u8 {
    return discover(gpa, io, start_dir, .library);
}

fn verifySyntax(ws: *const Workspace) !void {
    if (ws.totalParseErrors() != 0 or ws.totalInvalidTokens() != 0) return error.InvalidSysrootSyntax;
}

/// Require direct module edges from lib.bl, so unrelated nested files cannot
/// mask a missing sysroot module.
pub fn verifyModules(ws: *const Workspace) !void {
    try verifySyntax(ws);
    if (ws.crates.len == 0) return error.MissingSysroot;
    const root = ws.crates.items(.root_file)[0];
    const Module = enum { borrow, collections, io, iter, sync, alloc };
    var missing: std.EnumSet(Module) = .full;
    var edges = ws.mod_files.iterator();
    while (edges.next()) |edge| {
        if (edge.key_ptr.* >> 32 != root) continue;
        const child = ws.interner.get(ws.files.items(.path)[edge.value_ptr.*]);
        const base = path.basename(child);
        const name = if (std.mem.eql(u8, base, "mod.bl"))
            path.basename(path.dirname(child) orelse return error.InvalidSysrootPath)
        else
            workspace.sourceStem(base);
        const module = if (std.mem.endsWith(u8, child, "alloc/slab.bl")) "alloc" else name;
        if (std.meta.stringToEnum(Module, module)) |id| missing.remove(id);
    }
    if (missing.count() != 0) {
        @branchHint(.unlikely);
        return error.MissingSysrootModule;
    }
}

/// Single-slot snapshot for one compilation session. Borrowed workspaces
/// remain valid until replacement or deinit. Use one allocator throughout.
pub const SysrootCache = struct {
    entry: ?struct { file: [:0]u8, ws: Workspace } = null,

    pub fn deinit(self: *SysrootCache, gpa: Allocator) void {
        if (self.entry) |*entry| {
            entry.ws.deinit(gpa);
            gpa.free(entry.file);
            self.entry = null;
        }
    }

    pub fn load(self: *SysrootCache, gpa: Allocator, io: Io, file: []const u8) !*Workspace {
        const resolved = try Io.Dir.cwd().realPathFileAlloc(io, file, gpa);
        errdefer gpa.free(resolved);
        if (self.entry) |*entry| {
            if (std.mem.eql(u8, resolved, entry.file)) {
                gpa.free(resolved);
                return &entry.ws;
            }
        }
        var ws = try Workspace.loadFromPathWithOptions(gpa, io, resolved, .{});
        errdefer ws.deinit(gpa);
        try verifyModules(&ws);
        self.deinit(gpa);
        self.entry = .{ .file = resolved, .ws = ws };
        return &self.entry.?.ws;
    }
};

const resolve = @import("resolve/mod.zig");
const loader = @import("parallel_loader.zig");
const sysroot_name = "blaze_sysroot";

pub fn findSysrootCrate(ws: *const Workspace) ?u32 {
    const name = ws.interner.lookup(sysroot_name) orelse return null;
    for (ws.crates.items(.name), 0..) |candidate, id| {
        if (candidate == name) return @intCast(id);
    }
    return null;
}

/// Attach before resolution, using the workspace's allocator. Stage the disk
/// load so syntax and allocation failures cannot publish a partial crate.
pub fn attachSysroot(gpa: Allocator, io: Io, ws: *Workspace, start_dir: []const u8) !?u32 {
    if (findSysrootCrate(ws)) |id| return id;
    const root = try locateSysroot(gpa, io, start_dir) orelse return null;
    defer gpa.free(root);

    var staged = try Workspace.initEmpty(gpa, false);
    defer staged.deinit(gpa);
    staged.compute_content_hashes = ws.compute_content_hashes;
    try loader.loadCratesParallel(gpa, io, &staged, .{}, &.{.{
        .crate_id = 0,
        .name = sysroot_name,
        .root_path = root,
        .cfg = .{ .is_test = false },
    }});
    try verifySyntax(&staged);

    const id: u32 = @intCast(ws.crates.len);
    const start: u32 = @intCast(ws.files.len);
    const name = try ws.interner.intern(gpa, sysroot_name);
    const edition = try ws.interner.intern(gpa, "2024");
    // The loader owns all parsed data through its worker arenas. Keep the
    // arena headers stable, including allocations added to the AST maps.
    const arena = staged.shards[0].allocator();
    for (staged.files.items(.ast), staged.files.items(.path)) |*ast, *file_path| {
        // Consumer test discovery uses ws.include_tests even for dependencies.
        if (ast.test_nodes.count() != 0 or ast.cfg_test_nodes.count() != 0) {
            // The original map may belong to another worker arena.
            ast.cfg_disabled_nodes = try ast.cfg_disabled_nodes.clone(arena);
            for ([_]@TypeOf(ast.test_nodes){ ast.test_nodes, ast.cfg_test_nodes }) |nodes| {
                var keys = nodes.keyIterator();
                while (keys.next()) |node| try ast.cfg_disabled_nodes.put(arena, node.*, {});
            }
        }
        file_path.* = try ws.interner.intern(gpa, staged.interner.get(file_path.*));
    }

    try ws.files.ensureUnusedCapacity(gpa, staged.files.len);
    try ws.mod_files.ensureUnusedCapacity(gpa, staged.mod_files.count());
    try ws.crates.ensureUnusedCapacity(gpa, 1);
    try ws.crate_dag_order.ensureUnusedCapacity(gpa, 1);
    const shards = try gpa.realloc(ws.shards, ws.shards.len + staged.shards.len);
    @memcpy(shards[ws.shards.len..], staged.shards);
    ws.shards = shards;
    gpa.free(staged.shards);
    staged.shards = &.{};

    for (0..staged.files.len) |i| {
        var row = staged.files.get(i);
        row.crate_id = id;
        ws.files.appendAssumeCapacity(row);
    }
    var edges = staged.mod_files.iterator();
    while (edges.next()) |edge| {
        // Only the high half (parent FileId) moves. Node indices are file-local.
        ws.mod_files.putAssumeCapacity(edge.key_ptr.* + (@as(u64, start) << 32), start + edge.value_ptr.*);
    }
    ws.crates.appendAssumeCapacity(.{
        .name = name,
        .edition = edition,
        .sysroot_tier = .std,
        .root_file = start,
        .file_start = start,
        .file_len = @intCast(staged.files.len),
        .dep_start = 0,
        .dep_len = 0,
    });
    ws.crate_dag_order.appendAssumeCapacity(id);
    ws.recordSysrootTier(.std);
    return id;
}

pub fn findSysrootFn(ws: *const Workspace, res: *const resolve.ResolveResult, file_suffix: []const u8, fn_name: []const u8) ?resolve.ItemId {
    return findItem(ws, res, file_suffix, fn_name, &.{.fn_def});
}

pub fn findAllocFn(ws: *const Workspace, res: *const resolve.ResolveResult, name: []const u8) ?resolve.ItemId {
    return findSysrootFn(ws, res, "alloc/slab.bl", name);
}

pub fn findSysrootType(ws: *const Workspace, res: *const resolve.ResolveResult, file_suffix: []const u8, type_name: []const u8) ?resolve.ItemId {
    return findItem(ws, res, file_suffix, type_name, &.{ .struct_def, .enum_def });
}

fn findItem(ws: *const Workspace, res: *const resolve.ResolveResult, suffix: []const u8, name: []const u8, comptime kinds: []const resolve.ItemKind) ?resolve.ItemId {
    const accepted = comptime std.EnumSet(resolve.ItemKind).initMany(kinds);
    const crate = findSysrootCrate(ws) orelse return null;
    const sym = ws.interner.lookup(name) orelse return null;
    for (res.items.items(.name), 0..) |candidate, i| {
        if (candidate != sym or !accepted.contains(res.items.items(.kind)[i])) continue;
        const file = res.items.items(.file_id)[i];
        if (file >= ws.files.len or ws.files.items(.crate_id)[file] != crate) continue;
        if (std.mem.endsWith(u8, ws.interner.get(ws.files.items(.path)[file]), suffix)) return @intCast(i);
    }
    return null;
}

test "attached sysroot resolves in a consumer test workspace" {
    const gpa = std.testing.allocator;
    var ws = try Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "consumer", "#[test] fn consumer_test() {}", .{ .include_tests = true });
    defer ws.deinit(gpa);
    const id = try attachSysroot(gpa, std.testing.io, &ws, ".") orelse return error.MissingSysroot;
    const count = ws.files.len;
    try std.testing.expectEqual(@as(?u32, id), try attachSysroot(gpa, std.testing.io, &ws, "."));
    try std.testing.expectEqual(count, ws.files.len);

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    try std.testing.expectEqual(@as(usize, 1), res.test_items.items.len);
    try std.testing.expect(findSysrootFn(&ws, &res, "collections/sort.bl", "sort_slice") != null);
    try std.testing.expect(findSysrootFn(&ws, &res, "sort.bl", "sort_by") != null);
    try std.testing.expect(findSysrootType(&ws, &res, "vec_deque.bl", "BlazeVecDeque") != null);
    try std.testing.expect(findSysrootType(&ws, &res, "io/cursor.bl", "BlazeSeekFrom") != null);
    try std.testing.expect(findSysrootType(&ws, &res, "sort.bl", "sort_slice") == null);
}

const outlines = @import("outlines");
const Member = enum {
    first,
    first_mut,
    last,
    last_mut,
    is_ascii,
    is_ascii_alphabetic,
    is_ascii_digit,
    is_ascii_octdigit,
    is_ascii_alphanumeric,
    is_ascii_hexdigit,
    is_ascii_lowercase,
    is_ascii_uppercase,
    is_ascii_whitespace,
    is_ascii_control,
    is_ascii_graphic,
    is_ascii_punctuation,
    is_some,
    is_none,
    is_ok,
    is_err,
    from_le,
    from_be,
    to_le,
    to_be,
    swap_bytes,
    reverse_bits,
    abs_diff,
    unsigned_abs,
    checked_neg,
    overflowing_neg,
    overflowing_abs,
    checked_abs,
    checked_div,
    checked_rem,
    saturating_mul,
    div_ceil,
    checked_add_signed,
    checked_sub_signed,
    overflowing_add_signed,
    overflowing_sub_signed,
    abs,
    copysign,
    exp,
    is_positive,
    is_negative,
    wrapping_abs,
    saturating_add,
    saturating_sub,
    unchecked_shl,
    unchecked_shr,
    checked_shl,
    checked_shr,
    wrapping_shl,
    wrapping_shr,
    overflowing_shl,
    overflowing_shr,
    unbounded_shl,
    unbounded_shr,
    rotate_left,
    rotate_right,
    count_ones,
    count_zeros,
    leading_zeros,
    leading_ones,
    trailing_zeros,
    trailing_ones,
    cast_unsigned,
    cast_signed,
    next_power_of_two,
    checked_next_power_of_two,
    wrapping_next_power_of_two,
    is_multiple_of,
    overflowing_div,
    overflowing_rem,
    wrapping_div,
    wrapping_rem,
    saturating_div,
    is_power_of_two,
    bit_width,
    isolate_lowest_one,
    wrapping_neg,
    wrapping_add,
    wrapping_sub,
    wrapping_mul,
    checked_add,
    checked_sub,
    checked_mul,
    overflowing_add,
    overflowing_sub,
    overflowing_mul,
};

pub fn attachLibrary(gpa: Allocator, ws: *Workspace) !void {
    if (!ws.sysroot_present[0] or ws.library_file != null) return;
    var requested: std.EnumSet(Member) = .empty;
    for (ws.files.items(.lexed), ws.files.items(.src)) |*lex, src| {
        for (lex.tokens.items(.tag), 0..) |tag, i| {
            if (tag != .ident or i == 0) continue;
            const prev = lex.tokens.items(.tag)[i - 1];
            if (prev != .dot and prev != .colon_colon) continue;
            const member = std.meta.stringToEnum(Member, lex.slice(src, i)) orelse continue;
            requested.insert(member);
        }
    }
    if (requested.count() == 0) return;
    var source = Io.Writer.Allocating.init(gpa);
    defer source.deinit();
    const w = &source.writer;
    var emitted: std.EnumSet(Member) = .empty;
    var functions = std.StringHashMapUnmanaged(void).empty;
    defer functions.deinit(gpa);
    while (requested.count() != emitted.count()) {
        const batch = requested.differenceWith(emitted);
        emitted = requested;
        for (&outlines.methods) |*method| {
            const member = std.meta.stringToEnum(Member, method.name) orelse continue;
            if (!batch.contains(member)) continue;
            try w.print("impl {s} {{ {s} }}\n", .{ method.owner, method.source });
            try collectCalls(gpa, method.source, &requested, &functions, false);
        }
    }
    try w.writeAll("pub mod intrinsics {\n");
    var included = std.StringHashMapUnmanaged(void).empty;
    defer included.deinit(gpa);
    while (included.count() != functions.count()) {
        const before = included.count();
        for (&outlines.declarations) |*decl| {
            if (!functions.contains(decl.name) or included.contains(decl.name)) continue;
            try included.put(gpa, decl.name, {});
            try w.print("{s}\n", .{decl.source});
            try collectCalls(gpa, decl.source, &requested, &functions, true);
        }
        if (before == included.count()) return error.MissingIntrinsicDeclaration;
    }
    try w.writeAll("}\n");
    const file: u32 = @intCast(ws.files.len);
    const id: u32 = @intCast(ws.crates.len);
    const bytes = try source.toOwnedSlice();
    errdefer if (ws.files.len == file) gpa.free(bytes);
    try ws.addSource(gpa, "blaze_core", bytes, true);
    if (ws.files.items(.owns_src)[file]) gpa.free(bytes) else ws.files.items(.owns_src)[file] = true;
    ws.library_file = file;
    ws.files.items(.path)[file] = try ws.interner.intern(gpa, "<core>");
    try ws.crate_dag_order.insert(gpa, 0, id);
}

fn collectCalls(gpa: Allocator, src: []const u8, methods: *std.EnumSet(Member), functions: *std.StringHashMapUnmanaged(void), local: bool) !void {
    var lex = try @import("../front/lexer.zig").lex(gpa, src);
    defer lex.deinit(gpa);
    const tags = lex.tokens.items(.tag);
    for (tags, 0..) |tag, i| {
        if (tag != .ident or i < 2 or tags[i + 1] != .l_paren) continue;
        const name = lex.slice(src, i);
        if (tags[i - 1] == .dot) {
            if (std.meta.stringToEnum(Member, name)) |member| methods.insert(member);
        } else if ((tags[i - 1] == .colon_colon and std.mem.eql(u8, lex.slice(src, i - 2), "intrinsics")) or (local and tags[i - 1] == .l_brace)) {
            try functions.put(gpa, name, {});
        }
    }
}

test "unsupported intrinsic declarations fail only when called" {
    const gpa = std.testing.allocator;
    var ws = try Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "core",
        \\mod intrinsics { #[rustc_intrinsic] pub fn unknown_operation(input: u32) -> u32; }
        \\#[test] fn unrelated() { assert_eq!(1, 1); }
        \\#[test] fn call_unknown() { let _ = intrinsics::unknown_operation(42); }
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    const run = @import("lower/tests.zig").runLoweredTests;
    try run(&ws, "unrelated", 1);
    try std.testing.expectError(error.UnsupportedIntrinsic, run(&ws, "call_unknown", 1));
}
