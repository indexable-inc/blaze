const std = @import("std");
const testing = std.testing;
const cas = @import("../../cas.zig");
const lexer = @import("../lexer.zig");
const parser = @import("../parser/mod.zig");
const macro = @import("../macro/mod.zig");
const Workspace = @import("../../sema/workspace/mod.zig").Workspace;
const resolve = @import("../../sema/resolve/mod.zig");
const typeck = @import("../../sema/typeck.zig");

pub fn nestedBindings() !void {
    const gpa = testing.allocator;
    var ws = try Workspace.loadFromSourceWithOptions(gpa, testing.io, "example",
        \\trait Probe { fn z(&self); fn a(&self); }
        \\fn inspect(x: i128, y: u128, s: String, p: &dyn Probe, r: std::ops::Range<u32>) -> i128 { x }
        \\fn helper() {}
        \\#[cfg(test)] mod tests {
        \\    use super::*;
        \\    #[test] #[ignore] #[should_panic] fn check() { helper(); }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    var out = try resolve.resolveWorkspace(gpa, &ws);
    defer out.deinit(gpa);
    try testing.expectEqual(1, out.test_items.items.len);
    const entry = out.test_items.items[0];
    try testing.expectEqualStrings("tests::check", entry.qualified_name);
    try testing.expect(entry.should_panic and entry.ignored);
    const scope = out.items.items(.scope)[entry.item_id];
    try testing.expect(out.lookupInScope(scope, ws.interner.lookup("helper").?) != null);
    const probe = ws.interner.lookup("Probe").?;
    const a = ws.interner.lookup("a").?;
    try testing.expectEqualSlices(cas.SymId, &.{ ws.interner.lookup("z").?, a }, out.traitMethods(probe));
    try testing.expectEqual(@as(?u32, 1), out.traitMethodIndex(probe, a));

    try testing.expectEqual(0, ws.totalParseErrors());
    var tc = try typeck.checkWorkspace(gpa, &ws, &out);
    defer tc.deinit(gpa);
    for ([_]typeck.TypeId{ typeck.TY_I128, typeck.TY_U128 }) |ty| {
        try testing.expect(tc.isInt(ty) and tc.isInt128(ty));
        try testing.expectEqual(ty == typeck.TY_I128, tc.isSigned(ty));
        try testing.expectEqual(16, tc.layoutOf(ty).size);
        try testing.expectEqual(16, tc.layoutOf(ty).@"align");
    }
    const inspect = out.lookupFn(ws.interner.lookup("inspect").?) orelse return error.MissingInspect;
    const probe_item = out.lookupInScope(out.items.items(.scope)[inspect], probe) orelse return error.MissingProbe;
    const dyn_ty = try tc.internDynTrait(gpa, probe, probe_item);
    for ([_]bool{ true, false }) |mut| {
        const ptr = try tc.internRef(gpa, dyn_ty, mut);
        try testing.expect(tc.isFatDyn(ptr));
        try testing.expectEqual(@as(?cas.SymId, probe), tc.dynTraitSym(ptr));
        try testing.expectEqual(16, tc.layoutOf(ptr).size);
    }
    const string = try tc.internString(gpa);
    const range = try tc.internRange(gpa, typeck.TY_U32);
    const sig = tc.fn_sigs.get(inspect) orelse return error.MissingSignature;
    const params = tc.fnSigParams(sig);
    try testing.expectEqual(5, params.len);
    try testing.expectEqual(typeck.TY_I128, sig.ret_ty);
    try testing.expectEqual(typeck.TY_I128, params[0].ty);
    try testing.expectEqual(typeck.TY_U128, params[1].ty);
    try testing.expectEqual(string, params[2].ty);
    try testing.expectEqual(try tc.internRef(gpa, dyn_ty, false), params[3].ty);
    try testing.expectEqual(range, params[4].ty);
    try testing.expect(tc.isAggregate(string) and tc.isAggregate(range));
    try testing.expectEqual(24, tc.layoutOf(string).size);
    try testing.expectEqual(16, tc.layoutOf(range).size);
}

pub fn atomicWidths() !void {
    const gpa = testing.allocator;
    const src =
        \\#[cfg(target_has_atomic = "ptr")] fn set_logger() {}
        \\#[cfg(not(target_has_atomic = "ptr"))] fn fallback() {}
    ;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parseWithCfg(gpa, src, &lexed.tokens, &.{});
    defer ast.deinit(gpa);
    try testing.expectEqual(2, ast.rootItems().len);
    for (ast.rootItems(), [_]bool{ false, true }) |node, disabled|
        try testing.expectEqual(disabled, ast.cfg_disabled_nodes.contains(node));

    const expanded = try macro.MacroEngine.expandSource(gpa,
        \\cfg!(target_has_atomic = "ptr")
    , &.{}, .{}) orelse return error.TestUnexpectedResult;
    defer gpa.free(expanded);
    try testing.expectEqualStrings("true", expanded);
    inline for (.{ "target_has_atomic", "target_has_atomic_load_store", "target_has_atomic_equal_alignment" }) |key| {
        inline for (.{ "8", "16", "32", "64", "ptr" }) |width| {
            try testing.expect(try macro.evalCfg(gpa, &.{}, key ++ " = \"" ++ width ++ "\""));
        }
        try testing.expect(!(try macro.evalCfg(gpa, &.{}, key ++ " = \"128\"")));
    }
    try testing.expect(try macro.evalCfg(gpa, &.{},
        \\all(target_pointer_width = "64", target_endian = "little", target_vendor = "apple", target_feature = "neon")
    ));
    try testing.expect(try macro.evalCfg(gpa, &.{ .target_arch = "x86_64" },
        \\all(target_has_atomic = "ptr", target_feature = "sse2", not(target_feature = "neon"))
    ));
}

pub fn targetFeatures() !void {
    const gpa = testing.allocator;
    const src =
        \\#[cfg(target_os = "macos")] fn apple() {}
        \\#[cfg(windows)] fn win() {}
        \\#[cfg(target_arch = "aarch64")] fn arm() {}
        \\#[cfg(feature = "simd")] fn vector() {}
    ;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    const env = macro.CfgEnv{
        .target_os = "windows",
        .target_family = "windows",
        .target_arch = "x86_64",
        .target_vendor = "pc",
        .features = &.{"simd"},
    };
    var ast = try parser.parseWithCfg(gpa, src, &lexed.tokens, &env);
    defer ast.deinit(gpa);
    try testing.expectEqual(4, ast.rootItems().len);
    for (ast.rootItems(), [_]bool{ true, false, true, false }) |node, disabled|
        try testing.expectEqual(disabled, ast.cfg_disabled_nodes.contains(node));

    // The default workspace targets macOS/aarch64 without optional features.
    var ws = try Workspace.loadFromSource(gpa, "example", src);
    defer ws.deinit(gpa);
    try testing.expectEqual(0, ws.totalParseErrors());
    var out = try resolve.resolveWorkspace(gpa, &ws);
    defer out.deinit(gpa);
    // The crate root is a module item alongside the two enabled functions.
    try testing.expectEqual(3, out.items.len);
    for ([_][]const u8{ "example", "apple", "arm" }) |name| {
        const sym = ws.interner.lookup(name) orelse return error.MissingBinding;
        try testing.expect(std.mem.indexOfScalar(cas.SymId, out.items.items(.name), sym) != null);
    }
}

pub fn modulePath() !void {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data =
        \\#[cfg_attr(unix, path = "unix.rs")]
        \\#[cfg_attr(windows, path = "windows.rs")]
        \\mod os;
        \\#[cfg_attr(unix, allow(dead_code), cfg(windows))]
        \\mod disabled;
    });
    for ([_][]const u8{ "unix.rs", "windows.rs", "os.rs", "disabled.rs" }) |name| {
        try tmp.dir.writeFile(io, .{ .sub_path = name, .data = "pub struct Inner;" });
    }
    const path = try tmp.dir.realPathFileAlloc(io, "lib.rs", gpa);
    defer gpa.free(path);
    var ws = try Workspace.loadFromPath(gpa, io, path);
    defer ws.deinit(gpa);
    try testing.expectEqual(2, ws.files.len);
    try testing.expectEqualStrings("unix.rs", std.fs.path.basename(ws.interner.get(ws.files.items(.path)[1])));
}

pub fn exportedMuncher() !void {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data =
        \\#[macro_export]
        \\macro_rules! my_macro {
        \\    ($($t:tt)*) => { $crate::helper!(@object ($($t)*)) };
        \\}
        \\#[macro_export]
        \\#[doc(hidden)]
        \\macro_rules! helper {
        \\    (@object ($head:tt $($tail:tt)+)) => { $crate::helper!(@object ($($tail)+)) };
        \\    (@object ($last:tt)) => { $crate::Value::Number($last) };
        \\}
        \\macro_rules! private { () => { 999 } }
    });
    const path = try tmp.dir.realPathFileAlloc(io, "lib.rs", gpa);
    defer gpa.free(path);
    var ws = try Workspace.loadFromSourceWithOptions(gpa, io, "caller",
        \\macro_rules! helper { ($($t:tt)*) => { 0 } }
        \\fn value() { other_crate::my_macro!({a: 1} [2, 3] 42) }
        \\fn hidden() { other_crate::private!() }
    , .{ .deps = &.{.{ .name = "other_crate", .path = path }} });
    defer ws.deinit(gpa);
    const expanded = ws.files.items(.src)[0];
    try testing.expect(std.mem.indexOf(u8, expanded, "other_crate::Value::Number(42)") != null);
    try testing.expect(std.mem.indexOf(u8, expanded, "other_crate::private") != null);
    try testing.expect(std.mem.indexOf(u8, expanded, "other_crate::helper") == null);
}

pub fn dependencyIds() !void {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "macros.rs", .data =
        \\#[macro_export] macro_rules! define { () => { pub struct Value; } }
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data =
        \\use exports::*;
        \\mod exports { pub use crate::a::Value as First; pub use crate::g::Value as Last; }
        \\mod a; mod b; mod c; mod d; mod e; mod f; mod g;
    });
    inline for (.{ "a", "b", "c", "d", "e", "f", "g" }) |name| {
        try tmp.dir.writeFile(io, .{ .sub_path = name ++ ".rs", .data = "macros::define!{}" });
    }
    const path = try tmp.dir.realPathFileAlloc(io, "lib.rs", gpa);
    defer gpa.free(path);
    const dep = try tmp.dir.realPathFileAlloc(io, "macros.rs", gpa);
    defer gpa.free(dep);
    const deps = [_]@import("../../sema/workspace/mod.zig").DepSpec{.{ .name = "macros", .path = dep }};
    var reference = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .jobs = 1, .deps = &deps });
    defer reference.deinit(gpa);
    var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .jobs = 4, .deps = &deps });
    defer ws.deinit(gpa);
    try testing.expectEqual(9, ws.files.len);
    try testing.expectEqual(0, ws.totalParseErrors());
    var serial = try resolve.resolveWorkspaceSerial(gpa, &reference);
    defer serial.deinit(gpa);
    var parallel = try resolve.resolveWorkspace(gpa, &ws);
    defer parallel.deinit(gpa);
    try testing.expectEqual(serial.items.len, parallel.items.len);
    for (0..serial.items.len) |id| try testing.expectEqualDeep(serial.items.get(id), parallel.items.get(id));
    const root = parallel.file_scopes.items[ws.crates.items(.root_file)[0]];
    inline for (.{ "First", "Last" }, .{ "a.rs", "g.rs" }) |alias, expected| {
        const symbol = ws.interner.lookup(alias) orelse return error.MissingAlias;
        const id = parallel.lookupInScope(root, symbol) orelse return error.MissingBinding;
        try testing.expectEqual(id, serial.lookupInScope(root, symbol));
        const file = parallel.items.items(.file_id)[id];
        try testing.expectEqualStrings(expected, std.fs.path.basename(ws.interner.get(ws.files.items(.path)[file])));
    }
}

pub fn cfgIfBranches() !void {
    const gpa = testing.allocator;
    var engine = macro.MacroEngine.init(gpa);
    defer engine.deinit();
    _ = try engine.registerFromSource(
        \\macro_rules! cfg_if {
        \\    (@__items) => { selected };
        \\    ($($tokens:tt)*) => { fallback };
        \\}
    );
    const selected = try engine.expandInvocation(gpa, "cfg_if",
        \\if #[cfg(windows)] { wrong }
        \\else if #[cfg(any(test, all(unix, not(windows),),))] { cfg_if!(@__items) }
        \\else if #[cfg(unix)] { wrong }
        \\else {}
    , &.{}, .{});
    defer gpa.free(selected);
    try testing.expectEqualStrings("selected", selected);

    const qualified = (try macro.MacroEngine.expandSource(gpa,
        \\dep::cfg_if! { if #[cfg(windows)] { wrong } else { chosen } }
    , &.{}, .{ .imports = &.{.{ .alias = "dep", .package_name = "cfg-if", .engine = &engine }} })) orelse
        return error.MissingExpansion;
    defer gpa.free(qualified);
    try testing.expectEqualStrings("chosen", qualified);

    for ([_][]const u8{ "if #[cfg(windows)] { wrong } else {}", "if #[cfg(windows)] { wrong }" }) |args| {
        const empty = try engine.expandInvocation(gpa, "cfg_if", args, &.{}, .{});
        defer gpa.free(empty);
        try testing.expectEqualStrings("", empty);
    }
}

pub fn inheritedCfgIf() !void {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDir(io, "a", .default_dir);
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data =
        \\#[macro_use] mod macros;
        \\cfg_if! { if #[cfg(unix)] { mod a; } }
        \\pub use self::a::*;
        \\pub const ANSWER: i32 = VAL;
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "macros.rs", .data =
        \\macro_rules! cfg_if {
        \\    (if #[cfg($pred:meta)] { $item:item }) => { #[cfg($pred)] $item };
        \\}
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "a/mod.rs", .data =
        \\cfg_if! { if #[cfg(unix)] { mod b; } }
        \\pub use self::b::*;
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "a/b.rs", .data = "pub const VAL: i32 = 72;" });
    const path = try tmp.dir.realPathFileAlloc(io, "lib.rs", gpa);
    defer gpa.free(path);
    var ws = try Workspace.loadFromPath(gpa, io, path);
    defer ws.deinit(gpa);
    try testing.expectEqual(4, ws.files.len);
    try testing.expectEqual(0, ws.totalParseErrors());
    var out = try resolve.resolveWorkspace(gpa, &ws);
    defer out.deinit(gpa);
    const root = ws.crates.items(.root_file)[0];
    const val = ws.interner.lookup("VAL") orelse return error.MissingBinding;
    const item = out.lookupInScope(out.file_scopes.items[root], val) orelse return error.MissingBinding;
    const file = out.items.items(.file_id)[item];
    try testing.expect(std.mem.endsWith(u8, ws.interner.get(ws.files.items(.path)[file]), "/a/b.rs"));
}

pub fn conditionalNoStd() !void {
    const gpa = testing.allocator;
    const src = "#![cfg_attr(not(feature = \"std\"), no_std)]";
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    for ([_]bool{ true, false }) |enabled| {
        var ast = try parser.parseWithCfg(gpa, src, &lexed.tokens, &.{ .features = if (enabled) &.{"std"} else &.{} });
        defer ast.deinit(gpa);
        try testing.expectEqual(0, ast.summary.error_count);
        try testing.expectEqual(!enabled, ast.summary.has_no_std);
    }
}

pub fn diskCfg() !void {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data = "[package]\nname = \"probe\"\nversion = \"1.0.0\"\n[lib]\npath = \"lib.rs\"\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data = "#[cfg(test)] fn secret_test() {}\n#[cfg(all(test))] fn env_test() {}" });
    const path = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(path);
    for ([_]bool{ true, false }) |enabled| {
        var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .include_tests = enabled });
        defer ws.deinit(gpa);
        try testing.expectEqual(0, ws.totalParseErrors());
        const ast = &ws.files.items(.ast)[ws.crates.items(.root_file)[0]];
        try testing.expect(ast.cfg_test_nodes.contains(ast.rootItems()[0]));
        var out = try resolve.resolveWorkspace(gpa, &ws);
        defer out.deinit(gpa);
        for ([_][]const u8{ "secret_test", "env_test" }) |name| {
            const found = if (ws.interner.lookup(name)) |sym| out.lookupFn(sym) != null else false;
            try testing.expectEqual(enabled, found);
        }
    }
}

pub fn discoveryPriority() !void {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "nested");
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data = "mod small; mod nested; #[cfg(test)] mod absent; mod large;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "small.rs", .data = "struct S;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "nested/mod.rs", .data = "mod child;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "nested/child.rs", .data = "struct C;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "large.rs", .data = "fn big() { let x = [1,2,3,4,5,6,7,8]; }" });
    const path = try tmp.dir.realPathFileAlloc(io, "lib.rs", gpa);
    defer gpa.free(path);
    for ([_]u32{ 1, 4 }) |jobs| {
        var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .jobs = jobs });
        defer ws.deinit(gpa);
        const expected = [_][]const u8{ "lib.rs", "small.rs", "mod.rs", "child.rs", "large.rs" };
        try testing.expectEqual(expected.len, ws.files.len);
        for (expected, ws.files.items(.path)) |name, sym| try testing.expectEqualStrings(name, std.fs.path.basename(ws.interner.get(sym)));
        const roots = ws.files.items(.ast)[0].rootItems();
        try testing.expectEqual(@as(?u32, null), ws.lookupModFile(0, roots[2]));
        try testing.expectEqual(@as(?u32, 4), ws.lookupModFile(0, roots[3]));
    }
}

pub fn workerScratch() !void {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data = "mod one; mod two;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "one.rs", .data = "macro_rules! make { () => { struct First; } } make!();" });
    try tmp.dir.writeFile(io, .{ .sub_path = "two.rs", .data = "macro_rules! make { () => { struct Other; } } make!();" });
    const path = try tmp.dir.realPathFileAlloc(io, "lib.rs", gpa);
    defer gpa.free(path);
    var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .jobs = 1 });
    defer ws.deinit(gpa);
    try testing.expectEqual(3, ws.files.len);
    for ([_][]const u8{ "First", "Other" }, 1..) |name, i| {
        const row = ws.files.get(i);
        const node = std.mem.findScalar(parser.NodeTag, row.ast.nodes.items(.tag), .item_struct) orelse return error.MissingExpansion;
        try testing.expectEqualStrings(name, row.lexed.slice(row.src, row.ast.nodes.items(.main_tok)[node] + 1));
    }
}

pub fn declarationOrder() !void {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data = "[package]\nname = \"scope_probe\"\nversion = \"1.0.0\"\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "src/lib.rs", .data =
        \\#[macro_use] mod defs;
        \\mod z;
        \\mod private;
        \\mod y;
        \\#[macro_use] mod change;
        \\mod b;
        \\mod a;
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "src/defs.rs", .data =
        \\macro_rules! cfg_if { ($($t:tt)*) => {}; }
        \\macro_rules! emit { () => { struct Early; } }
    });
    // The child can be scheduled before its parent produces a shadowing declaration.
    try tmp.dir.createDirPath(io, "src/private");
    try tmp.dir.writeFile(io, .{ .sub_path = "src/private.rs", .data =
        \\cfg_if! { if #[cfg(all())] { macro_rules! emit { () => { struct Hidden; } } } }
        \\mod h;
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "src/change.rs", .data = "macro_rules! emit { () => { struct Late; } }" });
    inline for (.{ "z", "y", "b", "a", "private/h" }) |name| {
        try tmp.dir.writeFile(io, .{ .sub_path = "src/" ++ name ++ ".rs", .data =
            \\cfg_if! { if #[cfg(any())] { struct Disabled; } else { emit!{} } }
            \\struct Tail;
        });
    }
    const path = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(path);
    var serial = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .jobs = 1 });
    defer serial.deinit(gpa);
    var parallel = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .jobs = 4 });
    defer parallel.deinit(gpa);
    try testing.expectEqual(9, serial.files.len);
    try testing.expectEqual(serial.files.len, parallel.files.len);
    try testing.expectEqual(0, serial.totalParseErrors());
    try testing.expectEqual(0, parallel.totalParseErrors());
    var checked: usize = 0;
    for (0..serial.files.len) |i| {
        const row = serial.files.get(i);
        const other = parallel.files.get(i);
        const file = serial.interner.get(row.path);
        try testing.expectEqualStrings(file, parallel.interner.get(other.path));
        try testing.expectEqualStrings(row.src, other.src);
        try testing.expectEqualSlices(u32, row.ast.rootItems(), other.ast.rootItems());
        const name = std.fs.path.basename(file);
        if (name.len != "a.rs".len) continue;
        const expected: []const u8 = switch (name[0]) {
            'z', 'y' => "Early",
            'b', 'a' => "Late",
            'h' => "Hidden",
            else => return error.UnexpectedFile,
        };
        const roots = row.ast.rootItems();
        try testing.expectEqual(2, roots.len);
        for (roots, [_][]const u8{ expected, "Tail" }) |node, ident| {
            try testing.expectEqual(parser.NodeTag.item_struct, row.ast.nodes.items(.tag)[node]);
            try testing.expectEqualStrings(ident, row.lexed.slice(row.src, row.ast.nodes.items(.main_tok)[node] + 1));
        }
        checked += 1;
    }
    try testing.expectEqual(5, checked);
}
