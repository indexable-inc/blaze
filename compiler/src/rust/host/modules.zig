//! Module identity follows unit edges, never a registry name or repository layout.
//! Every supplied digest covers an immutable snapshot, including generated files.
const std = @import("std");
const Unit = @import("../package/units.zig").Unit;
const S = []const u8;
const A = std.mem.Allocator;
const Digest = [32]u8;
const Hash = std.crypto.hash.Blake3;
const add = @import("cache.zig").add;
const finish = @import("cache.zig").finish;

pub const Inputs = struct {
    sources: Digest,
    compiler: Digest,
    // Ordered directives, generated tree and all probe answers.
    script_result: ?Digest = null,
};

pub fn module(unit: Unit, inputs: Inputs, earlier: []const Digest) !Digest {
    var h = Hash.init(.{});
    add(&h, "host-module-v1");
    add(&h, &inputs.compiler);
    add(&h, &inputs.sources);
    for ([_]S{ unit.package.dir, unit.package.name, unit.package.version, unit.root, unit.crate_name, @tagName(unit.target.kind), unit.edition.name() }) |v| add(&h, v);
    h.update(&.{ @intFromBool(unit.host), @intFromBool(unit.harness) });
    for (unit.cfgs) |v| {
        h.update("c");
        add(&h, v);
    }
    for (unit.features) |v| {
        h.update("f");
        add(&h, v);
    }
    for (unit.env) |v| {
        h.update("e");
        add(&h, v.name);
        add(&h, v.value);
    }
    for (unit.dependencies) |dep| {
        if (dep.unit >= earlier.len) return error.InvalidBuildOrder;
        h.update("d");
        add(&h, dep.extern_name);
        add(&h, &earlier[dep.unit]);
    }
    if (unit.build_script) |index| {
        if (index >= earlier.len) return error.InvalidBuildOrder;
        const result = inputs.script_result orelse return error.MissingBuildScriptOutput;
        h.update("s");
        add(&h, &earlier[index]);
        add(&h, &result);
    } else if (inputs.script_result != null) return error.UnexpectedBuildScriptOutput;
    return finish(&h);
}

pub const Expansion = struct {
    module_id: Digest,
    caller: Digest,
    // Covers declared read grants, environment and span table with hygiene.
    context: Digest,
    name: S,
    kind: enum { derive, attribute, bang },
    tokens: S,
    attr: ?S = null,

    pub fn key(self: Expansion) !Digest {
        if ((self.kind == .attribute) != (self.attr != null)) return error.InvalidMacroArity;
        var h = Hash.init(.{});
        for ([_]S{ &self.module_id, &self.caller, &self.context, self.name, @tagName(self.kind), self.tokens }) |v| add(&h, v);
        if (self.attr) |attr| add(&h, attr);
        return finish(&h);
    }
};

pub const Expansions = struct {
    arena: A,
    frames: std.AutoHashMapUnmanaged(Digest, S) = .empty,
    pub fn get(self: *const Expansions, call: Expansion) !?S {
        return self.frames.get(try call.key());
    }
    /// Publish a complete validated response, diagnostics included.
    pub fn put(self: *Expansions, call: Expansion, frame: S) !void {
        const key = try call.key();
        if (self.frames.get(key)) |old| {
            if (!std.mem.eql(u8, old, frame)) return error.InconsistentMacroResult;
            return;
        }
        try self.frames.put(self.arena, key, try self.arena.dupe(u8, frame));
    }
};

fn digest(text: S) Digest {
    var h = Hash.init(.{});
    add(&h, text);
    return finish(&h);
}

test "rust.host 3377 3399 4500 nested host modules follow source and script edits" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var cache = Expansions{ .arena = arena.allocator() };
    const cases = [_]struct { dir: S, src: S, edited: S, kind: @FieldType(@import("../package/model.zig").Target, "kind"), script: bool }{
        .{ .dir = "/checkout/nested/macros", .src = "pub fn emit() {}", .edited = "pub fn other() {}", .kind = .proc_macro, .script = false },
        .{ .dir = "/workspace/helper", .src = "pub fn value()->u8 {1}", .edited = "pub fn value()->u8 {2}", .kind = .lib, .script = false },
        .{ .dir = "/checkout/derive", .src = "fn main(){println!(\"cargo::rustc-cfg=one\")}", .edited = "fn main(){println!(\"cargo::rustc-cfg=two\")}", .kind = .build, .script = true },
    };
    for (cases) |case| {
        const helper = Unit{ .package = .{ .dir = case.dir, .name = "nested", .version = "1.0.0" }, .target = .{ .kind = case.kind, .name = "nested", .path = "entry.rs" }, .root = "entry.rs", .crate_name = "nested", .edition = .rust2021, .features = &.{}, .cfgs = &.{}, .env = &.{}, .run_env = &.{}, .dependencies = &.{}, .build_script = null, .host = true, .harness = false };
        var owner = helper;
        owner.target.kind = if (case.script) .proc_macro else .build;
        if (case.script) owner.build_script = 0 else owner.dependencies = &.{.{ .extern_name = "helper", .unit = 0 }};
        const compiler = digest("toolchain");
        for ([_]S{ case.src, case.edited }, 0..) |source, i| {
            const id = try module(helper, .{ .sources = digest(source), .compiler = compiler }, &.{});
            const inputs = Inputs{ .sources = digest("pub struct Generated;"), .compiler = compiler, .script_result = if (case.script) digest(source) else null };
            const parent = try module(owner, inputs, &.{id});
            const call = Expansion{ .module_id = parent, .caller = digest("/app"), .context = digest("ctx"), .name = "generate", .kind = .derive, .tokens = "struct Item;" };
            try t.expect(try cache.get(call) == null);
            if (i == 0) {
                try cache.put(call, "pub struct Generated;");
                try t.expectEqualStrings("pub struct Generated;", (try cache.get(call)).?);
            }
        }
    }
}
