const std = @import("std");
const ids = @import("../../ids.zig");
const format = @import("../../names/format.zig");
const assembly = @import("../../names/builtin/asm.zig");
const t = @import("../../syntax/tree.zig");
const h = @import("../hir.zig");
const mod = @import("mod.zig");
const Error = mod.Error;
const I = t.Index;
const A = std.mem.Allocator;

pub const State = struct {
    assemblies: []h.Asm = &.{},
    formats: []h.Format = &.{},
    traits: ?*Traits = null,
};

fn alloc(comptime T: type, a: A, pool: *[]T, data: T) Error!*const T {
    if (pool.len == 0) pool.* = try a.alloc(T, 4);
    const value = &pool.*[0];
    pool.* = pool.*[1..];
    value.* = data;
    return value;
}

pub fn lower(b: anytype, i: I, x: @FieldType(t.Node, "expr_builtin")) Error!h.Node {
    if (comptime !@hasField(@TypeOf(b.names.*), "builtins")) return error.BuiltinExpression;
    const place = b.placeOf(i);
    const state = &b.names.builtins;
    const saved = b.buffer;
    defer b.buffer = saved;
    if (state.offsets.get(place)) |offset| {
        b.buffer = offset.ty.buffer;
        const count = std.math.cast(u32, offset.fields.len) orelse return error.BodyTooLarge;
        const start = try mod.reserve(u32, b.a, &b.words, count);
        for (offset.fields, start..) |name, j| b.words.items[j] = @backingInt(name);
        return .{ .offset_of = .{ .ty = try b.tyNode(offset.ty.node), .fields = .{ .start = start, .len = count } } };
    }
    const input = state.inputs.get(.{ .buffer = b.buffer, .token = @backingInt(x.name) }) orelse return error.BuiltinExpression;
    const out = b.names.output(place) orelse return error.BuiltinOperands;
    b.buffer = out.buffer;
    const tree = b.tree();
    if (tree.tag(out.node) != .expr_tuple) return error.BuiltinOperands;
    const nodes = tree.list(tree.as(.expr_tuple, out.node).elems);
    var args = Operands(@TypeOf(b)){ .b = b, .nodes = nodes };
    switch (input) {
        .assembly => |s| {
            if (s.kind != .inline_) return error.StaticAssembly;
            if (s.ranges.len != nodes.len) return error.BuiltinOperands;
            args.ranges = s.ranges;
            const value = try s.lower(b.a, &args);
            if (args.index != nodes.len) return error.BuiltinOperands;
            return .{ .asm_ = try alloc(h.Asm, b.a, &b.builtins.assemblies, value) };
        },
        .format => |f| {
            if (f.args.len != nodes.len) return error.BuiltinOperands;
            const value = f.lower(b.a, &args) catch |err| switch (err) {
                error.Overflow => return error.BodyTooLarge,
                else => |e| return e,
            };
            return .{ .format = try alloc(h.Format, b.a, &b.builtins.formats, value) };
        },
    }
}

fn Operands(comptime B: type) type {
    return struct {
        const Self = @This();
        b: B,
        nodes: []const I,
        ranges: []const assembly.Range = &.{},
        index: usize = 0,

        // Ranges point into the original tokens. Names resolved a second buffer
        // with exactly one tuple element per range, preserving hygiene.
        fn next(self: *Self, range: assembly.Range) Error!I {
            if (self.index >= self.ranges.len) return error.BuiltinOperands;
            const actual = self.ranges[self.index];
            if (range.start != actual.start or range.end != actual.end) return error.BuiltinOperands;
            defer self.index += 1;
            return self.nodes[self.index];
        }
        pub fn expr(self: *Self, range: assembly.Range) Error!h.Expr {
            return self.b.expr(try self.next(range));
        }
        pub fn constant(self: *Self, range: assembly.Range) Error!ids.Def {
            const b = self.b;
            const node = try self.next(range);
            if (b.tree().tag(node) == .expr_path) {
                const tree = b.tree();
                const i = tree.as(.expr_path, node).path;
                const path = tree.as(.path, i);
                if (path.qself != .none) return error.AssemblyConstant;
                for (tree.list(path.segments)) |seg| {
                    if (tree.as(.segment, seg).args != .none) return error.AssemblyConstant;
                }
                const p = try b.lookup(i);
                if (p.res == .def and p.unresolved == 0) {
                    const kind = b.names.row(p.res.def).kind;
                    if (kind == .const_ or kind == .param_const) return p.res.def;
                }
            }
            const d = b.child(node) catch |err| switch (err) {
                error.MissingDefinition => return error.AssemblyConstant,
                else => return err,
            };
            if (b.names.row(d).kind != .anon_const) return error.AssemblyConstant;
            return d;
        }
        pub fn symbol(self: *Self, range: assembly.Range) Error!*const h.Path {
            const b = self.b;
            const node = try self.next(range);
            if (b.tree().tag(node) != .expr_path) return error.AssemblySymbol;
            const path = b.tree().as(.expr_path, node).path;
            return b.path(path, try b.lookup(path));
        }
        pub fn expression(self: *Self, index: u32, _: format.Arg) Error!h.Expr {
            if (index >= self.nodes.len) return error.BuiltinOperands;
            return self.b.expr(self.nodes[index]);
        }
        pub fn formatTrait(self: *Self, style: format.Style) Error!ids.Def {
            const b = self.b;
            if (b.builtins.traits == null) {
                const traits = try b.a.create(Traits);
                traits.* = .{};
                traits.add(b.names);
                for (b.names.options.libraries) |lib| traits.add(lib);
                b.builtins.traits = traits;
            }
            return b.builtins.traits.?.get(style);
        }
    };
}

const Traits = struct {
    const styles = std.meta.fieldNames(format.Style);
    const Entry = union(enum) { missing, duplicate, found: ids.Def };
    entries: [styles.len]Entry = @splat(.missing),

    // Diagnostic keys are PascalCase spellings of styles. A style without
    // such metadata has no unambiguous trait identity in the input.
    fn key(comptime style: []const u8) []const u8 {
        comptime var name: []const u8 = "";
        comptime var upper = true;
        inline for (style) |ch| {
            if (ch == '_') {
                upper = true;
            } else {
                name = name ++ &[_]u8{if (upper) std.ascii.toUpper(ch) else ch};
                upper = false;
            }
        }
        return name;
    }

    fn add(self: *Traits, names: anytype) void {
        for (names.diagnosticItems()) |item| {
            if (names.row(item.def).kind != .trait) continue;
            const diagnostic = names.text(item.name);
            inline for (styles, 0..) |style, i| {
                if (std.mem.eql(u8, diagnostic, comptime key(style))) {
                    const entry = &self.entries[i];
                    switch (entry.*) {
                        .missing => entry.* = .{ .found = item.def },
                        .duplicate => {},
                        .found => |d| if (d.raw() != item.def.raw()) {
                            entry.* = .duplicate;
                        },
                    }
                }
            }
        }
    }
    fn get(self: *const Traits, style: format.Style) Error!ids.Def {
        return switch (self.entries[@backingInt(style)]) {
            .missing => error.MissingFormatTrait,
            .duplicate => error.AmbiguousFormatTrait,
            .found => |d| d,
        };
    }
};

fn fixture(a: A, comptime source: []const u8) !h.Body {
    return inspect(a, source, null);
}

fn inspect(a: A, comptime source: []const u8, comptime verify: anytype) !h.Body {
    const Fixture = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return source;
        }
    };
    const Symbols = @import("../../symbols.zig").Symbols;
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    const names = try @import("../../names/crate.zig").build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "expanded.rs",
        .read = Fixture.read,
        .edition = .rust2024,
    });
    for (names.faults()) |fault| std.debug.print("{s} {s}\n", .{ @tagName(fault.code), fault.text });
    try std.testing.expectEqual(0, names.faults().len);
    for (names.children(names.table.root)) |d| {
        const row = names.row(d);
        if (row.kind == .fn_ and std.mem.eql(u8, names.text(row.name), "example")) {
            const body = try mod.lower(a, &names, d, symbols);
            if (comptime @TypeOf(verify) != @TypeOf(null)) try verify(a, &names, &body);
            return body;
        }
    }
    return error.MissingTestDefinition;
}

fn tail(body: h.Body) h.Node {
    const block = body.exprs[@backingInt(body.value)].block;
    return body.exprs[@backingInt(block.tail.unwrap().?)];
}

test "rust.body resolved assembly aliases, split outputs and local operands" {
    const testing = std.testing;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const declaration =
        \\#[rustc_builtin_macro(asm)] macro_rules! emit {()=>{}}
        \\fn marker(){}
        \\const N:u32 = 3;
        \\
    ;
    const body = try fixture(a, declaration ++
        \\fn example(mut x:u32,mut y:u32) {
        \\    emit!("{0:e} {1} {2} {3} {4} {5}",
        \\        in(reg) x, inlateout(reg) x => y, inout(reg) x,
        \\        sym marker, const N, lateout(reg) _, options(nostack))
        \\}
    );
    const result = tail(body).asm_;
    try testing.expect(result.options.nostack);
    try testing.expectEqual('e', result.template[0].operand.modifier.?);
    try testing.expectEqual(6, result.operands.len);
    const input = result.operands[0].in.value;
    const split = result.operands[1].in_out;
    try testing.expect(split.late);
    try testing.expectEqual(body.exprs[@backingInt(input)].local, body.exprs[@backingInt(split.value)].local);
    try testing.expect(body.exprs[@backingInt(split.place.unwrap().?)].local != body.exprs[@backingInt(input)].local);
    const tied = result.operands[2].in_out;
    try testing.expectEqual(tied.value, tied.place.unwrap().?);
    try testing.expect(result.operands[3].sym.base.res == .def);
    try testing.expect(result.operands[4] == .const_);
    try testing.expect(result.operands[5].out.place == .none);
    _ = try inspect(a, declaration ++
        \\fn example(mut x:u32,y:u32) {
        \\    unsafe { emit!("{} {}", in(reg) y, inout(reg) x, options(nostack)); }
        \\}
    , typed);
    const branch = try fixture(a, declaration ++
        \\fn example() { emit!("{}",label {loop {}},options(noreturn)) }
    );
    const target = tail(branch).asm_.operands[0].label;
    try testing.expect(branch.exprs[@backingInt(target)] == .block);
    const literal = try fixture(a, declaration ++
        \\fn example() { emit!("{}",const 7) }
    );
    try testing.expect(tail(literal).asm_.operands[0].const_.raw() != result.operands[4].const_.raw());
}

test "rust.body formatting operands retain captures, counts and diagnostic trait identity" {
    const testing = std.testing;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const declaration =
        \\#[rustc_builtin_macro(format_args)] macro_rules! render {()=>{}}
        \\
    ;
    const diagnostics = comptime "#[rustc_diagnostic_item=\"" ++ Traits.key("display") ++ "\"] trait First {}\n" ++
        "#[rustc_diagnostic_item=\"" ++ Traits.key("debug") ++ "\"] trait Second {}\n";
    const body = try fixture(a, declaration ++ diagnostics ++
        \\fn example(n:usize, v:u32) {
        \\    render!("{v:n$} {0:x?} {v}", n+1)
        \\}
    );
    const result = tail(body).format;
    try testing.expectEqual(3, result.args.len);
    try testing.expectEqual(7, result.pieces.len);
    const display = result.pieces[1].arg;
    const debug = result.pieces[3].arg;
    const repeat = result.pieces[5].arg;
    try testing.expectEqual(display.index, repeat.index);
    try testing.expectEqual(display.trait.raw(), repeat.trait.raw());
    try testing.expect(display.trait.raw() != debug.trait.raw());
    try testing.expect(debug.options.debug_hex == .lower);
    try testing.expectEqual(0, debug.index);
    const width = result.args[display.options.width.arg];
    try testing.expect(body.exprs[@backingInt(width)].local != body.exprs[@backingInt(result.args[display.index])].local);
    try testing.expect(body.exprs[@backingInt(result.args[debug.index])] == .binary);
    _ = try inspect(a, declaration ++ diagnostics ++
        \\#[lang="format_arguments"] struct Packet<'a>(&'a u8);
        \\impl First for u32 {}
        \\impl Second for u32 {}
        \\fn example(n:usize, v:u32) { render!("{v:n$} {0:?} {v}", v); }
    , typed);
    const empty = try fixture(a, declaration ++
        \\fn example() { render!("literal") }
    );
    try testing.expectEqual(0, tail(empty).format.args.len);
    try testing.expectError(error.MissingFormatTrait, fixture(a, declaration ++
        \\fn example() { render!("{}",0) }
    ));
    const offset = try inspect(a,
        \\struct R { f: (u8,u8) }
        \\fn example() -> usize { builtin # offset_of(R, f.1) }
    , typed);
    const value = tail(offset).offset_of;
    try testing.expectEqual(2, offset.list(value.fields).len);
    try testing.expectEqual(1, offset.ty_nodes.len);
}

fn typed(a: A, names: *const @import("../../names/crate.zig").Crate, body: *const h.Body) !void {
    const ty = @import("../../types/ty.zig");
    const rust = @import("../../mod.zig");
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    var db = try rust.items.Database(rust.names.Crate).init(a, names.symbols, ts.global, &.{names}, &.{names.rows.len}, 1);
    var q = db.worker(a, 0);
    try q.buildIndex();
    const result = try @import("../check/mod.zig").check(a, ts, &q, body, .rust2024);
    for (result.faults) |fault| std.debug.print("builtin fault {s}\n", .{@tagName(fault.code)});
    try std.testing.expectEqual(0, result.faults.len);
    try std.testing.expectEqual(body.exprs.len, result.expr_ty.len);
    for (result.expr_ty) |v| try std.testing.expect(v != ty.Term.err and !ts.flags(v).has_region);
}
