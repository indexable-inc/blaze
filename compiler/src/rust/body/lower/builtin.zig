//! The operand tuple belongs to names. Consume its elements in source order,
//! preserving the enclosing body's locals without creating a HIR tuple.
const std = @import("std");
const h = @import("../hir.zig");
const t = @import("../../syntax/tree.zig");
const ids = @import("../../ids.zig");
const names = @import("../../names/crate.zig");
const Place = @import("../../names/defs.zig").Place;
const format = @import("../../names/format.zig");
const assembly = @import("../../names/builtin/asm.zig");
const main = @import("mod.zig");

pub const Error = error{
    MissingBuiltinOperands,
    BuiltinOperandMismatch,
    MissingFormatTrait,
    AmbiguousFormatTrait,
    MissingAssemblyConstant,
    InvalidAssemblySymbol,
};

pub fn lower(b: anytype, i: t.Index, name: t.Token, comptime expressionFn: anytype, comptime pathFn: anytype, comptime typeFn: anytype) main.Error!h.Node {
    if (comptime !@hasField(@TypeOf(b.names.*), "builtins")) return error.BuiltinExpression;
    const c: *const names.Crate = b.names;
    const at: Place = .{ .buffer = b.buffer, .node = i };
    defer b.buffer = at.buffer;
    if (c.builtins.offsets.get(at)) |offset| {
        const start = std.math.cast(u32, b.words.items.len) orelse return error.BodyTooLarge;
        if (offset.fields.len > std.math.maxInt(u32) - start) return error.BodyTooLarge;
        try b.words.ensureUnusedCapacity(b.a, offset.fields.len);
        for (offset.fields) |field| b.words.appendAssumeCapacity(@backingInt(field));
        b.buffer = offset.ty.buffer;
        return .{ .offset_of = .{ .ty = try typeFn(b, offset.ty.node), .fields = .{ .start = start, .len = @intCast(offset.fields.len) } } };
    }
    const input = c.builtins.inputs.get(.{ .buffer = b.buffer, .token = @backingInt(name) }) orelse return error.BuiltinExpression;
    const operands = c.output(at) orelse return error.MissingBuiltinOperands;
    b.buffer = operands.buffer;
    const tr = c.ast(operands.buffer);
    if (operands.node == .none or tr.tag(operands.node) != .expr_tuple) return error.BuiltinOperandMismatch;
    const elems = tr.list(tr.as(.expr_tuple, operands.node).elems);
    var cb: Callbacks(@TypeOf(b), expressionFn, pathFn) = .{ .builder = b, .elems = elems };
    switch (input) {
        .format => |f| {
            if (elems.len != f.args.len) return error.BuiltinOperandMismatch;
            const result = try b.a.create(h.Format);
            result.* = f.lower(b.a, &cb) catch |err| switch (err) {
                error.Overflow => return error.BodyTooLarge,
                else => |e| return e,
            };
            return .{ .format = result };
        },
        .assembly => |s| {
            if (elems.len != s.ranges.len) return error.BuiltinOperandMismatch;
            cb.ranges = s.ranges;
            const result = try b.a.create(h.Asm);
            result.* = try s.lower(b.a, &cb);
            if (cb.next != elems.len) return error.BuiltinOperandMismatch;
            return .{ .asm_ = result };
        },
    }
}

fn Callbacks(comptime B: type, comptime expressionFn: anytype, comptime pathFn: anytype) type {
    return struct {
        const Self = @This();
        builder: B,
        elems: []const t.Index,
        ranges: []const assembly.Range = &.{},
        next: usize = 0,
        traits: [std.meta.fieldNames(format.Style).len]ids.Def = @splat(ids.Def.none),

        pub fn expression(self: *Self, index: u32, _: format.Arg) main.Error!h.Expr {
            if (index >= self.elems.len) return error.BuiltinOperandMismatch;
            return expressionFn(self.builder, self.elems[index]);
        }
        pub fn formatTrait(self: *Self, style: format.Style) main.Error!ids.Def {
            const slot = &self.traits[@backingInt(style)];
            if (slot.* == ids.Def.none) slot.* = try traitFor(self.builder.names, style);
            return slot.*;
        }
        fn operand(self: *Self, r: assembly.Range) main.Error!t.Index {
            if (self.next >= self.ranges.len or !std.meta.eql(r, self.ranges[self.next])) return error.BuiltinOperandMismatch;
            defer self.next += 1;
            return self.elems[self.next];
        }
        pub fn expr(self: *Self, r: assembly.Range) main.Error!h.Expr {
            return expressionFn(self.builder, try self.operand(r));
        }
        pub fn constant(self: *Self, r: assembly.Range) main.Error!ids.Def {
            const n = try self.operand(r);
            const b = self.builder;
            const d = b.names.owners.get(.{ .buffer = b.buffer, .node = n }) orelse return error.MissingAssemblyConstant;
            if (b.names.row(d).kind != .anon_const) return error.MissingAssemblyConstant;
            return d;
        }
        pub fn symbol(self: *Self, r: assembly.Range) main.Error!*const h.Path {
            const n = try self.operand(r);
            const b = self.builder;
            const tr = b.names.ast(b.buffer);
            if (tr.tag(n) != .expr_path) return error.InvalidAssemblySymbol;
            const node = try pathFn(b, tr.as(.expr_path, n).path);
            if (node != .path) return error.InvalidAssemblySymbol;
            return node.path;
        }
    };
}

fn diagnostic(c: *const names.Crate, key: []const u8, found: *?ids.Def) Error!void {
    for (c.diagnosticItems()) |item| {
        if (!std.mem.eql(u8, c.text(item.name), key) or c.row(item.def).kind != .trait) continue;
        if (found.*) |prev| if (prev != item.def) return error.AmbiguousFormatTrait;
        found.* = item.def;
    }
}

fn resolved(c: *const names.Crate, buf: ids.Buffer, node: t.Index) ?ids.Def {
    const r = c.path(.{ .buffer = buf, .node = node }) orelse return null;
    return if (r.unresolved == 0 and r.res == .def) r.res.def else null;
}

// Numeric traits have no diagnostic items. Their identities are the bounds
// of the language item's inherent new_<style> constructors.
fn numeric(c: *const names.Crate, style: format.Style, found: *?ids.Def) Error!void {
    if (c.builtins.format_methods.items.len == 0) return;
    const argument = for (c.langItems()) |item| {
        if (std.mem.eql(u8, c.text(item.name), "format_argument")) break item.def;
    } else return;
    for (c.builtins.format_methods.items) |method| {
        const row = c.row(method);
        if (!std.mem.eql(u8, c.text(row.name)[4..], @tagName(style))) continue;
        const parent = c.row(row.parent).place;
        const tree = c.ast(parent.buffer);
        const impl = tree.as(.item_impl, parent.node);
        if (impl.trait != .none or tree.tag(impl.self) != .ty_path) continue;
        const target = resolved(c, parent.buffer, tree.as(.ty_path, impl.self).path) orelse continue;
        if (target != argument) continue;
        const buf = row.place.buffer;
        const tr = c.ast(buf);
        const g = tr.as(.item_fn, row.place.node).generics;
        if (g == .none) return error.MissingFormatTrait;
        const params = tr.list(tr.as(.generics, g).params);
        if (params.len != 1 or tr.tag(params[0]) != .param_type) return error.MissingFormatTrait;
        const bounds = tr.list(tr.as(.param_type, params[0]).bounds);
        if (bounds.len != 1 or tr.tag(bounds[0]) != .bound_trait) return error.MissingFormatTrait;
        const trait = resolved(c, buf, tr.as(.bound_trait, bounds[0]).path) orelse return error.MissingFormatTrait;
        if (c.row(trait).kind != .trait) return error.MissingFormatTrait;
        if (found.*) |prev| if (prev != trait) return error.AmbiguousFormatTrait;
        found.* = trait;
    }
}

fn traitFor(c: *const names.Crate, style: format.Style) Error!ids.Def {
    const key: ?[]const u8 = switch (style) {
        .display => "Display",
        .debug, .lower_hex_debug, .upper_hex_debug => "Debug",
        .pointer => "Pointer",
        .binary, .octal, .lower_hex, .upper_hex, .lower_exp, .upper_exp => null,
    };
    var found: ?ids.Def = null;
    if (key) |k| try diagnostic(c, k, &found) else try numeric(c, style, &found);
    for (c.options.libraries) |lib| {
        if (!c.foreign.contains(lib.options.id)) continue;
        if (key) |k| try diagnostic(lib, k, &found) else try numeric(lib, style, &found);
    }
    return found orelse error.MissingFormatTrait;
}

test "rust.builtin lower consumes captures, repeated formatting, split assembly and offset types" {
    const fixture = struct {
        fn read(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
            return
            \\#[rustc_diagnostic_item="Display"] trait Show {}
            \\#[rustc_diagnostic_item="Debug"] trait Inspect {}
            \\#[rustc_builtin_macro(format_args)] pub macro render($t:tt){}
            \\#[rustc_builtin_macro(asm)] pub macro machine($t:tt){}
            \\#[rustc_builtin_macro(global_asm)] pub macro module_code($t:tt){}
            \\module_code!("{0} {1}",sym target,const 42);
            \\#[lang="format_argument"] struct Slot;
            \\trait Digits {}
            \\impl Slot {fn new_lower_hex<T:Digits>(x:&T){}}
            \\struct Record(u32);
            \\impl Record {fn new_lower_hex<T:Show>(x:&T){}}
            \\fn target(){}
            \\macro_rules! template { () => {"{0:e} {1} {2}"} }
            \\#[rustc_builtin_macro(file)] pub macro source($t:tt){}
            \\#[rustc_builtin_macro(line)] pub macro row($t:tt){}
            \\#[rustc_builtin_macro(concat)] pub macro combine($t:tt){}
            \\const TEXT:&str=combine!(source!(),":",row!());
            \\pub fn sample(mut v:u32){
            \\ let _=render!("{0} {v:?} {0}",v);
            \\ let _=machine!(template!(),inlateout(reg) v => v, sym target, const 7);
            \\ let _=builtin # offset_of(Record,0);
            \\}
            ;
        }
    };
    const testlib = std.testing;
    var arena = std.heap.ArenaAllocator.init(testlib.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(names.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const c = try names.build(a, .{ .symbols = syms, .id = @fromBackingInt(0), .name = "sample", .file = "src/lib.rs", .read = fixture.read, .edition = .rust2024 });
    for (c.faults()) |f| std.debug.print("{s} {s}\n", .{ @tagName(f.code), f.text });
    try testlib.expectEqual(0, c.faults().len);
    for (c.children(c.table.root)) |d| {
        if (c.row(d).kind != .global_asm) continue;
        const global = try main.lower(a, &c, d, syms);
        const ops = global.exprs[@backingInt(global.value)].asm_.operands;
        try testlib.expect(ops[0].sym.base.res == .def);
        try testlib.expect(c.row(ops[1].const_).kind == .anon_const);
        break;
    } else return error.MissingDefinition;
    const root = c.lookup(c.table.root, .values, try c.intern("sample")) orelse return error.MissingDefinition;
    const body = try main.lower(a, &c, root.def, syms);
    var seen: [3]usize = @splat(0);
    for (body.exprs) |node| switch (node) {
        .format => |f| {
            seen[0] += 1;
            try testlib.expectEqual(2, f.args.len);
            try testlib.expectEqual(7, f.pieces.len);
            try testlib.expectEqual(f.pieces[1].arg.index, f.pieces[5].arg.index);
            try testlib.expect(f.pieces[1].arg.trait != f.pieces[3].arg.trait);
            try testlib.expectEqual(body.exprs[@backingInt(f.args[0])].local, body.exprs[@backingInt(f.args[1])].local);
        },
        .asm_ => |s| {
            seen[1] += 1;
            try testlib.expectEqual(3, s.operands.len);
            try testlib.expect(s.operands[0].in_out.late);
            try testlib.expect(s.operands[0].in_out.place.unwrap().? != s.operands[0].in_out.value);
            try testlib.expect(s.operands[1].sym.base.res == .def);
            try testlib.expect(c.row(s.operands[2].const_).kind == .anon_const);
        },
        .offset_of => |x| {
            seen[2] += 1;
            try testlib.expectEqualSlices(ids.Symbol, &.{try c.intern("0")}, body.list(x.fields));
            const origin = body.ty_nodes[@backingInt(x.ty)];
            try testlib.expect(c.ast(origin.place.buffer).tag(origin.place.node) == .ty_path);
        },
        else => {},
    };
    try testlib.expectEqual([3]usize{ 1, 1, 1 }, seen);
    try testlib.expectEqualStrings("Digits", c.text(c.row(try traitFor(&c, .lower_hex)).name));
    try testlib.expectError(error.MissingFormatTrait, traitFor(&c, .pointer));
}
