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
const math = std.math;

pub const State = struct {
    assemblies: []h.Asm = &.{},
    formats: []h.Format = &.{},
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
        const count = math.cast(u32, offset.fields.len) orelse return error.BodyTooLarge;
        const start = try mod.reserve(@TypeOf(offset.fields[0]), b.a, &b.field_names, count);
        @memcpy(b.field_names.items[start..], offset.fields);
        return .{ .offset_of = .{ .ty = try b.tyNode(offset.ty.node), .fields = .{ .start = start, .len = count } } };
    }
    const name: ids.Span = .{ .buffer = b.buffer, .token = @backingInt(x.name) };
    if (state.diagnostics.direct_constants.contains(name)) return direct(b);
    const input = state.inputs.get(name) orelse return error.BuiltinExpression;
    const out = b.names.output(place) orelse return error.BuiltinOperands;
    b.buffer = out.buffer;
    const tree = b.tree();
    if (tree.tag(out.node) != .expr_tuple) return error.BuiltinOperands;
    const nodes = tree.list(tree.as(.expr_tuple, out.node).elems);
    var args = Operands(@TypeOf(b)){ .b = b, .nodes = nodes };
    switch (input) {
        .assembly => |s| {
            if (s.ranges.len != nodes.len) return error.BuiltinOperands;
            args.ranges = s.ranges;
            const value = try s.lower(h.Path, b.a, &args);
            if (args.index != nodes.len) return error.BuiltinOperands;
            return .{ .asm_ = try alloc(h.Asm, b.a, &b.builtins.assemblies, value) };
        },
        .format => |f| {
            if (b.operands == null) b.operands = out;
            if (f.args.len != nodes.len) return error.BuiltinOperands;
            args.uses = try f.uses(b.a);
            args.folds = try b.a.alloc(Fold, nodes.len);
            const lowered = f.lower(b.a, &args) catch |err| switch (err) {
                error.Overflow => return error.BodyTooLarge,
                else => |e| return e,
            };
            const value = try folded(b, lowered, args.folds);
            return .{ .format = try alloc(h.Format, b.a, &b.builtins.formats, value) };
        },
    }
}

/// `gca!(N)` is a constant and no expression, so `gca!(N) + 1` is an error. Only names know where it is right, and
/// record the parameter on the constant that is nothing else.
fn direct(b: anytype) Error!h.Node {
    const whole = b.names.path(b.names.row(b.root).place) orelse return error.BuiltinExpression;
    const param = whole.constParameter(b.names) orelse return error.BuiltinExpression;
    return .{ .path = try b.resolvedPath(.{ .def = param }) };
}

/// What the text of a format takes from an operand. The rules are rustc's: a program sees them through
/// `Arguments::as_str` and the payload of a panic.
const Fold = union(enum) {
    none,
    text: struct { symbol: ids.Symbol, gone: bool },
    nested: *const h.Format,
};

fn truncate(b: anytype, len: usize) void {
    b.exprs.shrinkRetainingCapacity(len);
    b.origins.shrinkRetainingCapacity(len);
}

const Ints = struct {
    const @"i8" = i8;
    const @"i16" = i16;
    const @"i32" = i32;
    const @"i64" = i64;
    const @"i128" = i128;
    const @"u8" = u8;
    const @"u16" = u16;
    const @"u32" = u32;
    const @"u64" = u64;
    const @"u128" = u128;
};

/// The text of a string or of an integer that its type can hold.
fn shown(b: anytype, lit: h.Lit) Error!?ids.Symbol {
    switch (lit) {
        .str => |s| return s,
        .int => |n| {
            if (n.width != null) return null;
            const max: u128 = switch (n.suffix orelse .i32) {
                inline .i8, .i16, .i32, .i64, .i128, .u8, .u16, .u32, .u64, .u128 => |p| math.maxInt(@field(
                    Ints,
                    @tagName(p),
                )),
                .isize => math.maxInt(i64),
                .usize => math.maxInt(u64),
                .f16, .f32, .f64, .f128, .bool, .char, .str, .never => return null,
            };
            if (n.value > max) return null;
            return try b.symbols.intern(try std.fmt.allocPrint(b.a, "{d}", .{n.value}));
        },
        .float, .bool, .char, .byte, .byte_str, .c_str => return null,
    }
}

fn folded(b: anytype, f: h.Format, folds: []const Fold) Error!h.Format {
    for (folds) |x| {
        if (x != .none) break;
    } else return f;
    const Piece = std.meta.Elem(@FieldType(h.Format, "pieces"));
    var args: std.ArrayList(ids.Expr) = .empty;
    var pieces: std.ArrayList(Piece) = .empty;
    var text: std.ArrayList(u8) = .empty;
    const places = try b.a.alloc(u32, folds.len);
    for (places, folds, f.args) |*place, x, arg| {
        place.* = math.cast(u32, args.items.len) orelse return error.BodyTooLarge;
        switch (x) {
            .none => try args.append(b.a, arg),
            .text => |x_| if (!x_.gone) try args.append(b.a, arg),
            .nested => |n| try args.appendSlice(b.a, n.args),
        }
    }
    const display = try b.symbols.intern("new_display");
    for (f.pieces) |piece| switch (piece) {
        .text => |s| try text.appendSlice(b.a, b.symbols.get(s)),
        .arg => |arg| {
            switch (folds[arg.index]) {
                .text => |lit_text| if (arg.constructor == display and std.meta.eql(arg.options, .{})) {
                    try text.appendSlice(b.a, b.symbols.get(lit_text.symbol));
                    continue;
                },
                .nested => |n| {
                    for (n.pieces) |inner| switch (inner) {
                        .text => |s| try text.appendSlice(b.a, b.symbols.get(s)),
                        .arg => |x| {
                            try pieces.append(b.a, .{ .text = try b.symbols.intern(text.items) });
                            text.clearRetainingCapacity();
                            const base = places[arg.index];
                            var moved = x;
                            moved.index += base;
                            for ([_]*h.Format.Amount{ &moved.options.width, &moved.options.precision }) |c| {
                                if (c.* == .arg) c.arg += base;
                            }
                            try pieces.append(b.a, .{ .arg = moved });
                        },
                    };
                    continue;
                },
                .none => {},
            }
            try pieces.append(b.a, .{ .text = try b.symbols.intern(text.items) });
            text.clearRetainingCapacity();
            var moved = arg;
            moved.index = places[arg.index];
            for ([_]*h.Format.Amount{ &moved.options.width, &moved.options.precision }) |c| {
                if (c.* == .arg) c.arg = places[c.arg];
            }
            try pieces.append(b.a, .{ .arg = moved });
        },
    };
    try pieces.append(b.a, .{ .text = try b.symbols.intern(text.items) });
    return .{ .args = args.items, .pieces = pieces.items, .written = f.written };
}

fn Operands(comptime B: type) type {
    return struct {
        const Self = @This();
        b: B,
        nodes: []const I,
        ranges: []const assembly.Range = &.{},
        index: usize = 0,
        uses: []const format.Input.Use = &.{},
        folds: []Fold = &.{},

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
                    const kind = b.names.column(p.res.def, .kind);
                    if (kind == .const_ or kind == .param_const) return p.res.def;
                }
            }
            const d = b.child(node) catch |err| switch (err) {
                error.MissingDefinition => return error.AssemblyConstant,
                else => return err,
            };
            if (b.names.column(d, .kind) != .anon_const) return error.AssemblyConstant;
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
            const b = self.b;
            const start = b.exprs.items.len;
            const e = try b.expr(self.nodes[index]);
            self.folds[index] = .none;
            var at = @backingInt(e);
            while (b.exprs.items[at] == .borrow and !b.exprs.items[at].borrow.raw) {
                at = @backingInt(b.exprs.items[at].borrow.value);
            }
            const use = self.uses[index];
            // The nodes from `at` on are the operand and its borrows only. Every node of a body has a type, so
            // those that are folded away must go.
            switch (b.exprs.items[at]) {
                .lit => |lit| {
                    const text = try shown(b, lit) orelse return e;
                    const gone = use.plain == use.placeholders and use.counts == 0;
                    self.folds[index] = .{ .text = .{ .symbol = text, .gone = gone } };
                    if (gone) truncate(b, start);
                },
                .format => |nested| if (use.placeholders == 1 and use.shown == 1 and use.counts == 0) {
                    self.folds[index] = .{ .nested = nested };
                    truncate(b, at);
                },
                else => {},
            }
            return e;
        }

        pub fn formatConstructor(self: *Self, style: format.Style) Error!ids.Symbol {
            return switch (style) {
                inline else => |v| self.b.symbols.intern("new_" ++ @tagName(v)),
            };
        }
    };
}
