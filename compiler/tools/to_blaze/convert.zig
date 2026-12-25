//! Zig syntax trees to Blaze text. Types come from types.zig; whatever cannot be written
//! with the same meaning goes through `gap`, which leaves a `compile_error!` in the output.
const std = @import("std");
const prog = @import("program.zig");
const types = @import("types.zig");
const names = @import("names.zig");
const library = @import("library.zig");
const Counts = @import("census.zig").Counts;
const Ast = prog.Ast;
const Node = Ast.Node;
const File = prog.File;
const A = std.mem.Allocator;
const Ty = types.Ty;
const Scope = types.Scope;
const Inst = types.Inst;
const Decl = types.Decl;
const Func = types.Func;
const Error = A.Error;
const ArrayList = std.ArrayList;
const AutoHashMapUnmanaged = std.AutoHashMapUnmanaged;
const array_hash_map = std.array_hash_map;
const ascii = std.ascii;
const mem = std.mem;
const zig = std.zig;

const compile_error = "compile_error!";
const usize_word = "usize";
const no_type = "type not resolved";
const no_member = "member not resolved";
const undefined_word = "undefined";
const mut_word = "mut ";
const mut_ref = "&mut ";
const static_life = "'static";

/// Rust's binding strength, tightest first.
const Prec = struct {
    const atom = 20;
    const unary = 19;
    const cast = 18;
    const product = 17;
    const sum = 16;
    const shift = 15;
    const bit_and = 14;
    const bit_xor = 13;
    const bit_or = 12;
    const compare = 11;
    const both = 10;
    const either = 9;
    /// `if`, `match`, a block: an operand only in parentheses.
    const block = 5;
    const jump = 1;
};

const X = struct {
    text: []const u8,
    ty: Ty = .unknown,
    prec: u8 = Prec.atom,
    /// A name bound to an untyped number. The output gives it a type of its own, so each use converts it.
    konst: bool = false,
    /// What an untyped number is, where it can be computed: a cast must not cut it.
    value: ?i128 = null,
};

const Loop = struct {
    label: []const u8 = "",
    /// Where `continue` goes when the loop has a step to run: `break 'step`.
    step: []const u8 = "",
    kind: enum { loop, block, @"switch" },
    want: Ty = .unknown,
    /// The peer type of what `break` gave so far.
    given: Ty = .noreturn,
};

pub const Options = struct {
    /// Write what the released compiler accepts, instead of the edition as planned.
    released: bool = false,
};

pub const AnyKind = enum {
    @"one concrete type",
    @"fixed set of methods",
    @"rows or comptime literals",
    @"asks for the type",
    @"a function",
    @"any type, operators only",
    @"no call seen",
    @"caller not resolved",
};

pub const Converter = struct {
    a: A,
    types: *types.Types,
    options: Options,
    gaps: Counts = .{},
    places: ArrayList(u8) = .empty,
    /// Declarations: seen, and without a gap.
    seen: usize = 0,
    whole: usize = 0,
    errors: array_hash_map.String(void) = .empty,
    /// The functions of `library.support` in use.
    support: array_hash_map.String(void) = .empty,
    /// What each `anytype` parameter is given, gathered by earlier passes.
    sites: AutoHashMapUnmanaged(struct { *File, u32 }, ArrayList(Ty)) = .empty,
    /// The pass under way gathers here: what an earlier pass could not type must not stay.
    next: AutoHashMapUnmanaged(struct { *File, u32 }, ArrayList(Ty)) = .empty,
    final: bool = true,

    file: *File = undefined,
    gap_count: usize = 0,
    indent: usize = 0,
    items: ArrayList(u8) = .empty,
    pending: ArrayList(*Inst) = .empty,
    named: AutoHashMapUnmanaged(*Decl, []const u8) = .empty,
    used: AutoHashMapUnmanaged(*File, std.StringHashMapUnmanaged(void)) = .empty,
    loops: ArrayList(Loop) = .empty,
    bounds: array_hash_map.String(void) = .empty,
    ret: Ty = .void,
    here: ?*Inst = null,
    tried: bool = false,
    alloc_name: []const u8 = "",
    /// Bound around the function's body: a field that every allocating call in it uses.
    alloc_around: []const u8 = "",
    needs_heap: bool = false,
    /// How often the bound allocator was handed on.
    hands: usize = 0,
    steps: usize = 0,
    /// Where the expression being written stands, for `cause`.
    at: ?*Scope = null,
    probing: u32 = 0,
    uses: std.EnumSet(Held) = .empty,
    uses_alloc: bool = false,

    fn print(self: *Converter, comptime format: []const u8, args: anytype) Error![]const u8 {
        return std.fmt.allocPrint(self.a, format, args);
    }

    fn tab(self: *Converter) Error![]const u8 {
        const t = try self.a.alloc(u8, self.indent * 4);
        @memset(t, ' ');
        return t;
    }

    fn gap(self: *Converter, what0: []const u8, node: Node.Index) Error!X {
        // What cannot be written is a symptom; the table counts why the type is unknown.
        const unknown = mem.indexOf(u8, what0, "unresolved") != null or mem.indexOf(u8, what0, "not resolved") != null;
        const what = if (unknown and self.final and self.at != null and self.at.?.file == self.file)
            try self.print("type unknown: {s}", .{try self.types.cause(self.at.?, self.culprit(node))})
        else
            what0;
        self.gap_count += 1;
        const line = self.file.line(self.file.tree.firstToken(node));
        if (self.final) {
            try self.gaps.add(self.a, what);
            try self.places.print(self.a, "{s}:{d}: {s}\n", .{ self.file.path, line, what });
        }
        var safe: ArrayList(u8) = .empty;
        for (what) |c| try safe.append(self.a, if (c == '"' or c == '\\') '\'' else c);
        return .{ .text = try self.print("compile_error!(\"gap: {s}, {s}:{d}\")", .{
            safe.items,
            self.file.path,
            line,
        }) };
    }

    // ---- names ----

    fn module(self: *Converter, file: *File) Error![]const u8 {
        var out: ArrayList(u8) = .empty;
        try out.appendSlice(self.a, "crate");
        var it = mem.splitScalar(u8, file.path[0 .. file.path.len - 4], '/');
        // `x/mod.zig` is the module `x`.
        while (it.next()) |part| {
            if (it.peek() != null or !mem.eql(u8, part, "mod") or out.items.len == "crate".len) {
                try out.print(self.a, "::{s}", .{try names.snake(self.a, part)});
            }
        }
        return out.items;
    }

    fn within(self: *Converter, file: *File, name: []const u8) Error![]const u8 {
        return if (file == self.file) name else self.print("{s}::{s}", .{ try self.module(file), name });
    }

    /// `using` passes on the one allocator bound in scope. Null when `x` is that one, or can
    /// be bound around the whole function; else the binding this statement needs.
    fn handsOn(self: *Converter, s: *Scope, node: Node.Index, x: X) Error!bool {
        if (mem.eql(u8, x.text, self.alloc_name)) return true;
        if (mem.indexOf(u8, x.text, compile_error) != null) return false;
        if (self.alloc_name.len != 0) return false;
        // A path from a parameter means the same at the start of the function.
        const tree = &s.file.tree;
        if (!simple(tree, node)) return false;
        var root = node;
        while (tree.nodeTag(root) == .field_access) root = tree.nodeData(root).node_and_token[0];
        if (tree.nodeTag(root) != .identifier) return false;
        switch (try self.types.lookup(s, s.file.token(tree.nodeMainToken(root)))) {
            .local => |l| if (!l.is_param) return false,
            else => return false,
        }
        self.alloc_name = x.text;
        self.alloc_around = x.text;
        return true;
    }

    /// Null when the allocator in scope is the one passed. `other` takes the text of another
    /// one, for the caller to bind around the call; without it that is a gap.
    fn allocatorArgument(self: *Converter, s: *Scope, arg: Node.Index, other: ?*[]const u8) Error!?X {
        const x = try self.raw(s, arg, .unknown);
        if (try self.handsOn(s, arg, x)) {
            self.hands += 1;
            return null;
        }
        const o = other orelse return try self.unresolved(x, "call with a second allocator", arg);
        if (mem.indexOf(u8, x.text, compile_error) != null) return x;
        if (o.len != 0 and !mem.eql(u8, o.*, x.text)) return try self.gap("call with two other allocators", arg);
        o.* = x.text;
        return null;
    }

    /// `with alloc = scratch { call }`. An argument that allocates too must keep its own allocator.
    fn bindCall(self: *Converter, x: X, other: []const u8, hands: usize, node: Node.Index) Error!X {
        if (other.len == 0) return x;
        if (self.hands != hands) return self.gap("call with a second allocator beside the first", node);
        return .{
            .text = try self.print("with alloc = {s} {{ {s} }}", .{ other, x.text }),
            .ty = x.ty,
            .prec = Prec.jump,
        };
    }

    fn unique(self: *Converter, d: *Decl, base: []const u8) Error![]const u8 {
        const slot = try self.used.getOrPut(self.a, d.file);
        if (!slot.found_existing) slot.value_ptr.* = .empty;
        var name = try names.pascal(self.a, base);
        if (slot.value_ptr.contains(name)) {
            if (d.parent) |p| {
                name = try mem.concat(self.a, u8, &.{ try names.pascal(self.a, p.name), name });
            }
        }
        const start = name;
        var n: usize = 2;
        while (slot.value_ptr.contains(name)) : (n += 1) name = try self.print("{s}{d}", .{ start, n });
        try slot.value_ptr.put(self.a, name, {});
        try self.named.put(self.a, d, name);
        return name;
    }

    /// Names every declared container of a file at once, so that the first use does not decide.
    pub fn nameFile(self: *Converter, inst: *Inst) Error!void {
        if (inst.decl.node == .root and inst.decl.fields.count() != 0) _ = try self.unique(inst.decl, inst.decl.name);
        for (0..2) |level| {
            for (inst.decl.members.keys(), inst.decl.members.values()) |name, node| {
                const v = inst.decl.file.tree.fullVarDecl(node) orelse continue;
                const init = v.ast.init_node.unwrap() orelse continue;
                var buffer: [2]Node.Index = undefined;
                if (inst.decl.file.tree.fullContainerDecl(&buffer, init) == null) continue;
                const t = try self.types.memberType(inst, node);
                if (t != .meta or t.meta.* != .inst) continue;
                if (level == 0) _ = try self.unique(t.meta.inst.decl, name) else try self.nameFile(t.meta.inst);
            }
        }
    }

    fn nameOf(self: *Converter, d: *Decl) Error![]const u8 {
        if (self.named.get(d)) |name| return name;
        return self.unique(d, if (d.name.len == 0) "Unnamed" else d.name);
    }

    // ---- types ----

    fn libraryPath(self: *Converter, d: *Decl) []const u8 {
        const path = d.file.path;
        const lib = self.types.program.lib;
        const start = lib.len + "/std/".len;
        if (path.len <= start + 4) return path;
        return path[start .. path.len - 4];
    }

    fn isList(self: *Converter, t: Ty) bool {
        const p = t.place();
        return p == .inst and
            !p.inst.decl.file.ours and
            p.inst.origin != null and
            mem.eql(u8, self.libraryPath(p.inst.decl), "array_list");
    }

    const Held = enum {
        vec,
        map,
        set,
        order_map,

        fn name(self: Held) []const u8 {
            return switch (self) {
                .vec => "Vec",
                .map => "Map",
                .set => "Set",
                .order_map => "OrderMap",
            };
        }
    };

    /// The `std::cap` container a library container becomes: it keeps no allocator either.
    fn held(self: *Converter, t: Ty) ?Held {
        const p = t.place();
        if (p != .inst or p.inst.decl.file.ours or p.inst.origin == null) return null;
        const path = self.libraryPath(p.inst.decl);
        if (mem.eql(u8, path, "array_list")) return .vec;
        const ordered = mem.eql(u8, path, "array_hash_map");
        if (!ordered and !mem.eql(u8, path, "hash_map")) return null;
        const args = p.inst.args;
        // The managed map stores its allocator, and a context of our own hashes its own way.
        if (args.len < 3 or !args[0].known() or !args[1].known() or p.inst.decl.fields.contains("unmanaged")) {
            return null;
        }
        if (args[2] != .inst or args[2].inst.decl.file.ours) return null;
        if (args[1] == .void) return if (ordered) null else .set;
        return if (ordered) .order_map else .map;
    }

    fn empty(self: *Converter, t: Ty) Error!?X {
        const h = self.held(t) orelse return null;
        self.uses.insert(h);
        return .{ .text = try self.print("{s}::new()", .{h.name()}), .ty = t };
    }

    fn isArena(self: *Converter, t: Ty) bool {
        const p = t.place();
        return p == .inst and
            !p.inst.decl.file.ours and
            mem.eql(u8, self.libraryPath(p.inst.decl), "heap/ArenaAllocator");
    }

    fn isAllocator(self: *Converter, t: Ty) bool {
        return t == .inst and !t.inst.decl.file.ours and mem.eql(u8, self.libraryPath(t.inst.decl), "mem/Allocator");
    }

    fn borrows(self: *Converter, t: Ty) Error!bool {
        switch (t) {
            .ptr => |p| return p.size != .many and p.size != .c,
            .optional => |c| return self.borrows(c.*),
            .result => |r| return self.borrows(r.ok.*),
            .array => |x| return self.borrows(x.child.*),
            .tuple => |items| {
                for (items) |i| if (try self.borrows(i)) return true;
                return false;
            },
            .inst => |inst| {
                if (self.isAllocator(t)) return true;
                if (self.held(t)) |h| {
                    return try self.borrows(inst.args[0]) or (h != .vec and try self.borrows(inst.args[1]));
                }
                const d = inst.decl;
                if (!d.file.ours or d.kind == .@"enum") return false;
                if (d.borrows == .unasked) {
                    d.borrows = .asking;
                    var yes = false;
                    for (d.fields.keys()) |name| {
                        if (try self.types.fieldType(inst, name)) |f| {
                            if (try self.borrows(f)) yes = true;
                        }
                    }
                    d.borrows = if (yes) .yes else .no;
                }
                return d.borrows == .yes;
            },
            else => return false,
        }
    }

    fn copies(self: *Converter, t: Ty) Error!bool {
        switch (t) {
            .ptr => |p| return p.is_const or p.size == .many or p.size == .c,
            .optional => |c| return self.copies(c.*),
            .result => |r| return self.copies(r.ok.*),
            .array => |x| return self.copies(x.child.*),
            .tuple => |items| {
                for (items) |i| if (!try self.copies(i)) return false;
                return true;
            },
            .inst => |inst| {
                if (self.isAllocator(t)) return true;
                const d = inst.decl;
                if (!d.file.ours) return self.isOrder(d);
                if (d.kind == .@"enum") return true;
                if (d.copies == .unasked) {
                    d.copies = .asking;
                    var yes = true;
                    for (d.fields.keys()) |name| {
                        if (try self.types.fieldType(inst, name)) |f| {
                            if (!try self.copies(f)) yes = false;
                        }
                    }
                    d.copies = if (yes) .yes else .no;
                }
                return d.copies != .no;
            },
            else => return true,
        }
    }

    fn intText(self: *Converter, i: types.Int) Error![]const u8 {
        if (i.bits == 0) return if (i.signed) "isize" else usize_word;
        return self.print("{c}{d}", .{ @as(u8, if (i.signed) 'i' else 'u'), i.bits });
    }

    /// The test that `v` of type `from` has a value of type `to`.
    fn inRange(self: *Converter, from: types.Int, to: types.Int) Error![]const u8 {
        const low, const high = to.range();
        const above = if (from.holds(low) and from.range()[0] < low) try self.print("v >= {d}", .{low}) else "";
        const below = if (from.holds(high)) try self.print("v <= {d}", .{high}) else "";
        return self.print("{s}{s}{s}", .{ above, if (above.len != 0 and below.len != 0) " && " else "", below });
    }

    fn odd(t: Ty) bool {
        return t == .int and switch (t.int.bits) {
            0, 8, 16, 32, 64, 128 => false,
            else => true,
        };
    }

    /// `life` is the lifetime references get: empty leaves it out.
    fn tyText(self: *Converter, t: Ty, life: []const u8, node: Node.Index) Error![]const u8 {
        const space: []const u8 = if (life.len == 0) "" else " ";
        switch (t) {
            .unknown => return (try self.gap(no_type, node)).text,
            .void => return "()",
            .noreturn => return "!",
            .bool => return "bool",
            .int => |i| return self.intText(i),
            .comptime_int => return usize_word,
            .comptime_float => return "f64",
            .float => |f| return self.print("f{d}", .{f}),
            .param => |p| return p.name,
            .optional => |c| return self.print("Option<{s}>", .{try self.tyText(c.*, life, node)}),
            .result => |r| return self.print("Result<{s}, {s}>", .{
                try self.tyText(r.ok.*, life, node),
                try self.errText(r.set.*, node),
            }),
            .err => return self.errText(t, node),
            .array => |x| return self.print("[{s}; {s}]", .{
                try self.tyText(x.child.*, life, node),
                try self.lenText(t, node),
            }),
            .tuple => |items| {
                var out: ArrayList(u8) = .empty;
                for (items) |i| try out.print(self.a, "{s}, ", .{try self.tyText(i, life, node)});
                return self.print("({s})", .{mem.trimEnd(u8, out.items, " ")});
            },
            .ptr => |p| {
                if (p.child.* == .anyopaque) return (try self.gap("*anyopaque", node)).text;
                if (p.child.* == .fn_ptr) return self.tyText(p.child.*, life, node);
                if (isText(t)) return self.print("&{s}{s}[u8]", .{ life, space });
                const child = try self.tyText(p.child.*, life, node);
                return switch (p.size) {
                    .one => self.print("&{s}{s}{s}{s}", .{ life, space, if (p.is_const) "" else mut_word, child }),
                    .slice => self.print("&{s}{s}{s}[{s}]", .{ life, space, if (p.is_const) "" else mut_word, child }),
                    .many, .c => self.print("*{s} {s}", .{ if (p.is_const) "const" else "mut", child }),
                };
            },
            .fn_ptr => |r| {
                var out: ArrayList(u8) = .empty;
                try out.appendSlice(self.a, "fn(");
                for (try self.types.params(r.scope.file, r.node), 0..) |p, i| {
                    if (i != 0) try out.appendSlice(self.a, ", ");
                    try out.appendSlice(
                        self.a,
                        try self.tyText(if (p.node) |n| try self.types.eval(r.scope, n) else .unknown, "", node),
                    );
                }
                var buffer: [1]Node.Index = undefined;
                const proto = r.scope.file.tree.fullFnProto(&buffer, r.node).?;
                const back = try self.types.eval(r.scope, proto.ast.return_type.unwrap().?);
                try out.print(self.a, ") -> {s}", .{try self.tyText(back, "", node)});
                return out.items;
            },
            .vector => return (try self.gap("@Vector", node)).text,
            .inst => |inst| {
                if (self.isAllocator(t)) {
                    self.uses_alloc = true;
                    return self.print("Alloc<{s}>", .{if (life.len == 0) "'_" else life});
                }
                if (self.held(t)) |h| {
                    self.uses.insert(h);
                    const first = try self.tyText(inst.args[0], life, node);
                    return if (h == .vec or h == .set)
                        self.print("{s}<{s}>", .{ h.name(), first })
                    else
                        self.print("{s}<{s}, {s}>", .{ h.name(), first, try self.tyText(inst.args[1], life, node) });
                }
                if (self.isOrder(inst.decl)) return "core::cmp::Ordering";
                if (!inst.decl.file.ours) {
                    return (try self.gap(
                        try self.print("library type std.{s}.{s}", .{ self.libraryPath(inst.decl), inst.decl.name }),
                        node,
                    )).text;
                }
                if (inst.decl.kind == .@"opaque") return (try self.gap("opaque", node)).text;
                if (inst.decl.kind == .@"struct" and inst.decl.node == .root and inst.decl.fields.count() == 0) {
                    return (try self.gap("file used as a type", node)).text;
                }
                if (!inst.decl.emitted and inst.decl.file == self.file and inst.origin == null) {
                    try self.pending.append(self.a, inst);
                }
                var out: ArrayList(u8) = .empty;
                try out.appendSlice(self.a, try self.within(inst.decl.file, try self.nameOf(inst.decl)));
                var args: ArrayList(u8) = .empty;
                if (try self.borrows(t)) try args.appendSlice(self.a, if (life.len == 0) "'_" else life);
                if (inst.origin != null) {
                    if (inst.scope.parent) |p| {
                        for (p.names.values()) |l| {
                            if (!l.is_param) continue;
                            if (args.items.len != 0) try args.appendSlice(self.a, ", ");
                            if (l.ty == .meta) {
                                try args.appendSlice(self.a, try self.tyText(l.ty.meta.*, life, node));
                            } else if (l.value) |v| {
                                const old = self.file;
                                self.file = v.scope.file;
                                defer self.file = old;
                                try args.print(self.a, "{{ {s} }}", .{(try self.expr(v.scope, v.node, l.ty)).text});
                            } else try args.appendSlice(self.a, l.text orelse "_");
                        }
                    }
                }
                if (args.items.len != 0) try out.print(self.a, "<{s}>", .{args.items});
                return out.items;
            },
            else => return (try self.gap(no_type, node)).text,
        }
    }

    /// A string literal's type: Zig counts its bytes, the output only needs a slice.
    fn isText(t: Ty) bool {
        return t == .ptr and t.ptr.child.* == .array and mem.eql(u8, t.ptr.child.array.text, "str");
    }

    fn isItems(t: Ty) bool {
        return t == .array and mem.eql(u8, t.array.text, "list");
    }

    fn lenText(self: *Converter, t: Ty, node: Node.Index) Error![]const u8 {
        const len = t.array.len orelse {
            if (t.array.text.len != 0 and ascii.isDigit(t.array.text[0])) return t.array.text;
            return (try self.gap("array length not resolved", node)).text;
        };
        const old = self.file;
        self.file = len.scope.file;
        defer self.file = old;
        const x = try self.expr(len.scope, len.node, Ty.usize_);
        return x.text;
    }

    fn errText(self: *Converter, set: Ty, node: Node.Index) Error![]const u8 {
        if (self.options.released) return "crate::errors::Fault";
        const ref = (if (set == .err) set.err else null) orelse return "_";
        var all: array_hash_map.String(void) = .empty;
        if (!try self.setOf(ref.scope, ref.node, &all)) return (try self.gap("error set not resolved", node)).text;
        var out: ArrayList(u8) = .empty;
        for (all.keys()) |name| {
            if (out.items.len != 0) try out.appendSlice(self.a, " | ");
            try out.print(self.a, "crate::errors::{s}", .{try names.pascal(self.a, name)});
        }
        return out.items;
    }

    fn setOf(self: *Converter, scope: *Scope, node: Node.Index, out: *array_hash_map.String(void)) Error!bool {
        const tree = &scope.file.tree;
        switch (tree.nodeTag(node)) {
            .error_set_decl => {
                const l, const r = tree.nodeData(node).token_and_token;
                var i = l + 1;
                while (i < r) : (i += 1) {
                    if (tree.tokenTag(i) == .identifier) {
                        try out.put(self.a, scope.file.token(i), {});
                        try self.errors.put(self.a, scope.file.token(i), {});
                    }
                }
                return true;
            },
            .merge_error_sets => {
                const l, const r = tree.nodeData(node).node_and_node;
                return (try self.setOf(scope, l, out)) and (try self.setOf(scope, r, out));
            },
            else => {
                const t = try self.types.eval(scope, node);
                const ref = (if (t == .err) t.err else null) orelse return false;
                return self.setOf(ref.scope, ref.node, out);
            },
        }
    }

    fn errorValue(self: *Converter, name: []const u8) Error![]const u8 {
        try self.errors.put(self.a, name, {});
        return self.print("crate::errors::{s}{s}", .{
            if (self.options.released) "Fault::" else "",
            try names.pascal(self.a, name),
        });
    }

    // ---- values ----

    fn wrap(self: *Converter, x: X, least: u8) Error![]const u8 {
        return if (x.prec < least) self.print("({s})", .{x.text}) else x.text;
    }

    fn cast(self: *Converter, x: X, to: Ty, node: Node.Index) Error!X {
        if (to == .int) {
            if (x.value) |v| if (!to.int.holds(v)) return self.gap("constant outside the type it is used with", node);
        }
        // `a < b as T` and `(a as T) < b`: the parser reads `T <` as generics.
        return .{
            .text = try self.print("{s} as {s}", .{ try self.wrap(x, Prec.cast), try self.tyText(to, "", node) }),
            .ty = to,
            .prec = Prec.cast,
        };
    }

    /// Zig converts at every use with a known type; this writes the conversion down.
    fn outside(x: X, other: Ty) bool {
        return other == .int and (x.ty == .comptime_int or x.konst) and x.value != null and !other.int.holds(x.value.?);
    }

    fn coerce(self: *Converter, x: X, want: Ty, node: Node.Index) Error!X {
        if (x.ty == .noreturn) return x;
        switch (want) {
            .optional => |child| switch (x.ty) {
                .null => return .{ .text = "None", .ty = want },
                .optional => return x,
                .unknown => return self.unresolved(x, "value of unresolved type becomes optional", node),
                else => return .{
                    .text = try self.print("Some({s})", .{(try self.coerce(x, child.*, node)).text}),
                    .ty = want,
                },
            },
            .result => |r| switch (x.ty) {
                .err => return .{ .text = try self.print("Err({s})", .{x.text}), .ty = want },
                .result => return x,
                .unknown => return self.unresolved(x, "value of unresolved type becomes an error union", node),
                else => return .{
                    .text = try self.print("Ok({s})", .{(try self.coerce(x, r.ok.*, node)).text}),
                    .ty = want,
                },
            },
            .int => |w| switch (x.ty) {
                .comptime_int => return if (x.konst or (x.value != null and !w.holds(x.value.?)))
                    self.cast(x, want, node)
                else
                    .{ .text = x.text, .ty = want, .prec = x.prec },
                .int => |have| return if (have.eql(w))
                    x
                else if (have.fits(w) or x.konst)
                    self.cast(x, want, node)
                else
                    x,
                else => return x,
            },
            .float => switch (x.ty) {
                .comptime_int => return if (x.konst)
                    self.cast(x, want, node)
                else
                    .{ .text = try self.print("{s}.0", .{try self.wrap(x, Prec.atom)}), .ty = want },
                .comptime_float => return if (x.konst)
                    self.cast(x, want, node)
                else
                    .{ .text = x.text, .ty = want, .prec = x.prec },
                .float => |f| return if (f == want.float) x else self.cast(x, want, node),
                else => return x,
            },
            .ptr => |p| {
                if ((p.size == .many or p.size == .c) and x.ty == .ptr and x.ty.ptr.size != .many)
                    return .{
                        .text = try self.print("{s}.{s}()", .{
                            try self.wrap(x, Prec.atom),
                            if (p.is_const) "as_ptr" else "as_mut_ptr",
                        }),
                        .ty = want,
                    };
                if (p.size == .slice and isItems(x.ty)) {
                    return .{
                        .text = try self.print("&{s}{s}", .{ if (p.is_const) "" else mut_word, x.text }),
                        .ty = want,
                        .prec = Prec.unary,
                    };
                }
                return x;
            },
            else => return x,
        }
    }

    /// An unresolved operand already reported its own gap; do not count it twice.
    fn unresolved(self: *Converter, x: X, what: []const u8, node: Node.Index) Error!X {
        return if (mem.indexOf(u8, x.text, compile_error) != null) x else self.gap(what, node);
    }

    fn expr(self: *Converter, s: *Scope, node: Node.Index, want: Ty) Error!X {
        const x = try self.raw(s, node, want);
        return self.coerce(x, want, node);
    }

    fn inner(want: Ty) Ty {
        return switch (want) {
            .optional => |c| inner(c.*),
            .result => |r| inner(r.ok.*),
            else => want,
        };
    }

    fn isOrder(self: *Converter, d: *Decl) bool {
        return !d.file.ours and mem.eql(u8, d.name, "Order") and mem.eql(u8, self.libraryPath(d), "math");
    }

    fn variant(self: *Converter, inst: *Inst, name: []const u8, node: Node.Index) Error![]const u8 {
        if (self.isOrder(inst.decl)) {
            return self.print(
                "core::cmp::Ordering::{s}",
                .{if (mem.eql(u8, name, "lt")) "Less" else if (mem.eql(u8, name, "gt")) "Greater" else "Equal"},
            );
        }
        const v = try names.pascal(self.a, name);
        if (!self.options.released and !inst.decl.open) return self.print(".{s}", .{v});
        if (inst.decl.open) {
            return self.print("{s}::{s}", .{ try self.typePath(inst, node), try names.upper(self.a, name) });
        }
        return self.print("{s}::{s}", .{ try self.typePath(inst, node), v });
    }

    /// A container's name in an expression: `Self`, or without generic arguments.
    fn typePath(self: *Converter, inst: *Inst, node: Node.Index) Error![]const u8 {
        if (self.here) |h| if (h.decl == inst.decl) return "Self";
        const t = try self.tyText(.{ .inst = inst }, "", node);
        const at = mem.indexOfScalar(u8, t, '<') orelse return t;
        if (inst.origin == null) return t[0..at];
        return self.print("{s}::{s}", .{ t[0..at], t[at..] });
    }

    fn constPath(self: *Converter, inst: *Inst, name: []const u8, node: Node.Index) Error![]const u8 {
        const n = try names.upper(self.a, name);
        if (inst.decl.node == .root and inst.decl.fields.count() == 0) return self.within(inst.decl.file, n);
        return self.print("{s}::{s}", .{ try self.typePath(inst, node), n });
    }

    fn memberValue(self: *Converter, inst: *Inst, member: Node.Index, name: []const u8, node: Node.Index) Error!X {
        const t = try self.types.memberType(inst, member);
        switch (t) {
            .meta => return .{ .text = try self.tyText(t.meta.*, "", node), .ty = t },
            .func => |f| return .{ .text = try self.funcPath(f, node), .ty = t },
            else => {},
        }
        if (!inst.decl.file.ours and
            mem.eql(u8, name, "allocator") and
            mem.eql(u8, self.libraryPath(inst.decl), "testing"))
        {
            self.needs_heap = true;
            if (self.alloc_name.len == 0) self.alloc_name = "heap.alloc()";
            return .{ .text = "heap.alloc()", .ty = t };
        }
        if (!inst.decl.file.ours) {
            return self.gap(try self.print("std.{s}.{s}", .{ self.libraryPath(inst.decl), name }), node);
        }
        const tree = &inst.decl.file.tree;
        const v = tree.fullVarDecl(member).?;
        if (tree.tokenTag(v.ast.mut_token) == .keyword_var) return self.gap("mutable global", node);
        if (t == .unknown) return self.gap("constant of unresolved type", node);
        return .{
            .text = try self.constPath(inst, name, node),
            .ty = t,
            .konst = t == .comptime_int or t == .comptime_float,
        };
    }

    fn funcPath(self: *Converter, f: *Func, node: Node.Index) Error![]const u8 {
        const n = try names.snake(self.a, f.name);
        if (f.inst) |inst| return self.print("{s}::{s}", .{ try self.typePath(inst, node), n });
        return self.within(f.file, n);
    }

    fn string(self: *Converter, text: []const u8) Error![]const u8 {
        // Zig has `\u{..}` in strings, Rust not in byte strings; everything else is the same.
        var out: ArrayList(u8) = .empty;
        try out.appendSlice(self.a, "b\"");
        var i: usize = 1;
        while (i < text.len - 1) {
            if (text[i] == '\\') {
                switch (zig.string_literal.parseEscapeSequence(text, &i)) {
                    .success => |c| {
                        var bytes: [4]u8 = undefined;
                        const before = text[i - 1];
                        if (c < 128 and before != '}') try escape(self.a, &out, @intCast(c)) else if (before != '}') {
                            try out.print(self.a, "\\x{x:0>2}", .{c});
                        } else {
                            const n = std.unicode.utf8Encode(c, &bytes) catch 0;
                            for (bytes[0..n]) |b| try out.print(self.a, "\\x{x:0>2}", .{b});
                        }
                    },
                    .failure => return error.OutOfMemory,
                }
            } else {
                if (text[i] < 128) try out.append(self.a, text[i]) else try out.print(self.a, "\\x{x:0>2}", .{text[i]});
                i += 1;
            }
        }
        try out.append(self.a, '"');
        return out.items;
    }

    fn escape(a: A, out: *ArrayList(u8), c: u8) Error!void {
        switch (c) {
            '\n' => try out.appendSlice(a, "\\n"),
            '\r' => try out.appendSlice(a, "\\r"),
            '\t' => try out.appendSlice(a, "\\t"),
            '"' => try out.appendSlice(a, "\\\""),
            '\\' => try out.appendSlice(a, "\\\\"),
            0...8, 11, 12, 14...31, 127 => try out.print(a, "\\x{x:0>2}", .{c}),
            else => try out.append(a, c),
        }
    }

    /// A gap keeps the type its Zig expression has, so that one cause is counted once.
    /// The part of `node` that its own conversion needed the type of.
    fn culprit(self: *Converter, node: Node.Index) Node.Index {
        const tree = &self.file.tree;
        return switch (tree.nodeTag(node)) {
            .@"switch", .switch_comma => tree.fullSwitch(node).?.ast.condition,
            .for_simple, .@"for" => tree.fullFor(node).?.ast.inputs[0],
            .if_simple, .@"if" => tree.fullIf(node).?.ast.cond_expr,
            .while_simple, .while_cont, .@"while" => tree.fullWhile(node).?.ast.cond_expr,
            .assign => tree.nodeData(node).node_and_node[0],
            .builtin_call, .builtin_call_comma, .builtin_call_two, .builtin_call_two_comma => blk: {
                var buffer: [2]Node.Index = undefined;
                const args = tree.builtinCallParams(&buffer, node).?;
                break :blk if (args.len == 0) node else args[0];
            },
            else => node,
        };
    }

    fn raw(self: *Converter, s: *Scope, node: Node.Index, want: Ty) Error!X {
        const outer = self.at;
        self.at = s;
        defer self.at = outer;
        var x = try self.written(s, node, want);
        if (!x.ty.known()) x.ty = try self.types.of(s, node);
        if (x.konst or x.ty == .comptime_int) x.value = try self.types.int(s, node);
        return x;
    }

    fn written(self: *Converter, s: *Scope, node: Node.Index, want: Ty) Error!X {
        const file = s.file;
        const tree = &file.tree;
        const data = tree.nodeData(node);
        const tag = tree.nodeTag(node);
        switch (tag) {
            .identifier => {
                const name = file.token(tree.nodeMainToken(node));
                switch (try self.types.lookup(s, name)) {
                    .local => |l| {
                        if (l.ty == .meta) return .{ .text = try self.tyText(l.ty.meta.*, "", node), .ty = l.ty };
                        // A comptime argument, seen from the call.
                        if (l.value) |v| {
                            if (l.text == null) {
                                const old = self.file;
                                self.file = v.scope.file;
                                defer self.file = old;
                                return self.expr(v.scope, v.node, l.ty);
                            }
                        }
                        if (l.is_allocator) return .{ .text = l.text.?, .ty = l.ty };
                        const text = l.text orelse try names.snake(self.a, name);
                        return .{
                            .text = text,
                            .ty = l.ty,
                            .konst = l.ty == .comptime_int or l.ty == .comptime_float,
                            .prec = if (text[0] == '*') Prec.unary else Prec.atom,
                        };
                    },
                    .member => |m| return self.memberValue(m.inst, m.node, name, node),
                    .none => {
                        const t = (try self.types.primitive(name)) orelse return self.gap("name not resolved", node);
                        return switch (t) {
                            .meta => |m| .{ .text = try self.tyText(m.*, "", node), .ty = t },
                            .undefined => self.zero(want, node),
                            else => .{ .text = name, .ty = t },
                        };
                    },
                }
            },
            .number_literal => {
                const text = file.token(tree.nodeMainToken(node));
                const float = zig.parseNumberLiteral(text) == .float;
                if (float and mem.startsWith(u8, text, "0x")) return self.gap("hexadecimal float", node);
                return .{ .text = text, .ty = if (float) .comptime_float else .comptime_int };
            },
            .char_literal => {
                const text = file.token(tree.nodeMainToken(node));
                const value: u21 = switch (zig.parseCharLiteral(text)) {
                    .success => |c| c,
                    .failure => 0,
                };
                const w = inner(want);
                if (value < 128 and (w == .int and w.int.bits == 8 or w == .unknown)) {
                    var out: ArrayList(u8) = .empty;
                    try out.appendSlice(self.a, "b'");
                    if (value == '\'') {
                        try out.appendSlice(self.a, "\\'");
                    } else if (value == '"') {
                        try out.append(self.a, '"');
                    } else {
                        try escape(self.a, &out, @intCast(value));
                    }
                    try out.append(self.a, '\'');
                    return .{ .text = out.items, .ty = Ty.u8_ };
                }
                return .{ .text = try self.print("{d}", .{value}), .ty = .comptime_int };
            },
            .string_literal => return .{
                .text = try self.string(file.token(tree.nodeMainToken(node))),
                .ty = try self.types.of(s, node),
            },
            .multiline_string_literal => {
                const first, const last = data.token_and_token;
                var text: ArrayList(u8) = .empty;
                try text.appendSlice(self.a, "b\"");
                for (first..last + 1) |t| {
                    if (t != first) try text.appendSlice(self.a, "\\n");
                    const line = mem.trimEnd(u8, file.token(@intCast(t))[2..], "\r\n");
                    for (line) |c| {
                        if (c < 128) try escape(self.a, &text, c) else try text.print(self.a, "\\x{x:0>2}", .{c});
                    }
                }
                try text.append(self.a, '"');
                return .{ .text = text.items, .ty = try self.types.of(s, node) };
            },
            .unreachable_literal => return .{ .text = "unreachable!()", .ty = .noreturn },
            .grouped_expression => {
                return try self.raw(s, data.node_and_token[0], want);
            },
            .@"comptime" => return self.raw(s, data.node, want),
            .error_value => return .{
                .text = try self.errorValue(file.token(tree.nodeMainToken(node) + 2)),
                .ty = .{ .err = null },
            },
            .enum_literal => return self.literalName(s, file.token(tree.nodeMainToken(node)), want, node),
            .field_access => return self.field(s, node, want),
            .deref => {
                const x = try self.raw(s, data.node, .{ .ptr = .{
                    .child = try self.types.new(inner(want)),
                    .size = .one,
                    .is_const = true,
                } });
                if (x.ty == .ptr) {
                    return .{
                        .text = try self.print("*{s}", .{try self.wrap(x, Prec.unary)}),
                        .ty = x.ty.ptr.child.*,
                        .prec = Prec.unary,
                    };
                }
                return .{ .text = try self.print("*{s}", .{try self.wrap(x, Prec.unary)}), .prec = Prec.unary };
            },
            .unwrap_optional => {
                const x = try self.raw(s, data.node_and_token[0], .unknown);
                if (x.ty != .optional) return self.unresolved(x, "`.?` on unresolved type", node);
                const child = x.ty.optional.*;
                const copy = try self.copies(child);
                return .{
                    .text = try self.print("{s}.{s}unwrap()", .{
                        try self.wrap(x, Prec.atom),
                        if (copy) "" else if (child == .ptr) "as_deref_mut()." else "as_mut().",
                    }),
                    .ty = if (copy or child == .ptr)
                        child
                    else
                        .{ .ptr = .{ .child = x.ty.optional, .size = .one, .is_const = false } },
                };
            },
            .array_access => {
                const base = try self.raw(s, data.node_and_node[0], .unknown);
                if (base.ty.place() == .tuple) {
                    const items = base.ty.place().tuple;
                    const i = (try self.types.int(s, data.node_and_node[1])) orelse
                        return self.gap("tuple index in a variable", node);
                    if (i < 0 or i >= items.len) return self.gap("tuple index out of range", node);
                    return .{
                        .text = try self.print("{s}.{d}", .{ try self.wrap(base, Prec.atom), i }),
                        .ty = items[@intCast(i)],
                    };
                }
                const index = try self.indexText(s, data.node_and_node[1]);
                if (!base.ty.element().known()) return self.unresolved(base, "index into unresolved type", node);
                const raw_ptr = base.ty == .ptr and (base.ty.ptr.size == .many or base.ty.ptr.size == .c);
                if (raw_ptr) {
                    return .{
                        .text = try self.print("unsafe {{ *{s}.add({s}) }}", .{
                            try self.wrap(base, Prec.atom),
                            index,
                        }),
                        .ty = base.ty.element(),
                        .prec = Prec.block,
                    };
                }
                return .{
                    .text = try self.print("{s}[{s}]", .{ try self.wrap(base, Prec.atom), index }),
                    .ty = base.ty.element(),
                };
            },
            .slice, .slice_open, .slice_sentinel => return self.slice(s, node, want),
            .address_of => return self.address(s, node, want),
            .bool_not => {
                const x = try self.expr(s, data.node, .bool);
                return .{
                    .text = try self.print("!{s}", .{try self.wrap(x, Prec.unary)}),
                    .ty = .bool,
                    .prec = Prec.unary,
                };
            },
            .bit_not => {
                const x = try self.raw(s, data.node, want);
                if (x.ty == .comptime_int) return self.gap("`~` of an untyped number", node);
                return .{
                    .text = try self.print("!{s}", .{try self.wrap(x, Prec.unary)}),
                    .ty = x.ty,
                    .prec = Prec.unary,
                };
            },
            .negation => {
                const x = try self.raw(s, data.node, want);
                return .{
                    .text = try self.print("-{s}", .{try self.wrap(x, Prec.unary)}),
                    .ty = x.ty,
                    .prec = Prec.unary,
                };
            },
            .negation_wrap => {
                const x = try self.raw(s, data.node, want);
                return .{ .text = try self.print("{s}.wrapping_neg()", .{try self.wrap(x, Prec.atom)}), .ty = x.ty };
            },
            .bool_and, .bool_or => {
                const p: u8 = if (tag == .bool_and) Prec.both else Prec.either;
                const l = try self.expr(s, data.node_and_node[0], .bool);
                const r = try self.expr(s, data.node_and_node[1], .bool);
                return .{
                    .text = try self.print("{s} {s} {s}", .{
                        try self.wrap(l, p),     if (tag == .bool_and) "&&" else "||",
                        try self.wrap(r, p + 1),
                    }),
                    .ty = .bool,
                    .prec = p,
                };
            },
            .equal_equal,
            .bang_equal,
            .less_than,
            .greater_than,
            .less_or_equal,
            .greater_or_equal,
            => return self.compare(
                s,
                node,
            ),
            .add,
            .sub,
            .mul,
            .div,
            .mod,
            .bit_and,
            .bit_or,
            .bit_xor,
            .add_wrap,
            .sub_wrap,
            .mul_wrap,
            .add_sat,
            .sub_sat,
            .mul_sat,
            .shl,
            .shr,
            .shl_sat,
            => return self.arithmetic(s, tag, data.node_and_node[0], data.node_and_node[1], node, want),
            .array_cat => return self.gap("`++`", node),
            .@"try" => {
                const x = try self.raw(s, data.node, .unknown);
                if (mem.startsWith(u8, x.text, "assert")) return .{ .text = x.text, .ty = .void };
                if (x.ty == .err) {
                    return .{
                        .text = try self.print("return Err({s})", .{x.text}),
                        .ty = .noreturn,
                        .prec = Prec.jump,
                    };
                }
                if (x.ty != .result) return self.unresolved(x, "`try` of unresolved type", node);
                self.tried = true;
                return .{ .text = try self.print("{s}?", .{try self.wrap(x, Prec.atom)}), .ty = x.ty.result.ok.* };
            },
            .@"orelse" => {
                const x = try self.raw(s, data.node_and_node[0], .unknown);
                if (x.ty != .optional) return self.unresolved(x, "`orelse` of unresolved type", node);
                const child = x.ty.optional.*;
                const goal: Ty = if (want == .result) want.result.ok.* else want;
                const r = try self.raw(s, data.node_and_node[1], if (goal.known()) goal else child);
                if (r.ty == .err) {
                    return .{
                        .text = try self.print("{s}.ok_or({s})", .{ try self.wrap(x, Prec.atom), r.text }),
                        .ty = .{ .result = .{ .set = &Ty{ .err = null }, .ok = x.ty.optional } },
                    };
                }
                const optional = r.ty == .optional or r.ty == .null;
                const to: Ty = if (optional) x.ty else child;
                const other = try self.coerce(r, to, node);
                if (!optional and other.prec == Prec.atom and simple(tree, data.node_and_node[1])) {
                    return .{
                        .text = try self.print("{s}.unwrap_or({s})", .{ try self.wrap(x, Prec.atom), other.text }),
                        .ty = to,
                    };
                }
                return .{
                    .text = try self.print("match {s} {{ Some(v) => {s}, None => {s} }}", .{
                        x.text,     if (optional) "Some(v)" else "v",
                        other.text,
                    }),
                    .ty = to,
                    .prec = Prec.block,
                };
            },
            .@"catch" => return self.catches(s, node, want),
            .@"return" => {
                const value = data.opt_node.unwrap() orelse {
                    return .{
                        .text = if (self.ret == .result) "return Ok(())" else "return",
                        .ty = .noreturn,
                        .prec = Prec.jump,
                    };
                };
                const x = try self.expr(s, value, self.ret);
                if (x.ty == .noreturn) return x;
                if (x.ty == .void and self.ret == .void) {
                    return .{ .text = try self.print("return {s}", .{x.text}), .ty = .noreturn, .prec = Prec.jump };
                }
                return .{ .text = try self.print("return {s}", .{x.text}), .ty = .noreturn, .prec = Prec.jump };
            },
            .@"break", .@"continue" => return self.jump(s, node),
            .if_simple, .@"if" => return self.ifs(s, node, want, false),
            .@"switch", .switch_comma => return self.switches(s, node, want, false),
            .block, .block_semicolon, .block_two, .block_two_semicolon => return self.blockValue(s, node, want),
            .while_simple, .while_cont, .@"while" => return self.whiles(s, node, want),
            .for_simple, .@"for" => return self.fors(s, node, want),
            .struct_init,
            .struct_init_comma,
            .struct_init_one,
            .struct_init_one_comma,
            .struct_init_dot,
            .struct_init_dot_comma,
            .struct_init_dot_two,
            .struct_init_dot_two_comma,
            => return self.structInit(s, node, want),
            .array_init,
            .array_init_comma,
            .array_init_one,
            .array_init_one_comma,
            .array_init_dot,
            .array_init_dot_comma,
            .array_init_dot_two,
            .array_init_dot_two_comma,
            => return self.arrayInit(s, node, want),
            .call, .call_comma, .call_one, .call_one_comma => return self.call(s, node, want),
            .builtin_call, .builtin_call_comma, .builtin_call_two, .builtin_call_two_comma => return self.builtin(
                s,
                node,
                want,
            ),
            .optional_type,
            .error_union,
            .array_type,
            .array_type_sentinel,
            .ptr_type,
            .ptr_type_aligned,
            .ptr_type_sentinel,
            .ptr_type_bit_range,
            .fn_proto,
            .fn_proto_multi,
            .fn_proto_one,
            .fn_proto_simple,
            => {
                const t = try self.types.of(s, node);
                return if (t == .meta)
                    .{ .text = try self.tyText(t.meta.*, "", node), .ty = t }
                else
                    self.gap(no_type, node);
            },
            .@"asm", .asm_simple => return self.gap("inline assembly", node),
            else => return self.gap(try self.print("syntax {s}", .{@tagName(tag)}), node),
        }
    }

    /// No calls, no traps: evaluating it early changes nothing.
    fn simple(tree: *const Ast, node: Node.Index) bool {
        return switch (tree.nodeTag(node)) {
            .identifier, .number_literal, .char_literal, .string_literal, .enum_literal => true,
            .field_access => simple(tree, tree.nodeData(node).node_and_token[0]),
            else => false,
        };
    }

    fn zero(self: *Converter, t: Ty, node: Node.Index) Error!X {
        const text: []const u8 = switch (t) {
            .int => "0",
            .float => "0.0",
            .bool => "false",
            .optional => "None",
            .array => try self.print("[{s}; {s}]", .{
                (try self.zero(t.array.child.*, node)).text,
                try self.lenText(t, node),
            }),
            .ptr => |p| if (p.size == .slice)
                (if (p.is_const) "&[]" else "&mut []")
            else
                return self.gap(undefined_word, node),
            .tuple => |items| blk: {
                var out: ArrayList(u8) = .empty;
                for (items) |i| try out.print(self.a, "{s}, ", .{(try self.zero(i, node)).text});
                break :blk try self.print("({s})", .{mem.trimEnd(u8, out.items, " ")});
            },
            .inst => |inst| blk: {
                const d = inst.decl;
                if (try self.empty(t)) |x| break :blk x.text;
                if (!d.file.ours or d.kind == .@"opaque" or d.fields.count() == 0) {
                    return self.gap(undefined_word, node);
                }
                if (d.open) break :blk try self.print("{s}(0)", .{try self.typePath(inst, node)});
                const first = d.fields.keys()[0];
                if (d.kind == .@"enum") break :blk try self.variant(inst, first, node);
                if (d.kind == .@"union") {
                    const f = (try self.types.fieldType(inst, first)) orelse .unknown;
                    if (!d.tagged) return self.gap(undefined_word, node);
                    break :blk if (f == .void)
                        try self.variant(inst, first, node)
                    else
                        try self.print("{s}({s})", .{
                            try self.variant(inst, first, node),
                            (try self.zero(f, node)).text,
                        });
                }
                // Nothing may read it before it is written, so any value will do.
                var out: ArrayList(u8) = .empty;
                for (d.fields.keys(), d.fields.values()) |name, f| {
                    if (d.file.tree.fullContainerField(f).?.ast.value_expr != .none) continue;
                    try out.print(self.a, " {s}: {s},", .{
                        try names.snake(self.a, name),
                        (try self.zero((try self.types.fieldType(inst, name)) orelse .unknown, node)).text,
                    });
                }
                break :blk try self.print("{s} {{{s} .. }}", .{ try self.typePath(inst, node), out.items });
            },
            else => return self.gap(undefined_word, node),
        };
        return .{ .text = text, .ty = t };
    }

    fn literalName(self: *Converter, s: *Scope, name: []const u8, want: Ty, node: Node.Index) Error!X {
        _ = s;
        const w = inner(want);
        if (w == .inst) {
            if (w.inst.decl.has(name)) return .{ .text = try self.variant(w.inst, name, node), .ty = w };
            if (mem.eql(u8, name, "empty")) if (try self.empty(w)) |x| return x;
            if (w.inst.decl.members.get(name)) |m| return self.memberValue(w.inst, m, name, node);
        }
        return self.gap("enum literal of unresolved type", node);
    }

    fn indexText(self: *Converter, s: *Scope, node: Node.Index) Error![]const u8 {
        const x = try self.raw(s, node, Ty.usize_);
        switch (x.ty) {
            .int => |i| return if (i.eql(.usize_)) x.text else (try self.cast(x, Ty.usize_, node)).text,
            .comptime_int => return x.text,
            // A type error in the output if it is not `usize`, so nothing is lost by leaving it.
            else => return x.text,
        }
    }

    fn field(self: *Converter, s: *Scope, node: Node.Index, want: Ty) Error!X {
        const tree = &s.file.tree;
        const base_node, const token = tree.nodeData(node).node_and_token;
        const name = s.file.token(token);
        const bt = try self.types.of(s, base_node);
        if (bt == .meta) switch (bt.meta.*) {
            .inst => |inst| {
                if (inst.decl.members.get(name)) |m| {
                    if (mem.eql(u8, name, "empty")) if (try self.empty(bt.meta.*)) |x| return x;
                    return self.memberValue(inst, m, name, node);
                }
                if (inst.decl.has(name)) return .{ .text = try self.variant(inst, name, node), .ty = bt.meta.* };
                return self.gap(no_member, node);
            },
            .err => return .{ .text = try self.errorValue(name), .ty = bt.meta.* },
            else => return self.gap("member of a type parameter", node),
        };
        const base = try self.raw(s, base_node, .unknown);
        const t = base.ty.place();
        const left = try self.wrap(base, Prec.atom);
        // `(*x).f` is `x.f`.
        const text = if (left.len > 3 and
            left[0] == '(' and
            left[1] == '*' and
            mem.indexOfAny(u8, left[2 .. left.len - 1], " (*&") == null) left[2 .. left.len - 1] else left;
        switch (t) {
            .param => return self.gap("field of a generic value", node),
            .inst => |inst| {
                if (self.isList(t)) {
                    if (mem.eql(u8, name, "items")) {
                        return .{
                            .text = try self.print("{s}[..]", .{text}),
                            .ty = .{ .array = .{ .child = &inst.args[0], .len = null, .text = "list" } },
                        };
                    }
                    return self.gap(try self.print("std.array_list field {s}", .{name}), node);
                }
                if (!inst.decl.file.ours) {
                    return self.gap(try self.print("field of std.{s}", .{self.libraryPath(inst.decl)}), node);
                }
                if (try self.types.fieldType(inst, name)) |f| {
                    if (inst.decl.kind == .@"union") {
                        if (!inst.decl.tagged) return self.gap("field of a bare union", node);
                        // Reading the wrong member traps in Zig too.
                        const ref = !try self.copies(f);
                        return .{
                            .text = try self.print("match {s}{s} {{ {s}(v) => v, _ => unreachable!() }}", .{
                                if (ref) "&" else "",
                                if (base.ty == .ptr and !ref) try self.print("*{s}", .{text}) else text,
                                try self.variant(inst, name, node),
                            }),
                            .ty = if (ref)
                                .{ .ptr = .{ .child = try self.types.new(f), .size = .one, .is_const = true } }
                            else
                                f,
                            .prec = Prec.block,
                        };
                    }
                    if (!f.known()) return self.gap("field of unresolved type", node);
                    return .{ .text = try self.print("{s}.{s}", .{ text, try names.snake(self.a, name) }), .ty = f };
                }
                if (inst.decl.members.get(name)) |m| return self.memberValue(inst, m, name, node);
                return self.gap(no_member, node);
            },
            .array => {
                if (mem.eql(u8, name, "len")) {
                    return .{
                        .text = try self.print(
                            "{s}.len()",
                            .{if (mem.endsWith(u8, text, "[..]")) text[0 .. text.len - 4] else text},
                        ),
                        .ty = Ty.usize_,
                    };
                }
            },
            .ptr => |p| if (p.size == .slice) {
                if (mem.eql(u8, name, "len")) return .{ .text = try self.print("{s}.len()", .{text}), .ty = Ty.usize_ };
                if (mem.eql(u8, name, "ptr")) {
                    return .{
                        .text = try self.print("{s}.{s}()", .{ text, if (p.is_const) "as_ptr" else "as_mut_ptr" }),
                        .ty = .{ .ptr = .{ .child = p.child, .size = .many, .is_const = p.is_const } },
                    };
                }
            },
            .tuple => |items| {
                const i = std.fmt.parseInt(
                    usize,
                    if (mem.startsWith(u8, name, "@\"")) name[2 .. name.len - 1] else name,
                    10,
                ) catch return self.gap(no_member, node);
                if (i < items.len) return .{ .text = try self.print("{s}.{d}", .{ text, i }), .ty = items[i] };
            },
            else => {},
        }
        _ = want;
        return self.unresolved(base, "field of unresolved type", node);
    }

    fn slice(self: *Converter, s: *Scope, node: Node.Index, want: Ty) Error!X {
        const full = s.file.tree.fullSlice(node).?;
        if (full.ast.sentinel != .none) return self.gap("slice with a sentinel", node);
        const base = try self.raw(s, full.ast.sliced, .unknown);
        const t = try self.types.of(s, node);
        const child = base.ty.element();
        if (!child.known()) return self.unresolved(base, "slice of unresolved type", node);
        if (base.ty == .ptr and (base.ty.ptr.size == .many or base.ty.ptr.size == .c)) {
            return self.gap("slice of a many-item pointer", node);
        }
        const from = try self.indexText(s, full.ast.start);
        const to = if (full.ast.end.unwrap()) |e| try self.indexText(s, e) else "";
        const w = inner(want);
        const shared = if (w == .ptr)
            w.ptr.is_const
        else if (base.ty == .ptr)
            base.ty.ptr.is_const
        else
            !try self.types.isMutable(s, full.ast.sliced);
        var left = try self.wrap(base, Prec.atom);
        // `&a[..][x..y]` borrows the same place.
        if (mem.startsWith(u8, left, "(&")) {
            left = left[2 .. left.len - 1];
            if (mem.startsWith(u8, left, mut_word)) left = left[4..];
        }
        if (mem.endsWith(u8, left, "[..]")) left = left[0 .. left.len - 4];
        const place = try self.print("{s}[{s}..{s}]", .{
            left,
            if (mem.eql(u8, from, "0") and to.len != 0) "0" else if (mem.eql(u8, from, "0")) "" else from,
            to,
        });
        const fixed = w == .ptr and w.ptr.size == .one and t == .ptr and t.ptr.size == .one;
        if (fixed) {
            return .{
                .text = try self.print("{s}.{s}::<{s}>().unwrap()", .{
                    place,
                    if (shared) "first_chunk" else "first_chunk_mut",
                    t.ptr.child.array.text,
                }),
                .ty = t,
            };
        }
        return .{
            .text = try self.print("&{s}{s}", .{ if (shared) "" else mut_word, place }),
            .prec = Prec.unary,
            .ty = .{ .ptr = .{ .child = try self.types.new(child), .size = .slice, .is_const = shared } },
        };
    }

    fn address(self: *Converter, s: *Scope, node: Node.Index, want: Ty) Error!X {
        const tree = &s.file.tree;
        const of = tree.nodeData(node).node;
        const w = inner(want);
        const child: Ty = if (w != .ptr)
            .unknown
        else if (w.ptr.size == .one)
            w.ptr.child.*
        else
            .{ .array = .{ .child = w.ptr.child, .len = null } };
        const x = try self.raw(s, of, child);
        if (x.ty == .meta or x.ty == .func) return if (x.ty == .func) x else self.gap("address of a type", node);
        if (!x.ty.known()) return self.unresolved(x, "address of unresolved type", node);
        const mutable = if (w == .ptr) !w.ptr.is_const else try self.types.isMutable(s, of);
        // Raw reads of `*x` borrow the target, as in Zig.
        const text = if (mem.startsWith(u8, x.text, "unsafe"))
            return self.gap("address through a many-item pointer", node)
        else
            try self.wrap(x, Prec.unary);
        return .{
            .text = try self.print("&{s}{s}", .{ if (mutable) mut_word else "", text }),
            .prec = Prec.unary,
            .ty = .{ .ptr = .{
                .child = try self.types.new(if (x.ty == .array and mem.eql(u8, x.ty.array.text, "list"))
                    x.ty
                else
                    x.ty),
                .size = .one,
                .is_const = !mutable,
            } },
        };
    }

    /// `builtin.os.tag == .macos` and its like are decided by the target, as `cfg!` is.
    fn targetTest(self: *Converter, s: *Scope, l: Node.Index, r: Node.Index) Error!?[]const u8 {
        const tree = &s.file.tree;
        if (tree.nodeTag(r) != .enum_literal) return null;
        var left = s.file.text(l);
        // `const os = @import("builtin").os.tag;`
        if (tree.nodeTag(l) == .identifier) switch (try self.types.lookup(s, left)) {
            .member => |m| if (m.inst.decl.file.tree.fullVarDecl(m.node)) |v| if (v.ast.init_node.unwrap()) |init| {
                left = m.inst.decl.file.text(init);
            },
            else => {},
        };
        const name = s.file.token(tree.nodeMainToken(r));
        const ends = mem.endsWith;
        if ((ends(u8, left, "builtin.mode") or ends(u8, left, "(\"builtin\").mode")) and mem.eql(u8, name, "debug")) {
            return "cfg!(debug_assertions)";
        }
        const key: []const u8 = if (ends(u8, left, ".os.tag"))
            "target_os"
        else if (ends(u8, left, ".cpu.arch"))
            "target_arch"
        else
            return null;
        return try self.print("cfg!({s} = \"{s}\")", .{ key, name });
    }

    fn compare(self: *Converter, s: *Scope, node: Node.Index) Error!X {
        const tree = &s.file.tree;
        const tag = tree.nodeTag(node);
        const ln, const rn = tree.nodeData(node).node_and_node;
        const negate = tag == .bang_equal;
        const sign: []const u8 = switch (tag) {
            .equal_equal => "==",
            .bang_equal => "!=",
            .less_than => "<",
            .greater_than => ">",
            .less_or_equal => "<=",
            else => ">=",
        };
        if (try self.targetTest(s, ln, rn)) |text| {
            return .{
                .text = if (negate) try self.print("!{s}", .{text}) else text,
                .ty = .bool,
                .prec = if (negate) Prec.unary else Prec.atom,
            };
        }
        const lt = try self.types.of(s, ln);
        const rt = try self.types.of(s, rn);
        if (rt == .null) {
            const x = try self.raw(s, ln, .unknown);
            if (x.ty != .optional) return self.unresolved(x, "null test of unresolved type", node);
            return .{
                .text = try self.print("{s}.{s}()", .{
                    try self.wrap(x, Prec.atom),
                    if (negate) "is_some" else "is_none",
                }),
                .ty = .bool,
            };
        }
        if (lt == .meta or rt == .meta) return self.gap("types compared", node);
        // An active-tag test, or an error test: a pattern says it without needing equality.
        const l = try self.raw(s, ln, rt);
        const r = try self.raw(s, rn, l.ty);
        if (!l.ty.known()) return self.unresolved(l, "comparison of unresolved type", node);
        if (!r.ty.known()) return self.unresolved(r, "comparison of unresolved type", node);
        const is_union = l.ty.place() == .inst and l.ty.place().inst.decl.kind == .@"union";
        if (is_union) {
            const v = try self.enumName(s, rn, l.ty.place().inst);
            if (v) |name| {
                return .{
                    .text = try self.print("{s}matches!({s}, {s} {{ .. }})", .{
                        if (negate) "!" else "",
                        l.text,
                        try self.variant(l.ty.place().inst, name, node),
                    }),
                    .ty = .bool,
                    .prec = if (negate) Prec.unary else Prec.atom,
                };
            }
            const tags = (try self.types.tagsOf(l.ty.place().inst)) orelse
                return self.gap("union compared with a tag held in a variable", node);
            return .{
                .text = try self.print("{s}.tag() {s} {s}", .{
                    try self.wrap(l, Prec.atom),       sign,
                    (try self.expr(s, rn, tags)).text,
                }),
                .ty = .bool,
                .prec = Prec.compare,
            };
        }
        // Elsewhere Zig has made sure that the constant fits; a comparison takes any.
        if ((l.konst and l.value == null and r.ty == .int) or (r.konst and r.value == null and l.ty == .int)) {
            return self.gap("comparison with a constant of unknown value", node);
        }
        var a = l;
        var b = r;
        if (outside(l, r.ty) or outside(r, l.ty)) {
            a = try self.cast(l, Ty.i128_, node);
            b = try self.cast(r, Ty.i128_, node);
        } else if (l.ty == .optional or r.ty == .optional) {
            const to = if (l.ty == .optional) l.ty else r.ty;
            a = try self.coerce(l, to, node);
            b = try self.coerce(r, to, node);
        } else if (l.ty == .int and r.ty == .int and !l.ty.int.eql(r.ty.int)) {
            const p = types.Types.peer(l.ty, r.ty);
            const to = if (p.known()) p else Ty.i128_;
            a = try self.cast(l, to, node);
            b = try self.cast(r, to, node);
            if (l.ty.int.eql(to.int)) a = l;
            if (r.ty.int.eql(to.int)) b = r;
        } else {
            const p = types.Types.peer(l.ty, r.ty);
            a = try self.coerce(l, p, node);
            b = try self.coerce(r, p, node);
        }
        if (l.ty == .ptr and l.ty.ptr.size == .one) {
            return .{
                .text = try self.print("{s}core::ptr::eq({s}, {s})", .{ if (negate) "!" else "", a.text, b.text }),
                .ty = .bool,
                .prec = if (negate) Prec.unary else Prec.atom,
            };
        }
        if (l.ty == .param) {
            try self.bound(l.ty.param.name, if (sign[0] == '<' or sign[0] == '>') "PartialOrd" else "PartialEq");
        }
        // `x as T < y` would read as generics.
        const left = if (a.prec == Prec.cast)
            try self.print("({s})", .{a.text})
        else
            try self.wrap(a, Prec.compare + 1);
        return .{
            .text = try self.print("{s} {s} {s}", .{ left, sign, try self.wrap(b, Prec.compare + 1) }),
            .ty = .bool,
            .prec = Prec.compare,
        };
    }

    /// The variant an expression names, if it names one.
    fn enumName(self: *Converter, s: *Scope, node: Node.Index, inst: *Inst) Error!?[]const u8 {
        const tree = &s.file.tree;
        const name = switch (tree.nodeTag(node)) {
            .enum_literal => s.file.token(tree.nodeMainToken(node)),
            .field_access => blk: {
                const base, const token = tree.nodeData(node).node_and_token;
                if ((try self.types.of(s, base)) != .meta) return null;
                break :blk s.file.token(token);
            },
            else => return null,
        };
        return if (inst.decl.has(name)) name else null;
    }

    fn bound(self: *Converter, param: []const u8, text: []const u8) Error!void {
        try self.bounds.put(self.a, try self.print("{s}: {s}", .{ param, text }), {});
    }

    /// Untyped numbers below zero, or mixed with a named constant's own type, are written out.
    fn fold(self: *Converter, s: *Scope, node: Node.Index, l: Node.Index, r: Node.Index) Error!?X {
        const a = (try self.types.int(s, l)) orelse return null;
        const b = (try self.types.int(s, r)) orelse return null;
        if (a >= 0 and b >= 0 and s.file.tree.nodeTag(node) != .sub) return null;
        const lt = try self.types.of(s, l);
        const rt = try self.types.of(s, r);
        if (lt != .comptime_int or rt != .comptime_int) return null;
        const v = (try self.types.int(s, node)) orelse return null;
        if (a >= 0 and b >= 0 and v >= 0) return null;
        return .{
            .text = try self.print("{d}", .{v}),
            .ty = .comptime_int,
            .prec = if (v < 0) Prec.unary else Prec.atom,
        };
    }

    fn arithmetic(
        self: *Converter,
        s: *Scope,
        tag: Node.Tag,
        ln: Node.Index,
        rn: Node.Index,
        node: Node.Index,
        want: Ty,
    ) Error!X {
        if (try self.fold(s, node, ln, rn)) |x| return x;
        const w = inner(want);
        const l0 = try self.raw(s, ln, w);
        const shifting = tag == .shl or tag == .shr or tag == .shl_sat;
        if (shifting) {
            // The count has a type of its own; Zig and Blaze both trap when it is too large.
            var l = l0;
            if (l.ty == .comptime_int) {
                const both = try self.types.int(s, node);
                if (both == null and w == .int) {
                    l = .{
                        .text = try self.print("{s} as {s}", .{ try self.wrap(l, Prec.cast), try self.intText(w.int) }),
                        .ty = w,
                        .prec = Prec.cast,
                    };
                }
                if (both == null and w != .int) return self.gap("shift of an untyped number", node);
            }
            if (l.ty == .vector) return self.gap("vector arithmetic", node);
            if (l.ty != .int and l.ty != .comptime_int) return self.unresolved(l, "shift of unresolved type", node);
            if (tag == .shl_sat) return self.gap("saturating shift", node);
            const count = self.stripCast(s, rn);
            var r = try self.raw(s, count, Ty.u32_);
            if (!r.ty.known()) return self.unresolved(r, "shift by unresolved type", node);
            // The released compiler compares the count with the width in the count's own type, and 64 as u6 is 0.
            if (self.options.released and odd(r.ty)) r = try self.cast(r, Ty.u32_, node);
            // Dropping a checked cast keeps the trap only when the amount is checked at full width.
            const left = if (l.prec == Prec.cast) try self.print("({s})", .{l.text}) else try self.wrap(l, Prec.shift);
            return .{
                .text = try self.print("{s} {s} {s}", .{
                    left,                             if (tag == .shl) "<<" else ">>",
                    try self.wrap(r, Prec.shift + 1),
                }),
                .ty = l.ty,
                .prec = Prec.shift,
                .konst = l.konst,
            };
        }
        const r0 = try self.raw(s, rn, if (l0.ty == .int) l0.ty else w);
        if (!l0.ty.known()) return self.unresolved(l0, "arithmetic on unresolved type", node);
        if (!r0.ty.known()) return self.unresolved(r0, "arithmetic on unresolved type", node);
        if (l0.ty == .vector or r0.ty == .vector) return self.gap("vector arithmetic", node);
        if (l0.ty == .ptr) return self.gap("pointer arithmetic", node);
        const p = types.Types.peer(l0.ty, r0.ty);
        if (!p.known()) return self.gap("arithmetic on two integer types", node);
        const l = try self.coerce(l0, p, node);
        const r = try self.coerce(r0, p, node);
        const method: []const u8 = switch (tag) {
            .add_wrap => "wrapping_add",
            .sub_wrap => "wrapping_sub",
            .mul_wrap => "wrapping_mul",
            .add_sat => "saturating_add",
            .sub_sat => "saturating_sub",
            .mul_sat => "saturating_mul",
            else => "",
        };
        if (method.len != 0) {
            if (p == .comptime_int) return self.gap("wrapping arithmetic on untyped numbers", node);
            if (self.options.released and odd(p)) return self.gap("released: methods of odd-width integers", node);
            // A literal receiver has no type of its own.
            const left = if (l0.ty == .comptime_int and !l0.konst) (try self.cast(l0, p, node)) else l;
            return .{
                .text = try self.print("{s}.{s}({s})", .{ try self.wrap(left, Prec.atom), method, r.text }),
                .ty = p,
            };
        }
        const op: struct { []const u8, u8, []const u8 } = switch (tag) {
            .add => .{ "+", Prec.sum, "Add" },
            .sub => .{ "-", Prec.sum, "Sub" },
            .mul => .{ "*", Prec.product, "Mul" },
            .div => .{ "/", Prec.product, "Div" },
            .mod => .{ "%", Prec.product, "Rem" },
            .bit_and => .{ "&", Prec.bit_and, "BitAnd" },
            .bit_or => .{ "|", Prec.bit_or, "BitOr" },
            else => .{ "^", Prec.bit_xor, "BitXor" },
        };
        if (p == .param) {
            try self.bound(p.param.name, try self.print("core::ops::{s}<Output = {s}>", .{ op[2], p.param.name }));
        }
        return .{
            .text = try self.print("{s} {s} {s}", .{ try self.wrap(l, op[1]), op[0], try self.wrap(r, op[1] + 1) }),
            .ty = p,
            .prec = op[1],
            .konst = (l0.konst or r0.konst) and
                (l0.konst or l0.ty == .comptime_int) and
                (r0.konst or r0.ty == .comptime_int),
        };
    }

    /// `x` of `@intCast(x)`, `@as(u5, @intCast(x))`: a shift count needs no narrow type here.
    fn stripCast(self: *Converter, s: *Scope, node: Node.Index) Node.Index {
        const tree = &s.file.tree;
        var buffer: [2]Node.Index = undefined;
        const args = tree.builtinCallParams(&buffer, node) orelse return node;
        const name = s.file.token(tree.nodeMainToken(node));
        if (mem.eql(u8, name, "@intCast")) return args[0];
        if (mem.eql(u8, name, "@as") and args.len == 2) {
            const under = self.stripCast(s, args[1]);
            return if (under != args[1]) under else node;
        }
        return node;
    }

    fn catches(self: *Converter, s: *Scope, node: Node.Index, want: Ty) Error!X {
        const tree = &s.file.tree;
        const ln, const rn = tree.nodeData(node).node_and_node;
        const x = try self.raw(s, ln, .unknown);
        if (x.ty != .result) return self.unresolved(x, "`catch` of unresolved type", node);
        const ok = x.ty.result.ok.*;
        const token = tree.nodeMainToken(node) + 1;
        const sc = try self.types.scopeIn(s);
        var name: []const u8 = "_";
        if (tree.tokenTag(token) == .pipe) {
            name = try names.snake(self.a, s.file.token(token + 1));
            try sc.names.put(self.a, s.file.token(token + 1), .{ .ty = .{ .err = null } });
        }
        if (tree.nodeTag(rn) == .unreachable_literal) {
            return .{ .text = try self.print("{s}.unwrap()", .{try self.wrap(x, Prec.atom)}), .ty = ok };
        }
        const goal: Ty = if (want == .result) want.result.ok.* else want;
        const r = try self.raw(sc, rn, if (goal.known()) goal else ok);
        const fails = r.ty == .result or r.ty == .err;
        const to: Ty = if (fails)
            x.ty
        else if (goal == .int or goal == .float or goal == .optional)
            goal
        else if (r.ty == .null and ok != .optional)
            .{ .optional = x.ty.result.ok }
        else
            ok;
        const other = try self.coerce(r, to, node);
        const value: []const u8 = if (fails) "Ok(v)" else (try self.coerce(.{ .text = "v", .ty = ok }, to, node)).text;
        const body = if (ok == .void and other.ty == .void and mem.eql(u8, other.text, "{}")) "()" else other.text;
        return .{
            .text = try self.print("match {s} {{ Ok(v) => {s}, Err({s}) => {s} }}", .{ x.text, value, name, body }),
            .ty = to,
            .prec = Prec.block,
        };
    }

    // ---- control flow ----

    fn jump(self: *Converter, s: *Scope, node: Node.Index) Error!X {
        const tree = &s.file.tree;
        const label_token, const value = tree.nodeData(node).opt_token_and_opt_node;
        const label = if (label_token.unwrap()) |t| s.file.token(t) else "";
        const is_break = tree.nodeTag(node) == .@"break";
        var i = self.loops.items.len;
        const target = while (i > 0) {
            i -= 1;
            const l = self.loops.items[i];
            if (label.len != 0) {
                if (mem.eql(u8, l.label, label)) break l;
            } else if (l.kind == .loop) break l;
        } else return self.gap("jump out of a block that is not here", node);
        if (!is_break) {
            if (target.kind == .@"switch") {
                const x = try self.expr(s, value.unwrap().?, target.want);
                return .{
                    .text = try self.print("{{ {s}_at = {s}; continue '{s} }}", .{ target.step, x.text, target.label }),
                    .ty = .noreturn,
                    .prec = Prec.block,
                };
            }
            if (target.step.len != 0) {
                return .{ .text = try self.print("break '{s}", .{target.step}), .ty = .noreturn, .prec = Prec.jump };
            }
            return .{
                .text = if (label.len != 0) try self.print("continue '{s}", .{label}) else "continue",
                .ty = .noreturn,
                .prec = Prec.jump,
            };
        }
        const suffix = if (label.len != 0)
            try self.print(" '{s}", .{label})
        else if (target.label.len != 0 and target.step.len == 0 and target.want.known())
            try self.print(" '{s}", .{target.label})
        else
            "";
        const v = value.unwrap() orelse
            return .{ .text = try self.print("break{s}", .{suffix}), .ty = .noreturn, .prec = Prec.jump };
        const x = try self.expr(s, v, target.want);
        self.loops.items[i].given = types.Types.peer(target.given, x.ty);
        return .{ .text = try self.print("break{s} {s}", .{ suffix, x.text }), .ty = .noreturn, .prec = Prec.jump };
    }

    /// The type of a block, `if` or `switch` nobody wrote down: converts it once to see the
    /// values, and throws the text away.
    fn probe(self: *Converter, s: *Scope, node: Node.Index) Error!Ty {
        const gaps_before = self.gap_count;
        const final = self.final;
        const pending = self.pending.items.len;
        const steps = self.steps;
        const tried = self.tried;
        self.final = false;
        self.probing += 1;
        defer {
            self.final = final;
            self.gap_count = gaps_before;
            self.pending.items.len = pending;
            self.steps = steps;
            self.tried = tried;
            self.probing -= 1;
        }
        if (self.probing > 6) return .unknown;
        const x = try self.raw(s, node, .unknown);
        return if (x.ty == .noreturn) .unknown else x.ty;
    }

    fn blockValue(self: *Converter, s: *Scope, node: Node.Index, want: Ty) Error!X {
        const tree = &s.file.tree;
        const first = tree.firstToken(node);
        if (tree.tokenTag(first) != .identifier) {
            const text = try self.block(s, node, "");
            const ends = try self.diverges(s, node);
            return .{ .text = text, .ty = if (ends) .noreturn else .void, .prec = Prec.block };
        }
        const label = s.file.token(first);
        const t: Ty = if (want.known() or self.probing != 0) want else try self.probe(s, node);
        if (!t.known() and self.probing == 0) return self.gap("labelled block of unresolved type", node);
        try self.loops.append(self.a, .{ .label = label, .kind = .block, .want = t });
        const text = try self.block(s, node, "");
        const given = self.loops.pop().?.given;
        return .{
            .text = try self.print("'{s}: {s}", .{ label, text }),
            .ty = if (t.known()) t else given,
            .prec = Prec.block,
        };
    }

    fn diverges(self: *Converter, s: *Scope, node: Node.Index) Error!bool {
        const tree = &s.file.tree;
        var buffer: [2]Node.Index = undefined;
        switch (tree.nodeTag(node)) {
            .@"return", .@"break", .@"continue", .unreachable_literal => return true,
            .block, .block_semicolon, .block_two, .block_two_semicolon => {
                if (tree.tokenTag(tree.firstToken(node)) == .identifier) return false;
                const list = tree.blockStatements(&buffer, node).?;
                return list.len != 0 and (try self.diverges(s, list[list.len - 1]));
            },
            .@"if" => {
                const f = tree.fullIf(node).?;
                return (try self.diverges(s, f.ast.then_expr)) and
                    (try self.diverges(s, f.ast.else_expr.unwrap() orelse return false));
            },
            .@"switch", .switch_comma => {
                for (tree.fullSwitch(node).?.ast.cases) |c| {
                    if (!try self.diverges(s, tree.fullSwitchCase(c).?.ast.target_expr)) return false;
                }
                return true;
            },
            .while_simple => {
                const w = tree.fullWhile(node).?;
                return mem.eql(u8, s.file.text(w.ast.cond_expr), "true") and !self.mentions(node, .keyword_break);
            },
            .builtin_call_two => return mem.eql(u8, s.file.token(tree.nodeMainToken(node)), "@panic"),
            else => return false,
        }
    }

    fn mentions(self: *Converter, node: Node.Index, tag: zig.Token.Tag) bool {
        const tree = &self.file.tree;
        var t = tree.firstToken(node);
        const last = tree.lastToken(node);
        while (t <= last) : (t += 1) if (tree.tokenTag(t) == tag) return true;
        return false;
    }

    fn bindAround(self: *Converter, text: []const u8) Error![]const u8 {
        if (self.alloc_around.len == 0) return text;
        const t = try self.tab();
        const in = try mem.replaceOwned(u8, self.a, text, "\n", "\n    ");
        return self.print("{{\n{s}    with alloc = {s} {s}\n{s}}}", .{ t, self.alloc_around, in, t });
    }

    /// Statements in braces. `tail` is a line put last.
    fn block(self: *Converter, s: *Scope, node: Node.Index, tail: []const u8) Error![]const u8 {
        const tree = &s.file.tree;
        var buffer: [2]Node.Index = undefined;
        const list = tree.blockStatements(&buffer, node) orelse {
            self.indent += 1;
            defer self.indent -= 1;
            const text = try self.statement(s, node);
            const t = try self.tab();
            if (tail.len == 0) return self.print("{{\n{s}{s}\n{s}}}", .{ t, text, t[4..] });
            return self.print("{{\n{s}{s}\n{s}{s}\n{s}}}", .{ t, text, t, tail, t[4..] });
        };
        const sc = try self.types.scopeIn(s);
        const last = tree.lastToken(node);
        return self.statementList(sc, list, if (list.len != 0) tree.firstToken(list[0]) - 1 else last - 1, last, tail);
    }

    /// `const a = arena.allocator();`: the head of a `with` and the name it binds.
    fn binding(self: *Converter, s: *Scope, node: Node.Index) Error!?[2][]const u8 {
        const v = s.file.tree.fullVarDecl(node) orelse return null;
        const init = v.ast.init_node.unwrap() orelse return null;
        if (!self.isAllocator(try self.types.varType(s, v, null))) return null;
        const x = try self.raw(s, init, .unknown);
        const name = s.file.token(v.ast.mut_token + 1);
        const text = try names.snake(self.a, name);
        try s.names.put(self.a, name, .{ .ty = x.ty, .is_allocator = true, .text = text });
        return .{ try self.print("with {s} = {s}", .{ text, x.text }), text };
    }

    fn statementList(
        self: *Converter,
        sc: *Scope,
        list: []const Node.Index,
        from: Ast.TokenIndex,
        last: Ast.TokenIndex,
        tail: []const u8,
    ) Error![]const u8 {
        const s = sc;
        const tree = &s.file.tree;
        self.indent += 1;
        const t = try self.tab();
        var out: ArrayList(u8) = .empty;
        var after = from;
        const outer_alloc = self.alloc_name;
        defer self.alloc_name = if (self.alloc_around.len != 0 and outer_alloc.len == 0)
            self.alloc_around
        else
            outer_alloc;
        for (list, 0..) |st, at| {
            const first = tree.firstToken(st);
            try self.comments(&out, s.file, after, first, t, out.items.len == 0);
            if (try self.binding(sc, st)) |head| {
                // The binding covers the rest of the block, so the rest moves inside it.
                self.alloc_name = head[1];
                const rest = try self.statementList(sc, list[at + 1 ..], tree.lastToken(st) + 1, last, tail);
                try out.print(self.a, "{s}{s} {s}\n", .{ t, head[0], rest });
                self.indent -= 1;
                return self.print("{{\n{s}{s}}}", .{ out.items, t[4..] });
            }
            const text = try self.statement(sc, st);
            if (text.len != 0) try out.print(self.a, "{s}{s}\n", .{ t, text });
            after = tree.lastToken(st);
            if (tree.tokenTag(after + 1) == .semicolon) after += 1;
        }
        try self.comments(&out, s.file, after, last, t, true);
        if (tail.len != 0) try out.print(self.a, "{s}{s}\n", .{ t, tail });
        self.indent -= 1;
        if (out.items.len == 0) return "{}";
        return self.print("{{\n{s}{s}}}", .{ out.items, t[4..] });
    }

    /// The comments between two tokens, and one blank line where the source has any.
    fn comments(
        self: *Converter,
        out: *ArrayList(u8),
        file: *File,
        from: Ast.TokenIndex,
        to: Ast.TokenIndex,
        t: []const u8,
        first: bool,
    ) Error!void {
        const tree = &file.tree;
        const start = tree.tokenStart(from) + file.token(from).len;
        const end = tree.tokenStart(to);
        if (end <= start) return;
        var it = mem.splitScalar(u8, tree.source[start..end], '\n');
        var n: usize = 0;
        var blank = false;
        while (it.next()) |line| : (n += 1) {
            const at = mem.indexOf(u8, line, "//") orelse {
                if (n > 0 and mem.trim(u8, line, " \t\r").len == 0 and it.peek() != null) blank = true;
                continue;
            };
            const text = mem.trimEnd(u8, line[at..], " \r");
            if (mem.startsWith(u8, text, "///") or mem.startsWith(u8, text, "//!")) continue;
            if (n == 0 and out.items.len != 0 and out.items[out.items.len - 1] == '\n') {
                out.items.len -= 1;
                try out.print(self.a, " {s}\n", .{text});
                continue;
            }
            if (blank and !(first and out.items.len == 0)) try out.append(self.a, '\n');
            blank = false;
            try out.print(self.a, "{s}{s}\n", .{ t, text });
        }
        if (blank and !first) try out.append(self.a, '\n');
    }

    fn statement(self: *Converter, s: *Scope, node: Node.Index) Error![]const u8 {
        const file = s.file;
        const tree = &file.tree;
        const data = tree.nodeData(node);
        const tag = tree.nodeTag(node);
        if (tree.fullVarDecl(node)) |v| return self.local(s, v, node);
        switch (tag) {
            .@"defer", .@"errdefer" => if (try self.freesList(s, data.node))
                return ""
            else if (tag == .@"defer")
                return self.print("defer {s}", .{try self.block(s, data.node, "")})
            else
                return self.print("errdefer {s}", .{try self.block(s, data.node, "")}),
            .assign => {
                const l, const r = data.node_and_node;
                if (tree.nodeTag(l) == .identifier and mem.eql(u8, file.text(l), "_")) {
                    const x = try self.raw(s, r, .unknown);
                    return self.print("let _ = {s};", .{x.text});
                }
                if (try self.shortened(s, l)) |list| {
                    const x = try self.expr(s, r, Ty.usize_);
                    return self.print("{{ let n = {s}; assert!(n <= {s}.len()); {s}.truncate(n); }}", .{
                        x.text,
                        list,
                        list,
                    });
                }
                const to = try self.raw(s, l, .unknown);
                if (tree.nodeTag(r) == .identifier and mem.eql(u8, file.text(r), undefined_word)) {
                    return self.print("// {s} = undefined;", .{file.text(l)});
                }
                if (!to.ty.known()) {
                    return self.print("{s};", .{(try self.unresolved(to, "assignment to unresolved type", node)).text});
                }
                const x = try self.expr(s, r, to.ty);
                return self.print("{s} = {s};", .{ to.text, x.text });
            },
            .assign_add,
            .assign_sub,
            .assign_mul,
            .assign_div,
            .assign_mod,
            .assign_bit_and,
            .assign_bit_or,
            .assign_bit_xor,
            .assign_shl,
            .assign_shr,
            .assign_add_wrap,
            .assign_sub_wrap,
            .assign_mul_wrap,
            .assign_add_sat,
            .assign_sub_sat,
            .assign_mul_sat,
            => {
                const l, const r = data.node_and_node;
                if (try self.shortened(s, l)) |list| {
                    if (tag != .assign_sub) {
                        return self.print("{s};", .{(try self.gap("list grown through its length", node)).text});
                    }
                    const x = try self.expr(s, r, Ty.usize_);
                    return self.print("{s}.truncate({s}.len() - {s});", .{
                        list,
                        list,
                        try self.wrap(x, Prec.product),
                    });
                }
                const to = try self.raw(s, l, .unknown);
                const op: struct { Node.Tag, []const u8 } = switch (tag) {
                    .assign_add => .{ .add, "+=" },
                    .assign_sub => .{ .sub, "-=" },
                    .assign_mul => .{ .mul, "*=" },
                    .assign_div => .{ .div, "/=" },
                    .assign_mod => .{ .mod, "%=" },
                    .assign_bit_and => .{ .bit_and, "&=" },
                    .assign_bit_or => .{ .bit_or, "|=" },
                    .assign_bit_xor => .{ .bit_xor, "^=" },
                    .assign_shl => .{ .shl, "<<=" },
                    .assign_shr => .{ .shr, ">>=" },
                    .assign_add_wrap => .{ .add_wrap, "" },
                    .assign_sub_wrap => .{ .sub_wrap, "" },
                    .assign_mul_wrap => .{ .mul_wrap, "" },
                    .assign_add_sat => .{ .add_sat, "" },
                    .assign_sub_sat => .{ .sub_sat, "" },
                    else => .{ .mul_sat, "" },
                };
                if (!to.ty.known()) {
                    return self.print("{s};", .{(try self.unresolved(to, "assignment to unresolved type", node)).text});
                }
                if (op[1].len == 0) {
                    // The place is written twice, so it must be free of effects.
                    if (self.mentions(l, .l_paren)) {
                        return self.print("{s};", .{(try self.gap(
                            "wrapping assignment to a computed place",
                            node,
                        )).text});
                    }
                    const x = try self.arithmetic(s, op[0], l, r, node, to.ty);
                    return self.print("{s} = {s};", .{ to.text, x.text });
                }
                const shifting = op[0] == .shl or op[0] == .shr;
                const x = if (shifting) blk: {
                    const x = try self.raw(s, self.stripCast(s, r), Ty.u32_);
                    break :blk if (self.options.released and odd(x.ty)) try self.cast(x, Ty.u32_, node) else x;
                } else try self.expr(s, r, to.ty);
                return self.print("{s} {s} {s};", .{ to.text, op[1], x.text });
            },
            .assign_destructure => {
                const full = tree.assignDestructure(node);
                const x = try self.raw(s, full.ast.value_expr, .unknown);
                if (x.ty != .tuple or x.ty.tuple.len != full.ast.variables.len) {
                    return self.print("{s};", .{(try self.unresolved(
                        x,
                        "destructuring of unresolved type",
                        node,
                    )).text});
                }
                var out: ArrayList(u8) = .empty;
                for (full.ast.variables, x.ty.tuple, 0..) |v, t, i| {
                    if (i != 0) try out.appendSlice(self.a, ", ");
                    const d = tree.fullVarDecl(v) orelse
                        return self.print("{s};", .{(try self.gap("destructuring into existing places", node)).text});
                    const name = file.token(d.ast.mut_token + 1);
                    const mutable = tree.tokenTag(d.ast.mut_token) == .keyword_var;
                    try s.names.put(self.a, name, .{ .ty = t, .mutable = mutable });
                    try out.print(self.a, "{s}{s}", .{ if (mutable) mut_word else "", try names.snake(self.a, name) });
                }
                return self.print("let ({s}) = {s};", .{ out.items, x.text });
            },
            .if_simple, .@"if" => {
                const x = try self.ifs(s, node, .void, true);
                return x.text;
            },
            .@"switch", .switch_comma => return (try self.switches(s, node, .void, true)).text,
            .while_simple, .while_cont, .@"while" => return (try self.whiles(s, node, .void)).text,
            .for_simple, .@"for" => return (try self.fors(s, node, .void)).text,
            .block, .block_semicolon, .block_two, .block_two_semicolon => return (try self.blockValue(
                s,
                node,
                .void,
            )).text,
            else => {
                const x = try self.raw(s, node, .void);
                return self.print("{s};", .{x.text});
            },
        }
    }

    /// The list of `list.items.len`, as the target of an assignment.
    fn shortened(self: *Converter, s: *Scope, node: Node.Index) Error!?[]const u8 {
        const tree = &s.file.tree;
        if (tree.nodeTag(node) != .field_access) return null;
        const items, const len = tree.nodeData(node).node_and_token;
        if (tree.nodeTag(items) != .field_access or
            !mem.eql(u8, s.file.token(len), "len") or
            self.mentions(items, .l_paren))
        {
            return null;
        }
        const list, const name = tree.nodeData(items).node_and_token;
        if (!mem.eql(u8, s.file.token(name), "items") or self.held(try self.types.of(s, list)) != .vec) return null;
        return try self.wrap(try self.raw(s, list, .unknown), Prec.atom);
    }

    /// `defer list.deinit(gpa)` of a local list: dropping it does that, moved or not.
    fn freesList(self: *Converter, s: *Scope, node: Node.Index) Error!bool {
        const tree = &s.file.tree;
        var buffer: [1]Node.Index = undefined;
        const c = tree.fullCall(&buffer, node) orelse return false;
        if (tree.nodeTag(c.ast.fn_expr) != .field_access) return false;
        const base, const name = tree.nodeData(c.ast.fn_expr).node_and_token;
        if (!mem.eql(u8, s.file.token(name), "deinit") or tree.nodeTag(base) != .identifier) return false;
        return switch (try self.types.lookup(s, s.file.token(tree.nodeMainToken(base)))) {
            .local => |l| (self.held(l.ty) != null or self.isArena(l.ty)) and l.ty != .ptr and !l.is_param,
            else => false,
        };
    }

    fn local(self: *Converter, s: *Scope, v: Ast.full.VarDecl, node: Node.Index) Error![]const u8 {
        const tree = &s.file.tree;
        const name = s.file.token(v.ast.mut_token + 1);
        const mutable = tree.tokenTag(v.ast.mut_token) == .keyword_var;
        const init = v.ast.init_node.unwrap() orelse
            return self.print("{s};", .{(try self.gap("extern variable", node)).text});
        const declared: Ty = if (v.ast.type_node.unwrap()) |t| try self.types.eval(s, t) else .unknown;
        const found = try self.types.varType(s, v, if (self.here) |h| h.decl else null);
        if (found == .meta) {
            try s.names.put(self.a, name, .{ .ty = found });
            if (found.meta.* == .inst and found.meta.inst.decl.file == self.file and !found.meta.inst.decl.emitted) {
                try self.pending.append(self.a, found.meta.inst);
            }
            return "";
        }
        if (found == .func) {
            try s.names.put(self.a, name, .{ .ty = found });
            return "";
        }
        if (v.comptime_token != null) return self.print("{s};", .{(try self.gap("comptime var", node)).text});
        const label = try names.snake(self.a, name);
        const word: []const u8 = if (mutable) "let mut" else "let";
        return blk: {
            if (v.ast.type_node.unwrap()) |t| {
                if (!declared.known()) {
                    break :blk try self.print("{s} {s}: {s} = {s};", .{
                        word,                             label,
                        try self.tyText(.unknown, "", t), "_",
                    });
                }
                const to = if (declared == .array and declared.array.len == null) found else declared;
                const x = try self.expr(s, init, to);
                try s.names.put(self.a, name, .{ .ty = to, .mutable = mutable });
                break :blk try self.print("{s} {s}: {s} = {s};", .{ word, label, try self.tyText(to, "", t), x.text });
            }
            // `const x = a orelse return b;`
            if (tree.nodeTag(init) == .@"orelse" and try self.diverges(s, tree.nodeData(init).node_and_node[1])) {
                const l, const r = tree.nodeData(init).node_and_node;
                const x = try self.raw(s, l, .unknown);
                if (x.ty == .optional) {
                    const other = try self.block(s, r, "");
                    try s.names.put(self.a, name, .{ .ty = x.ty.optional.*, .mutable = mutable });
                    // `}` before `else` does not parse.
                    const value = if (mem.endsWith(u8, x.text, "}")) try self.print("({s})", .{x.text}) else x.text;
                    break :blk try self.print("let Some({s}{s}) = {s} else {s};", .{
                        if (mutable) mut_word else "", label, value,
                        other,
                    });
                }
            }
            const x = try self.raw(s, init, .unknown);
            if (x.ty == .array and
                (x.ty.array.child.* == .int or
                    x.ty.array.child.* == .float or
                    x.ty.array.child.* == .optional or
                    try self.borrows(x.ty.array.child.*)) and
                !isItems(x.ty))
            {
                // Its numbers would otherwise be `i32`, and its strings of one length.
                try s.names.put(self.a, name, .{ .ty = x.ty, .mutable = mutable });
                break :blk try self.print("{s} {s}: {s} = {s};", .{
                    word,   label, try self.tyText(x.ty, "", node),
                    x.text,
                });
            }
            if (isItems(x.ty)) {
                const items: Ty = .{ .ptr = .{ .child = x.ty.array.child, .size = .slice, .is_const = true } };
                try s.names.put(self.a, name, .{ .ty = items, .mutable = mutable });
                break :blk try self.print("{s} {s} = &{s};", .{ word, label, x.text });
            }
            const ty = x.ty;
            try s.names.put(self.a, name, .{
                .ty = ty,
                .mutable = mutable,
                .why = if (ty.known()) "" else try self.types.cause(s, init),
            });
            if (ty == .comptime_int or ty == .comptime_float) {
                const n = try self.types.int(s, init);
                break :blk try self.print("{s} {s}: {s} = {s};", .{ word, label, numberType(ty, n), x.text });
            }
            if (!ty.known()) _ = try self.unresolved(x, "local of unresolved type", node);
            break :blk try self.print("{s} {s} = {s};", .{ word, label, x.text });
        };
    }

    fn numberType(t: Ty, value: ?i128) []const u8 {
        if (t == .comptime_float) return "f64";
        const v = value orelse return usize_word;
        return if (v < 0) "i64" else if (v > std.math.maxInt(u64)) "u128" else usize_word;
    }

    /// Binds `|x|` of an optional or error union. Returns the pattern's name.
    fn capture(self: *Converter, sc: *Scope, token: Ast.TokenIndex, t: Ty, by_ref: bool) Error![]const u8 {
        const tree = &sc.file.tree;
        const star = tree.tokenTag(token) == .asterisk;
        const name = sc.file.token(if (star) token + 1 else token);
        if (mem.eql(u8, name, "_")) return "_";
        const out = try names.snake(self.a, name);
        var l: types.Local = .{ .ty = t };
        if (star) {
            l.ty = .{ .ptr = .{ .child = try self.types.new(t), .size = .one, .is_const = false } };
        } else if (by_ref) l.text = try self.print("*{s}", .{out});
        try sc.names.put(self.a, name, l);
        return out;
    }

    fn arm(self: *Converter, s: *Scope, node: Node.Index, want: Ty, stmt: bool, given: *Ty) Error![]const u8 {
        if (stmt) return self.block(s, node, "");
        if (blockLike(&s.file.tree, node)) {
            const x = try self.expr(s, node, want);
            given.* = types.Types.peer(given.*, x.ty);
            return x.text;
        }
        self.indent += 1;
        const x = try self.expr(s, node, want);
        given.* = types.Types.peer(given.*, x.ty);
        const t = try self.tab();
        self.indent -= 1;
        if (mem.indexOfScalar(u8, x.text, '\n') == null) return self.print("{{ {s} }}", .{x.text});
        return self.print("{{\n{s}{s}\n{s}}}", .{ t, x.text, t[4..] });
    }

    fn blockLike(tree: *const Ast, node: Node.Index) bool {
        return switch (tree.nodeTag(node)) {
            .block, .block_semicolon, .block_two, .block_two_semicolon => tree.tokenTag(tree.firstToken(node)) ==
                .l_brace,
            else => false,
        };
    }

    fn ifs(self: *Converter, s: *Scope, node: Node.Index, want0: Ty, stmt: bool) Error!X {
        const tree = &s.file.tree;
        const full = tree.fullIf(node).?;
        const other = full.ast.else_expr.unwrap();
        const want: Ty = if (stmt)
            .void
        else if (want0.known() or self.probing != 0)
            want0
        else
            try self.probe(s, node);
        var given: Ty = .noreturn;
        const sc = try self.types.scopeIn(s);
        const ec = try self.types.scopeIn(s);
        var head: []const u8 = undefined;
        var else_head: []const u8 = "else";
        if (full.payload_token) |token| {
            const x = try self.raw(s, full.ast.cond_expr, .unknown);
            const star = tree.tokenTag(token) == .asterisk;
            switch (x.ty) {
                .optional => |child| {
                    const is_ptr = child.* == .ptr;
                    const by_ref = !star and
                        !try self.copies(child.*) and
                        !is_ptr and
                        isPlace(tree, full.ast.cond_expr);
                    const deref = !star and is_ptr and !child.ptr.is_const and isPlace(tree, full.ast.cond_expr);
                    const p = try self.capture(sc, token, child.*, by_ref);
                    head = try self.print("if let Some({s}) = {s}{s}{s}", .{
                        p,
                        if (star) mut_ref else if (by_ref) "&" else "",
                        try self.condition(x),
                        if (deref) ".as_deref_mut()" else "",
                    });
                },
                .result => |r| {
                    if (other == null and full.error_token == null) {
                        return self.gap("`if` on an error union without `else`", node);
                    }
                    const p = try self.capture(sc, token, r.ok.*, false);
                    const e = if (full.error_token) |t| try self.capture(ec, t, .{ .err = r.set.err }, false) else "_";
                    const then = try self.arm(sc, full.ast.then_expr, want, stmt, &given);
                    const alt = try self.arm(ec, other.?, want, stmt, &given);
                    return .{
                        .text = try self.print("match {s} {{ Ok({s}) => {s}, Err({s}) => {s} }}", .{
                            x.text,
                            p,
                            then,
                            e,
                            alt,
                        }),
                        .ty = if (want.known()) want else given,
                        .prec = Prec.block,
                    };
                },
                else => {
                    const g = try self.unresolved(x, "`if` capture of unresolved type", node);
                    return .{ .text = if (stmt) try self.print("{s};", .{g.text}) else g.text };
                },
            }
        } else if (full.error_token != null) {
            const g = try self.gap("`if` with only an error capture", node);
            return .{ .text = if (stmt) try self.print("{s};", .{g.text}) else g.text };
        } else {
            const x = try self.expr(s, full.ast.cond_expr, .bool);
            head = try self.print("if {s}", .{try self.condition(x)});
            _ = &else_head;
        }
        if (!stmt and !want.known() and self.probing == 0) return self.gap("`if` value of unresolved type", node);
        const then = try self.arm(sc, full.ast.then_expr, want, stmt, &given);
        const ends = other != null and (try self.diverges(s, full.ast.then_expr)) and (try self.diverges(s, other.?));
        const o = other orelse
            return .{ .text = try self.print("{s} {s}", .{ head, then }), .ty = .void, .prec = Prec.block };
        const chain = switch (tree.nodeTag(o)) {
            .if_simple, .@"if" => blk: {
                const x = try self.ifs(ec, o, want, stmt);
                given = types.Types.peer(given, x.ty);
                break :blk if (mem.startsWith(u8, x.text, "if ")) x.text else try self.print("{{ {s} }}", .{x.text});
            },
            else => try self.arm(ec, o, want, stmt, &given),
        };
        return .{
            .text = try self.print("{s} {s} {s} {s}", .{ head, then, else_head, chain }),
            .ty = if (ends) .noreturn else if (want.known()) want else given,
            .prec = Prec.block,
        };
    }

    /// A struct literal in a condition would end it.
    fn condition(self: *Converter, x: X) Error![]const u8 {
        return if (mem.indexOf(u8, x.text, " { ") != null and
            !mem.startsWith(u8, x.text, "matches!") and
            !mem.startsWith(u8, x.text, "!matches!")) self.print("({s})", .{x.text}) else x.text;
    }

    fn isPlace(tree: *const Ast, node: Node.Index) bool {
        return switch (tree.nodeTag(node)) {
            .identifier, .deref => true,
            .field_access, .unwrap_optional => isPlace(tree, tree.nodeData(node).node_and_token[0]),
            .array_access => isPlace(tree, tree.nodeData(node).node_and_node[0]),
            else => false,
        };
    }

    fn whiles(self: *Converter, s: *Scope, node: Node.Index, want: Ty) Error!X {
        const tree = &s.file.tree;
        const full = tree.fullWhile(node).?;
        if (full.inline_token != null) return self.gapStatement("inline while", node, want);
        const label = if (full.label_token) |t| s.file.token(t) else "";
        const sc = try self.types.scopeIn(s);
        var head: []const u8 = undefined;
        if (full.payload_token) |token| {
            const x = try self.raw(s, full.ast.cond_expr, .unknown);
            if (x.ty != .optional) {
                return self.gapStatement(
                    if (x.ty == .result) "`while` on an error union" else "`while` capture of unresolved type",
                    node,
                    want,
                );
            }
            const star = tree.tokenTag(token) == .asterisk;
            head = try self.print("while let Some({s}) = {s}{s}", .{
                try self.capture(sc, token, x.ty.optional.*, false),
                if (star) mut_ref else "",
                try self.condition(x),
            });
        } else {
            const x = try self.expr(s, full.ast.cond_expr, .bool);
            head = if (mem.eql(u8, x.text, "true")) "loop" else try self.print("while {s}", .{try self.condition(x)});
        }
        const other = full.ast.else_expr.unwrap();
        return self.loop(s, sc, node, head, label, full.ast.then_expr, full.ast.cont_expr.unwrap(), other, want);
    }

    fn gapStatement(self: *Converter, what: []const u8, node: Node.Index, want: Ty) Error!X {
        const g = try self.gap(what, node);
        return if (want == .void) .{ .text = try self.print("{s};", .{g.text}) } else g;
    }

    fn loop(
        self: *Converter,
        s: *Scope,
        sc: *Scope,
        node: Node.Index,
        head: []const u8,
        label0: []const u8,
        body: Node.Index,
        step: ?Node.Index,
        other: ?Node.Index,
        want: Ty,
    ) Error!X {
        var label = label0;
        const valued = other != null and want != .void;
        if (valued and !want.known()) return self.gap("loop value of unresolved type", node);
        // `else` runs when no `break` left the loop, so both leave a labelled block.
        const around = other != null;
        self.steps += 1;
        const mine = self.steps;
        if (around and label.len == 0) label = try self.print("found{d}", .{mine});
        const stepping = step != null and self.mentions(body, .keyword_continue);
        try self.loops.append(self.a, .{
            .kind = .loop,
            .label = label,
            .step = if (stepping) try self.print("step{d}", .{mine}) else "",
            .want = if (valued) want else if (around) .void else .unknown,
        });
        if (around) self.indent += 1;
        const step_text = if (step) |n| try self.statement(sc, n) else "";
        const text = if (stepping) blk: {
            self.indent += 1;
            const in = try self.block(sc, body, "");
            const t = try self.tab();
            self.indent -= 1;
            break :blk try self.print("{{\n{s}'step{d}: {s}\n{s}{s}\n{s}}}", .{ t, mine, in, t, step_text, t[4..] });
        } else try self.block(sc, body, step_text);
        const t = try self.tab();
        if (around) self.indent -= 1;
        _ = self.loops.pop();
        if (!around) {
            return .{
                .text = try self.print("{s}{s} {s}", .{
                    if (label.len != 0) try self.print("'{s}: ", .{label}) else "",
                    head,
                    text,
                }),
                .ty = if (mem.eql(u8, head, "loop") and !self.mentions(body, .keyword_break)) .noreturn else .void,
                .prec = Prec.block,
            };
        }
        const last = if (valued) (try self.expr(s, other.?, want)).text else try self.statement(s, other.?);
        return .{
            .text = try self.print("'{s}: {{\n{s}{s} {s}\n{s}{s}\n{s}}}", .{ label, t, head, text, t, last, t[4..] }),
            .ty = if (valued) want else .void,
            .prec = Prec.block,
        };
    }

    fn fors(self: *Converter, s: *Scope, node: Node.Index, want: Ty) Error!X {
        const tree = &s.file.tree;
        const full = tree.fullFor(node).?;
        if (full.inline_token != null) {
            var buffer: [2]Node.Index = undefined;
            const literal = tree.fullArrayInit(&buffer, full.ast.inputs[0]) != null;
            return self.gapStatement(
                if (literal) "inline for over literal rows" else "inline for over fields or types",
                node,
                want,
            );
        }
        const label = if (full.label_token) |t| s.file.token(t) else "";
        const sc = try self.types.scopeIn(s);
        var token = full.payload_token;
        var iter: []const u8 = "";
        var pat: []const u8 = "";
        var plain = true;
        var lists: usize = 0;
        for (full.ast.inputs) |input| {
            if (tree.nodeTag(input) != .for_range) {
                lists += 1;
                plain = plain and simple(tree, input);
            }
        }
        // Lists that are computed are computed once, before their lengths are compared.
        const named = lists > 1 and !plain;
        var before: ArrayList(u8) = .empty;
        var given: ArrayList(u8) = .empty;
        var taken: ArrayList(u8) = .empty;
        for (full.ast.inputs, 0..) |input, i| {
            const star = tree.tokenTag(token) == .asterisk;
            const name_token = if (star) token + 1 else token;
            const name = s.file.token(name_token);
            const out = if (mem.eql(u8, name, "_")) "_" else try names.snake(self.a, name);
            defer token = name_token + 2;
            var one: []const u8 = undefined;
            var bind: []const u8 = out;
            var counter = false;
            if (tree.nodeTag(input) == .for_range) {
                const a, const b = tree.nodeData(input).node_and_opt_node;
                const from = try self.indexText(s, a);
                counter = b == .none and mem.eql(u8, from, "0");
                one = if (b.unwrap()) |e| blk: {
                    const to = try self.indexText(s, e);
                    // Two literals would count in `i32`.
                    const bare = mem.indexOfNone(u8, from, "0123456789") == null and
                        mem.indexOfNone(u8, to, "0123456789") == null and
                        !mem.eql(u8, name, "_");
                    break :blk try self.print("{s}{s}..{s}", .{ from, if (bare) usize_word else "", to });
                } else try self.print("{s}..", .{from});
                try sc.names.put(self.a, name, .{ .ty = Ty.usize_ });
            } else {
                const x = try self.raw(s, input, .unknown);
                const child = x.ty.element();
                if (!child.known()) {
                    const g = try self.unresolved(x, "`for` over unresolved type", node);
                    return .{ .text = if (want == .void) try self.print("{s};", .{g.text}) else g.text };
                }
                var over = x.text;
                if (over[0] == '&' and !star) over = if (mem.startsWith(u8, over, mut_ref)) over[5..] else over[1..];
                if (star and mem.startsWith(u8, over, mut_ref)) over = over[5..];
                // A method call reaches through references by itself.
                if (x.prec == Prec.unary and over[0] == '*' and mem.indexOfScalar(u8, over, ' ') == null) {
                    over = over[1..];
                }
                if (x.prec < Prec.unary or mem.indexOfScalar(u8, over, ' ') != null and over[0] != '[') {
                    over = try self.wrap(
                        .{ .text = over, .prec = if (x.prec < Prec.unary) x.prec else Prec.atom },
                        Prec.atom,
                    );
                }
                if (mem.endsWith(u8, over, "[..]")) over = over[0 .. over.len - 4];
                var literal: [2]Node.Index = undefined;
                // The items of a list written in place are strings of several lengths.
                // And its numbers have the type Zig gave them, not the one their use suggests.
                if (x.ty == .array and
                    tree.fullArrayInit(&literal, input) != null and
                    (child == .int or child == .float or try self.borrows(child)))
                {
                    over = try self.print("{{ let rows: {s} = {s}; rows }}", .{
                        try self.tyText(x.ty, "", node),
                        over,
                    });
                }
                if (named) {
                    try given.print(self.a, "{s}{s}, ", .{
                        if (x.ty == .ptr) "" else if (star) mut_ref else "&",
                        if (x.ty == .ptr) x.text else try self.wrap(x, Prec.unary),
                    });
                    try taken.print(self.a, "list{d}, ", .{i});
                    over = try self.print("list{d}", .{i});
                }
                one = try self.print("{s}.{s}()", .{ over, if (star) "iter_mut" else "iter" });
                if (star) {
                    try sc.names.put(self.a, name, .{ .ty = .{ .ptr = .{
                        .child = try self.types.new(child),
                        .size = .one,
                        .is_const = false,
                    } } });
                } else if (try self.copies(child)) {
                    if (out[0] != '_' or out.len > 1) bind = try self.print("&{s}", .{out});
                    try sc.names.put(self.a, name, .{ .ty = child });
                } else try sc.names.put(self.a, name, .{ .ty = child, .text = try self.print("*{s}", .{out}) });
            }
            if (i == 0) {
                iter = one;
                pat = bind;
            } else if (i == 1 and counter) {
                iter = try self.print("{s}.enumerate()", .{iter});
                pat = try self.print("({s}, {s})", .{ bind, pat });
            } else {
                if (tree.nodeTag(full.ast.inputs[0]) == .for_range) iter = try self.print("({s})", .{iter});
                if (tree.nodeTag(input) != .for_range) {
                    // Zig traps on unequal lengths, `zip` stops at the shorter.
                    if (tree.nodeTag(full.ast.inputs[0]) == .for_range) {
                        return self.gapStatement("`for` over a range, then a list", node, want);
                    }
                    if (named) {
                        try before.print(self.a, "assert_eq!(list0.len(), list{d}.len()); ", .{i});
                        iter = try self.print("{s}.zip({s})", .{ iter, one });
                    } else iter = try self.print("{s}.zip({{ assert_eq!({s}.len(), {s}.len()); {s} }})", .{
                        iter,
                        (try self.raw(s, full.ast.inputs[0], .unknown)).text,
                        (try self.raw(s, input, .unknown)).text,
                        one,
                    });
                } else iter = try self.print("{s}.zip({s})", .{ iter, one });
                pat = try self.print("({s}, {s})", .{ pat, bind });
            }
        }
        // What a `match` looks at lives as long as the loop, a `let` in a block does not.
        if (named) {
            iter = try self.print("match ({s}) {{ ({s}) => {{ {s}{s} }} }}", .{
                given.items[0 .. given.items.len - 2], taken.items[0 .. taken.items.len - 2],
                before.items,                          iter,
            });
        }
        return self.loop(
            s,
            sc,
            node,
            try self.print("for {s} in {s}", .{ pat, iter }),
            label,
            full.ast.then_expr,
            null,
            full.ast.else_expr.unwrap(),
            want,
        );
    }

    fn switches(self: *Converter, s: *Scope, node: Node.Index, want0: Ty, stmt: bool) Error!X {
        const tree = &s.file.tree;
        const full = tree.fullSwitch(node).?;
        const x = try self.raw(s, full.ast.condition, .unknown);
        if (x.ty == .meta) return self.gapStatement("switch over a type", node, if (stmt) .void else .unknown);
        if (!x.ty.known()) {
            const g = try self.unresolved(x, "switch over unresolved type", node);
            return .{ .text = if (stmt) try self.print("{s};", .{g.text}) else g.text };
        }
        const want: Ty = if (stmt)
            .void
        else if (want0.known() or self.probing != 0)
            want0
        else
            try self.probe(s, node);
        if (!want.known() and self.probing == 0) return self.gap("switch value of unresolved type", node);
        var given: Ty = .noreturn;
        const t = x.ty.place();
        const u: ?*Inst = if (t == .inst and t.inst.decl.kind == .@"union") t.inst else null;
        if (u != null and !u.?.decl.tagged) {
            return self.gapStatement("switch over a bare union", node, if (stmt) .void else .unknown);
        }
        var by_ref = false;
        var writes = false;
        for (full.ast.cases) |c| {
            const case = tree.fullSwitchCase(c).?;
            const token = case.payload_token orelse continue;
            if (tree.tokenTag(token) == .asterisk) {
                writes = true;
                by_ref = true;
            }
            if (u) |inst| {
                for (case.ast.values) |v| {
                    if (try self.enumName(s, v, inst)) |name| {
                        if (try self.types.fieldType(inst, name)) |f| {
                            if (!try self.copies(f)) by_ref = true;
                        }
                    }
                }
            }
        }
        const label = if (full.label_token) |tok| s.file.token(tok) else "";
        self.steps += 1;
        const state = try self.print("switch{d}", .{self.steps});
        if (label.len != 0) {
            if (by_ref) {
                return self.gapStatement("labelled switch that borrows its value", node, if (stmt) .void else .unknown);
            }
            try self.loops.append(self.a, .{ .label = label, .kind = .@"switch", .want = x.ty, .step = state });
        }
        defer if (label.len != 0) {
            _ = self.loops.pop();
        };
        var out: ArrayList(u8) = .empty;
        const scrutinee = if (label.len != 0)
            try self.print("{s}_at", .{state})
        else if (by_ref)
            try self.print("&{s}{s}", .{ if (writes) mut_word else "", try self.wrap(x, Prec.unary) })
        else if (x.ty == .ptr)
            try self.print("*{s}", .{try self.wrap(x, Prec.unary)})
        else
            x.text;
        if (label.len != 0) self.indent += 1;
        try out.print(self.a, "match {s} {{\n", .{try self.condition(.{ .text = scrutinee })});
        self.indent += 1;
        const tabs = try self.tab();
        var after = tree.firstToken(full.ast.cases[0]) - 1;
        for (full.ast.cases) |c| {
            const case = tree.fullSwitchCase(c).?;
            try self.comments(&out, s.file, after, tree.firstToken(c), tabs, true);
            after = tree.lastToken(c);
            if (tree.tokenTag(after + 1) == .comma) after += 1;
            if (case.inline_token != null) {
                try out.print(self.a, "{s}_ => {s},\n", .{ tabs, (try self.gap("inline prong", c)).text });
                continue;
            }
            const sc = try self.types.scopeIn(s);
            var bind: []const u8 = "";
            if (case.payload_token) |token| {
                if (u != null and case.ast.values.len != 0) {
                    const name = (try self.enumName(s, case.ast.values[0], u.?)) orelse "";
                    const f = (try self.types.fieldType(u.?, name)) orelse .unknown;
                    bind = try self.capture(sc, token, f, by_ref);
                    if (tree.tokenTag(token + 1) == .comma) bind = (try self.gap("prong with a tag capture", c)).text;
                } else bind = try self.capture(sc, token, if (x.ty == .err) .{ .err = null } else x.ty, false);
            }
            var pat: ArrayList(u8) = .empty;
            for (case.ast.values, 0..) |v, i| {
                if (i != 0) try pat.appendSlice(self.a, " | ");
                try pat.appendSlice(self.a, try self.pattern(s, v, t, bind));
            }
            if (case.ast.values.len == 0) {
                try pat.appendSlice(self.a, if (bind.len != 0) bind else "_");
            } else if (bind.len != 0 and u == null) {
                const p = pat.items;
                pat = .empty;
                try pat.print(self.a, "{s} @ ({s})", .{ bind, p });
            }
            const body = if (stmt) try self.block(sc, case.ast.target_expr, "") else blk: {
                const y = try self.expr(sc, case.ast.target_expr, want);
                given = types.Types.peer(given, y.ty);
                break :blk y.text;
            };
            try out.print(self.a, "{s}{s} => {s},\n", .{ tabs, pat.items, if (body.len == 0) "{}" else body });
        }
        try self.comments(&out, s.file, after, tree.lastToken(node), tabs, true);
        self.indent -= 1;
        try out.print(self.a, "{s}}}", .{tabs[4..]});
        const ends = try self.diverges(s, node);
        if (label.len != 0) {
            const in = try self.tab();
            self.indent -= 1;
            return .{
                .text = try self.print("{{\n{s}let mut {s}_at = {s};\n{s}'{s}: loop {{ break '{s} {s} }}\n{s}}}", .{
                    in,
                    state,
                    x.text,
                    in,
                    label,
                    label,
                    out.items,
                    in[4..],
                }),
                .ty = if (ends) .noreturn else if (want.known()) want else given,
                .prec = Prec.block,
            };
        }
        return .{
            .text = out.items,
            .ty = if (ends) .noreturn else if (want.known()) want else given,
            .prec = Prec.block,
        };
    }

    fn pattern(self: *Converter, s: *Scope, node: Node.Index, t: Ty, bind: []const u8) Error![]const u8 {
        const tree = &s.file.tree;
        if (tree.nodeTag(node) == .switch_range) {
            const l, const r = tree.nodeData(node).node_and_node;
            return self.print("{s}..={s}", .{ try self.pattern(s, l, t, ""), try self.pattern(s, r, t, "") });
        }
        if (t == .inst) {
            if (try self.enumName(s, node, t.inst)) |name| {
                const v = try self.variant(t.inst, name, node);
                if (t.inst.decl.kind != .@"union") return v;
                if (bind.len != 0) return self.print("{s}({s})", .{ v, bind });
                const f = (try self.types.fieldType(t.inst, name)).?;
                return if (f == .void) v else self.print("{s}(_)", .{v});
            }
            if (t.inst.decl.open) return (try self.raw(s, node, t)).text;
            return (try self.gap("prong not resolved", node)).text;
        }
        if (t == .int) {
            // Names and sums of untyped numbers: a pattern cannot convert, so the value is written.
            const x = try self.raw(s, node, t);
            if (x.konst or x.prec != Prec.atom) if (try self.types.int(s, node)) |v| return self.print("{d}", .{v});
            return x.text;
        }
        return (try self.raw(s, node, t)).text;
    }

    // ---- literals ----

    fn structInit(self: *Converter, s: *Scope, node: Node.Index, want: Ty) Error!X {
        const tree = &s.file.tree;
        var buffer: [2]Node.Index = undefined;
        const full = tree.fullStructInit(&buffer, node).?;
        const explicit = full.ast.type_expr.unwrap();
        const t = if (explicit) |e| try self.types.eval(s, e) else inner(want);
        if (full.ast.fields.len == 0) if (try self.empty(t)) |x| return x;
        if (t == .array and full.ast.fields.len == 0) return .{ .text = "[]", .ty = t };
        if (t == .void and full.ast.fields.len == 0) return .{ .text = "()", .ty = .void };
        if (t == .ptr and full.ast.fields.len == 0) return .{ .text = "&[]", .ty = t };
        if (t != .inst) {
            return self.gap(if (explicit == null) "struct literal of unresolved type" else no_type, node);
        }
        const inst = t.inst;
        if (!inst.decl.file.ours) {
            return self.gap(try self.print("literal of std.{s}", .{self.libraryPath(inst.decl)}), node);
        }
        if (inst.decl.kind == .@"union") {
            if (full.ast.fields.len != 1) return self.gap("struct literal of unresolved type", node);
            if (!inst.decl.tagged) return self.gap("literal of a bare union", node);
            const f = full.ast.fields[0];
            const name = s.file.token(tree.firstToken(f) - 2);
            const ft = (try self.types.fieldType(inst, name)) orelse return self.gap(no_member, node);
            if (!ft.known()) return self.gap(no_type, node);
            const v = try self.variant(inst, name, node);
            const x = try self.expr(s, f, ft);
            if (ft == .void) return .{ .text = v, .ty = t };
            return .{ .text = try self.print("{s}({s})", .{ v, x.text }), .ty = t };
        }
        if (inst.decl.@"packed" and inst.decl.arg == null) {}
        var out: ArrayList(u8) = .empty;
        const wide = full.ast.fields.len > 3;
        if (wide) self.indent += 1;
        const sep = if (wide) try self.print("\n{s}", .{try self.tab()}) else " ";
        const shorthand = explicit == null and !self.options.released;
        try out.print(self.a, "{s} {{", .{if (shorthand) "." else try self.typePath(inst, node)});
        for (full.ast.fields, 0..) |f, i| {
            const name = s.file.token(tree.firstToken(f) - 2);
            const ft = (try self.types.fieldType(inst, name)) orelse .unknown;
            if (!ft.known()) {
                try out.print(self.a, "{s}{s},", .{ sep, (try self.gap("field of unresolved type", f)).text });
                continue;
            }
            const x = try self.expr(s, f, ft);
            const key = try names.snake(self.a, name);
            try out.print(self.a, "{s}{s}", .{
                sep,
                if (mem.eql(u8, key, x.text)) key else try self.print("{s}: {s}", .{ key, x.text }),
            });
            if (wide or i + 1 != full.ast.fields.len or full.ast.fields.len < inst.decl.fields.count()) {
                try out.append(self.a, ',');
            }
        }
        if (full.ast.fields.len < inst.decl.fields.count()) try out.print(self.a, "{s}..", .{sep});
        if (wide) self.indent -= 1;
        if (wide) try out.print(self.a, "\n{s}}}", .{try self.tab()}) else try out.appendSlice(self.a, " }");
        const text = if (shorthand and mem.startsWith(u8, out.items, ". {"))
            try mem.concat(self.a, u8, &.{ ".", out.items[2..] })
        else
            out.items;
        return .{ .text = text, .ty = t };
    }

    fn arrayInit(self: *Converter, s: *Scope, node: Node.Index, want: Ty) Error!X {
        const tree = &s.file.tree;
        var buffer: [2]Node.Index = undefined;
        const full = tree.fullArrayInit(&buffer, node).?;
        const t = if (full.ast.type_expr.unwrap() != null) try self.types.of(s, node) else inner(want);
        var out: ArrayList(u8) = .empty;
        const items: []const Ty = switch (t) {
            .tuple => |x| x,
            .array => &.{},
            .vector => return self.gap("@Vector", node),
            .inst => |inst| blk: {
                // A tuple struct, or a literal with positional fields.
                if (inst.decl.fields.count() != full.ast.elements.len or
                    !ascii.isDigit(inst.decl.fields.keys()[0][0]))
                {
                    return self.gap("list literal of unresolved type", node);
                }
                const list = try self.a.alloc(Ty, full.ast.elements.len);
                for (list, inst.decl.fields.keys()) |*to, name| to.* = (try self.types.fieldType(inst, name)).?;
                break :blk list;
            },
            else => return self.gap("list literal of unresolved type", node),
        };
        if (t != .array and items.len != full.ast.elements.len) {
            return self.gap("list literal of unresolved type", node);
        }
        const start = tree.firstToken(node);
        const lines = s.file.line(tree.lastToken(node)) != s.file.line(start);
        if (lines) self.indent += 1;
        const sep = if (lines) try self.print("\n{s}", .{try self.tab()}) else " ";
        for (full.ast.elements, 0..) |e, i| {
            const x = try self.expr(s, e, if (t == .array) t.array.child.* else items[i]);
            const same_line = i != 0 and
                s.file.line(tree.firstToken(e)) == s.file.line(tree.lastToken(full.ast.elements[i - 1]));
            try out.print(self.a, "{s}{s},", .{ if (i == 0 and !lines) "" else if (same_line) " " else sep, x.text });
        }
        if (lines) self.indent -= 1;
        const body = if (lines)
            try self.print("{s}\n{s}", .{ out.items, try self.tab() })
        else if (t == .array)
            mem.trimEnd(u8, out.items, ",")
        else
            out.items;
        if (t == .array) return .{ .text = try self.print("[{s}]", .{body}), .ty = t };
        return .{
            .text = try self.print("{s}({s})", .{ if (t == .inst) try self.typePath(t.inst, node) else "", body }),
            .ty = t,
        };
    }

    // ---- calls ----

    fn call(self: *Converter, s: *Scope, node: Node.Index, want: Ty) Error!X {
        const tree = &s.file.tree;
        var buffer: [1]Node.Index = undefined;
        const full = tree.fullCall(&buffer, node).?;
        const args = full.ast.params;
        const callee = full.ast.fn_expr;
        var ct = try self.types.of(s, callee);
        // `.init(x)`: the function of the type the place wants.
        if (tree.nodeTag(callee) == .enum_literal) {
            const w = inner(want);
            const name = s.file.token(tree.nodeMainToken(callee));
            if (w != .inst) return self.gap("declaration literal of unresolved type", node);
            const m = w.inst.decl.members.get(name) orelse return self.gap(no_member, node);
            ct = try self.types.memberType(w.inst, m);
        }
        if (ct == .ptr and ct.ptr.child.* == .fn_ptr) ct = ct.ptr.child.*;
        if (ct == .fn_ptr) {
            const f = try self.raw(s, callee, .unknown);
            var out: ArrayList(u8) = .empty;
            const ps = try self.types.params(ct.fn_ptr.scope.file, ct.fn_ptr.node);
            for (args, 0..) |arg, i| {
                const pt: Ty = if (i < ps.len and ps[i].node != null)
                    try self.types.eval(ct.fn_ptr.scope, ps[i].node.?)
                else
                    .unknown;
                try out.print(self.a, "{s}{s}", .{ if (i == 0) "" else ", ", (try self.expr(s, arg, pt)).text });
            }
            const head = if (tree.nodeTag(callee) == .field_access)
                try self.print("({s})", .{f.text})
            else
                try self.wrap(f, Prec.atom);
            return .{ .text = try self.print("{s}({s})", .{ head, out.items }), .ty = try self.types.of(s, node) };
        }
        if (args.len == 0 and mem.endsWith(u8, s.file.text(callee), "builtin.os.tag.isDarwin")) {
            return .{ .text = "cfg!(target_vendor = \"apple\")", .ty = .bool };
        }
        if (ct != .func) {
            // Each function the parameter stands for is called with these arguments.
            if (!self.final and tree.nodeTag(callee) == .identifier) {
                switch (try self.types.lookup(s, s.file.token(tree.nodeMainToken(callee)))) {
                    .local => |l| for (l.funcs) |t| for (try self.types.params(t.func.file, t.func.node), 0..) |p, n| {
                        if (p.is_any and n < args.len) try self.site(t.func, n, try self.types.of(s, args[n]));
                    },
                    else => {},
                }
            }
            return self.gap("call of an unresolved name", node);
        }
        const f = ct.func;
        const back = try self.types.returnOf(f, s, args);
        if (back == .meta) return .{ .text = try self.tyText(back.meta.*, "", node), .ty = back };
        const receiver: ?X = if (f.bound) blk: {
            break :blk try self.raw(s, tree.nodeData(callee).node_and_token[0], .unknown);
        } else null;
        if (!f.file.ours) return self.libraryCall(s, node, f, receiver, args, back);
        const cs = try self.types.callScope(f, s, args);
        var types_text: ArrayList(u8) = .empty;
        var out: ArrayList(u8) = .empty;
        const ps = try self.types.params(f.file, f.node);
        const mode = try self.receiverOf(f);
        var other: []const u8 = "";
        var hands = self.hands;
        var hands_own: usize = 0;
        var seen_alloc = false;
        var i: usize = 0;
        for (ps, 0..) |p, n| {
            if (f.bound and n == 0) continue;
            if (i == args.len) break;
            const arg = args[i];
            i += 1;
            const pt = if (cs.names.get(p.name)) |l|
                l.ty
            else if (p.node) |pn|
                try self.types.eval(cs, pn)
            else
                .unknown;
            if (p.is_type) {
                if (pt == .meta) try self.types.give(f, n, pt.meta.*);
                if (types_text.items.len != 0) try types_text.appendSlice(self.a, ", ");
                try types_text.appendSlice(
                    self.a,
                    if (pt == .meta)
                        try self.tyText(pt.meta.*, "", arg)
                    else
                        (try self.gap("type argument not resolved", arg)).text,
                );
                continue;
            }
            if (p.is_comptime) {
                if (types_text.items.len != 0) try types_text.appendSlice(self.a, ", ");
                try types_text.print(self.a, "{{ {s} }}", .{(try self.expr(s, arg, pt)).text});
                continue;
            }
            if (self.isAllocator(pt)) {
                if (seen_alloc) {
                    try out.print(self.a, "{s}{s}", .{
                        if (out.items.len == 0) "" else ", ",
                        (try self.raw(s, arg, .unknown)).text,
                    });
                    continue;
                }
                seen_alloc = true;
                hands_own = self.hands;
                if (try self.allocatorArgument(s, arg, &other)) |x| {
                    try out.print(self.a, "{s}{s}", .{ if (out.items.len == 0) "" else ", ", x.text });
                }
                hands += self.hands - hands_own;
                continue;
            }
            if (p.is_any) {
                const x = try self.raw(s, arg, .unknown);
                try self.site(f, n, x.ty);
                try out.print(self.a, "{s}{s}", .{ if (out.items.len == 0) "" else ", ", x.text });
                continue;
            }
            if (!pt.known()) {
                try out.print(self.a, "{s}{s}", .{
                    if (out.items.len == 0) "" else ", ",
                    (try self.gap("parameter of unresolved type", arg)).text,
                });
                continue;
            }
            const x = try self.expr(s, arg, pt);
            const borrow = n == 0 and mode == .shared and pt == .inst;
            try out.print(self.a, "{s}{s}{s}", .{
                if (out.items.len == 0) "" else ", ",
                if (borrow) "&" else "",
                if (borrow) try self.wrap(x, Prec.unary) else x.text,
            });
        }
        const generic = if (types_text.items.len != 0) try self.print("::<{s}>", .{types_text.items}) else "";
        const fname = try names.snake(self.a, f.name);
        if (receiver) |r| {
            if (mode == .none) return self.gap("method whose first parameter is not its own type", node);
            var left = try self.wrap(r, Prec.atom);
            if (mem.startsWith(u8, left, "(*") and mem.indexOfAny(u8, left[2 .. left.len - 1], " (*&") == null) {
                left = left[2 .. left.len - 1];
            }
            return self.bindCall(
                .{ .text = try self.print("{s}.{s}{s}({s})", .{ left, fname, generic, out.items }), .ty = back },
                other,
                hands,
                node,
            );
        }
        return self.bindCall(
            .{ .text = try self.print("{s}{s}({s})", .{ try self.funcPath(f, node), generic, out.items }), .ty = back },
            other,
            hands,
            node,
        );
    }

    fn site(self: *Converter, f: *Func, index_: usize, t: Ty) Error!void {
        if (self.final) return;
        const slot = try self.next.getOrPut(self.a, types.Types.place(f, index_));
        if (!slot.found_existing) slot.value_ptr.* = .empty;
        for (slot.value_ptr.items) |have| if (try self.types.same(have, t)) return;
        try slot.value_ptr.append(self.a, t);
    }

    fn libraryCall(
        self: *Converter,
        s: *Scope,
        node: Node.Index,
        f: *Func,
        receiver: ?X,
        args: []const Node.Index,
        back: Ty,
    ) Error!X {
        const root = self.types.program.lib.len + "/std/".len;
        const where = try mem.replaceOwned(u8, self.a, f.file.path[root .. f.file.path.len - 4], "/", ".");
        const key = try self.print("{s}.{s}", .{ where, f.name });
        if (mem.eql(u8, key, "mem.readInt") or mem.eql(u8, key, "mem.writeInt")) {
            const t = try self.types.eval(s, args[0]);
            const write = mem.eql(u8, f.name, "writeInt");
            const order = s.file.text(args[args.len - 1]);
            const end: []const u8 = if (mem.eql(u8, order, ".little"))
                "le"
            else if (mem.eql(u8, order, ".big"))
                "be"
            else
                return self.gap("byte order in a variable", node);
            if (t != .int or odd(t)) return self.gap("byte order of an odd-width integer", node);
            const n = try self.print("{d}", .{t.int.width() / 8});
            const array: Ty = .{ .ptr = .{
                .size = .one,
                .is_const = !write,
                .child = try self.types.new(.{ .array = .{ .child = &Ty.u8_, .len = null, .text = n } }),
            } };
            const at = try self.expr(s, args[1], array);
            const place_text = try self.print("*{s}", .{try self.wrap(at, Prec.unary)});
            if (!write) {
                return .{
                    .text = try self.print("{s}::from_{s}_bytes({s})", .{ try self.intText(t.int), end, place_text }),
                    .ty = t,
                };
            }
            const v = try self.expr(s, args[2], t);
            return .{
                .text = try self.print("{s} = {s}.to_{s}_bytes()", .{
                    place_text,
                    if (v.ty == .int and ascii.isDigit(v.text[0]))
                        try self.print("{s}{s}", .{ v.text, try self.intText(t.int) })
                    else
                        try self.wrap(v, Prec.atom),
                    end,
                }),
                .ty = .void,
                .prec = Prec.jump,
            };
        }
        if (mem.eql(u8, key, "meta.activeTag")) {
            const x = try self.raw(s, args[0], .unknown);
            return .{ .text = try self.print("{s}.tag()", .{try self.wrap(x, Prec.atom)}), .ty = back };
        }
        if (mem.eql(u8, key, "heap.ArenaAllocator.init")) {
            if (try self.allocatorArgument(s, args[0], null)) |x| return x;
            _ = try self.gap("arena over a given allocator", node);
            return .{ .text = try self.print("Arena::new_in({s})", .{self.alloc_name}), .ty = back };
        }
        if (mem.eql(u8, key, "heap.ArenaAllocator.allocator")) {
            return .{ .text = try self.print("{s}.alloc()", .{try self.wrap(receiver.?, Prec.atom)}), .ty = back };
        }
        if (receiver) |x| {
            if (mem.eql(u8, f.name, "deinit") and args.len == 1) {
                if (try self.empty(x.ty)) |fresh| {
                    if (mem.indexOfAny(u8, x.text, ".*") != null) {
                        // A field cannot be moved out of, so an empty container takes its place.
                        if (try self.allocatorArgument(s, args[0], null)) |bad| return bad;
                        return .{
                            .text = try self.print("core::mem::replace(&mut {s}, {s}).free()", .{ x.text, fresh.text }),
                            .ty = .void,
                        };
                    }
                }
            }
        }
        if (mem.eql(u8, key, "enums.fromInt") or mem.eql(u8, key, "enums.values")) {
            const e = try self.types.eval(s, args[0]);
            if (e != .inst or !e.inst.decl.file.ours or e.inst.decl.kind != .@"enum" or e.inst.decl.open) {
                return self.gap(try self.print("std.{s} of this type", .{key}), node);
            }
            if (args.len == 1) {
                e.inst.decl.needs_all = true;
                return .{
                    .text = try self.print("{s}::ALL", .{try self.typePath(e.inst, node)}),
                    .ty = .{ .ptr = .{ .size = .slice, .is_const = true, .child = try self.types.new(e) } },
                };
            }
            // Any integer is allowed, and one outside the enum's own type gives null.
            const from = try self.types.backing(e.inst.decl, e.inst.scope);
            const x = try self.raw(s, args[1], .unknown);
            if (from != .int or x.ty != .int or !x.ty.int.eql(from.int)) {
                return self.gap("std.enums.fromInt of another integer type", node);
            }
            e.inst.decl.needs_try = true;
            return .{
                .text = try self.print("{s}::try_from_int({s})", .{ try self.typePath(e.inst, node), x.text }),
                .ty = .{ .optional = try self.types.new(e) },
            };
        }
        if (self.options.released and mem.eql(u8, key, "math.cast")) {
            const to = try self.types.eval(s, args[0]);
            const x = try self.raw(s, args[1], .unknown);
            if (to == .int and x.ty == .int and (odd(to) or odd(x.ty)) and !x.ty.int.fits(to.int)) {
                return .{
                    .text = try self.print("{{ let v = {s}; if {s} {{ Some({s}) }} else {{ None }} }}", .{
                        x.text,
                        try self.inRange(x.ty.int, to.int),
                        (try self.cast(.{ .text = "v", .ty = x.ty }, to, node)).text,
                    }),
                    .ty = back,
                    .prec = Prec.block,
                };
            }
        }
        const kind: ?Held = if (receiver) |x| self.held(x.ty) else null;
        const in_set = if (kind == .set) library.functions.get(try self.print("{s} set", .{key})) else null;
        const rule = in_set orelse
            library.functions.get(key) orelse
            return self.gap(try self.print("std.{s}", .{key}), node);
        if (kind == .set and in_set == null and !rule.any_kind) {
            return self.gap(try self.print("std.{s} of a set", .{key}), node);
        }
        if (receiver) |x| {
            if ((kind == null and !rule.any_receiver) or (!rule.reads and x.ty == .ptr and x.ty.ptr.is_const)) {
                return self.gap(try self.print("std.{s}", .{key}), node);
            }
        }
        if (rule.copies and !(back == .optional and try self.copies(back.optional.*))) {
            return self.gap(try self.print("std.{s} of a value that moves", .{key}), node);
        }
        if (rule.support.len != 0) {
            try self.support.put(self.a, rule.support, {});
            if (mem.eql(u8, rule.support, "trim")) {
                for ([_][]const u8{ "trim_start", "trim_end" }) |x| try self.support.put(self.a, x, {});
            }
        }
        var other: []const u8 = "";
        const hands = self.hands;
        const cs = try self.types.callScope(f, s, args);
        const ps = try self.types.params(f.file, f.node);
        var texts: ArrayList(X) = .empty;
        for (args, 0..) |arg, i| {
            const n = i + @intFromBool(f.bound);
            const p = ps[@min(n, ps.len - 1)];
            var pt: Ty = if (cs.names.get(p.name)) |l|
                l.ty
            else if (p.node) |pn|
                try self.types.eval(cs, pn)
            else
                .unknown;
            if (p.is_any) {
                // `expectEqual(a, b)` gives both the peer type; the literal side takes the other's.
                pt = .unknown;
                for (args) |o| {
                    const ot = try self.types.of(s, o);
                    if (ot.known() and
                        ot != .enum_literal and
                        ot != .comptime_int and
                        ot != .comptime_float and
                        ot != .null and
                        ot != .meta)
                    {
                        pt = types.Types.peer(ot, pt);
                    }
                }
                if (args.len == 1) pt = .unknown;
            }
            if (self.isAllocator(pt)) {
                if (try self.allocatorArgument(s, arg, &other)) |x| return x;
                try texts.append(self.a, .{ .text = self.alloc_name });
                continue;
            }
            const x = if (pt == .err)
                try self.raw(s, arg, .unknown)
            else if (p.is_type)
                try self.raw(s, arg, .unknown)
            else
                try self.expr(s, arg, pt);
            if (mem.indexOf(u8, x.text, compile_error) != null) return x;
            if (self.options.released and x.ty == .meta and odd(x.ty.meta.*) and !mem.startsWith(u8, key, "mem.")) {
                return self.gap("released: methods of odd-width integers", node);
            }
            try texts.append(self.a, x);
        }
        var out: ArrayList(u8) = .empty;
        var i: usize = 0;
        while (i < rule.text.len) : (i += 1) {
            const c = rule.text[i];
            if (mem.startsWith(u8, rule.text[i..], "{oom}")) {
                try out.appendSlice(self.a, try self.errorValue("OutOfMemory"));
                i += 4;
                continue;
            }
            if (c != '$') {
                try out.append(self.a, c);
                continue;
            }
            i += 1;
            const n = rule.text[i] - '0';
            const x = if (n == 0) receiver.? else texts.items[n - 1];
            const next: u8 = if (i + 1 < rule.text.len) rule.text[i + 1] else ' ';
            const least: u8 = if (next == '.' or next == ':')
                Prec.atom
            else if (rule.prec != Prec.atom or next == ' ')
                rule.prec + 1
            else
                0;
            var text = try self.wrap(x, least);
            // `&a[..].len()` binds the wrong way, `a[..].len()` borrows by itself.
            if (next == '.' and mem.startsWith(u8, text, "(&")) {
                text = text[2 .. text.len - 1];
                if (mem.startsWith(u8, text, mut_word)) text = text[4..];
            }
            try out.appendSlice(self.a, text);
        }
        if (mem.eql(u8, key, "math.maxInt") or mem.eql(u8, key, "math.minInt")) {
            if (texts.items[0].ty == .meta) {
                return .{ .text = out.items, .ty = texts.items[0].ty.meta.*, .konst = true };
            }
        }
        return self.bindCall(.{ .text = out.items, .ty = back, .prec = rule.prec }, other, hands, node);
    }

    fn builtin(self: *Converter, s: *Scope, node: Node.Index, want: Ty) Error!X {
        const tree = &s.file.tree;
        var buffer: [2]Node.Index = undefined;
        const args = tree.builtinCallParams(&buffer, node).?;
        const name = s.file.token(tree.nodeMainToken(node));
        const w = inner(want);
        const eql = mem.eql;
        const t = try self.types.of(s, node);
        if (t == .meta) return .{ .text = try self.tyText(t.meta.*, "", node), .ty = t };
        if (eql(u8, name, "@as")) {
            const to = try self.types.eval(s, args[0]);
            if (!to.known()) return self.gap(no_type, args[0]);
            const x = try self.raw(s, args[1], to);
            if (to == .int and x.ty == .comptime_int and !x.konst and x.prec == Prec.atom) {
                return .{
                    .text = try self.print("{s}{s}{s}", .{
                        x.text,
                        if (mem.startsWith(u8, x.text, "0x") or odd(to)) " as " else "",
                        try self.intText(to.int),
                    }),
                    .ty = to,
                    .prec = if (mem.startsWith(u8, x.text, "0x") or odd(to)) Prec.cast else Prec.atom,
                };
            }
            if (to == .float and
                (x.ty == .comptime_float or x.ty == .comptime_int) and
                !x.konst and
                x.prec == Prec.atom)
            {
                return .{ .text = try self.print("{s}f{d}", .{ x.text, to.float }), .ty = to };
            }
            if (to == .int and (x.ty == .comptime_int or x.konst)) return self.cast(x, to, node);
            const c = try self.coerce(x, to, node);
            // `try_into` and friends have no type of their own without the place.
            if (!x.ty.known()) return self.unresolved(x, "@as of unresolved type", node);
            return c;
        }
        if (eql(u8, name, "@intCast")) {
            const x = try self.raw(s, args[0], .unknown);
            if (!x.ty.known()) return self.unresolved(x, "@intCast of unresolved type", node);
            if (w != .int) {
                return .{
                    .text = try self.print("{s}.try_into().unwrap()", .{try self.wrap(x, Prec.atom)}),
                    .ty = .unknown,
                };
            }
            if (x.ty == .comptime_int) return self.coerce(x, w, node);
            if (x.ty == .int and x.ty.int.fits(w.int)) return self.coerce(x, w, node);
            if (self.options.released and x.ty == .int and (odd(w) or odd(x.ty))) {
                return .{
                    .text = try self.print("{{ let v = {s}; assert!({s}); {s} }}", .{
                        x.text,
                        try self.inRange(x.ty.int, w.int),
                        (try self.cast(.{ .text = "v", .ty = x.ty }, w, node)).text,
                    }),
                    .ty = w,
                    .prec = Prec.block,
                };
            }
            return .{
                .text = try self.print("{s}::try_from({s}).unwrap()", .{ try self.intText(w.int), x.text }),
                .ty = w,
            };
        }
        if (eql(u8, name, "@truncate")) {
            const x = try self.raw(s, args[0], .unknown);
            if (!x.ty.known()) return self.unresolved(x, "@truncate of unresolved type", node);
            if (w != .int) return self.gap("@truncate to unresolved type", node);
            return self.cast(x, w, node);
        }
        if (eql(u8, name, "@intFromBool")) {
            const x = try self.expr(s, args[0], .bool);
            return self.cast(x, if (w == .int) w else .{ .int = .{ .signed = false, .bits = 1 } }, node);
        }
        if (eql(u8, name, "@floatFromInt") or eql(u8, name, "@floatCast") or eql(u8, name, "@intFromFloat")) {
            const x = try self.raw(s, args[0], .unknown);
            // Zig traps when the number does not fit, `as` saturates.
            if (eql(u8, name, "@intFromFloat")) return self.gap("@intFromFloat", node);
            if (w != .float) return self.gap("float cast to unresolved type", node);
            return self.cast(x, w, node);
        }
        if (eql(u8, name, "@bitCast")) {
            const x = try self.raw(s, args[0], .unknown);
            if (!x.ty.known()) return self.unresolved(x, "@bitCast of unresolved type", node);
            if (w == .int and x.ty == .int) return self.cast(x, w, node);
            if (w == .int and x.ty == .float) {
                return self.coerce(
                    .{
                        .text = try self.print("{s}.to_bits()", .{try self.wrap(x, Prec.atom)}),
                        .ty = .{ .int = .{ .signed = false, .bits = x.ty.float } },
                    },
                    w,
                    node,
                );
            }
            if (w == .float and x.ty == .int) {
                return .{ .text = try self.print("f{d}::from_bits({s})", .{ w.float, x.text }), .ty = w };
            }
            if (!w.known()) return self.gap("@bitCast to unresolved type", node);
            return self.transmute(x, w, node);
        }
        if (eql(u8, name, "@backingInt")) {
            const x = try self.raw(s, args[0], .unknown);
            const p = x.ty.place();
            if (p != .inst) return self.unresolved(x, "@backingInt of unresolved type", node);
            const to = try self.types.backing(p.inst.decl, p.inst.scope);
            if (!to.known()) return self.gap("@backingInt without a written integer", node);
            if (p.inst.decl.open) return .{ .text = try self.print("{s}.0", .{try self.wrap(x, Prec.atom)}), .ty = to };
            if (p.inst.decl.kind == .@"enum") return self.cast(x, to, node);
            if (p.inst.decl.kind == .@"struct") return self.transmute(x, to, node);
            return self.gap("@backingInt of a union", node);
        }
        if (eql(u8, name, "@fromBackingInt")) {
            if (w != .inst) return self.gap("@fromBackingInt to unresolved type", node);
            const from = try self.types.backing(w.inst.decl, w.inst.scope);
            if (!from.known()) return self.gap("@fromBackingInt without a written integer", node);
            const x = try self.expr(s, args[0], from);
            if (w.inst.decl.open) {
                return .{ .text = try self.print("{s}({s})", .{ try self.typePath(w.inst, node), x.text }), .ty = w };
            }
            if (w.inst.decl.kind != .@"enum") return self.transmute(x, w, node);
            w.inst.decl.needs_from = true;
            return .{
                .text = try self.print("{s}::from_int({s})", .{ try self.typePath(w.inst, node), x.text }),
                .ty = w,
            };
        }
        if (eql(u8, name, "@tagName")) {
            const x = try self.raw(s, args[0], .unknown);
            const p = x.ty.place();
            if (p != .inst or !p.inst.decl.file.ours) return self.unresolved(x, "@tagName of unresolved type", node);
            if (p.inst.decl.open or !p.inst.decl.tagged) return self.gap("@tagName of an open enum", node);
            p.inst.decl.needs_name = true;
            return .{ .text = try self.print("{s}.tag_name()", .{try self.wrap(x, Prec.atom)}), .ty = t };
        }
        if (eql(u8, name, "@errorName") and self.options.released) {
            const x = try self.raw(s, args[0], .unknown);
            return .{ .text = try self.print("{s}.name()", .{try self.wrap(x, Prec.atom)}), .ty = t };
        }
        if (eql(u8, name, "@min") or eql(u8, name, "@max")) {
            if (args.len != 2 or !t.known() or t == .vector) {
                return self.gap(try self.print("{s} of unresolved types", .{name}), node);
            }
            const l = try self.raw(s, args[0], t);
            const r = try self.raw(s, args[1], t);
            if (!l.ty.known()) return l;
            if (!r.ty.known()) return r;
            const first = if (l.ty == .comptime_int) r else l;
            const second = if (l.ty == .comptime_int) l else r;
            if (first.ty == .int and second.ty == .comptime_int) {
                const v = second.value orelse
                    return self.gap(try self.print("{s} with a constant of unknown value", .{name}), node);
                const have = first.ty.int;
                // The constant may lie outside the other side's type, and the result takes the type that holds both.
                if (!have.holds(v)) {
                    return if ((name[2] == 'i') == (v > 0))
                        first
                    else
                        self.gap(try self.print("{s} with a constant outside the type", .{name}), node);
                }
                const x: X = .{
                    .text = try self.print("{s}.{s}({s})", .{
                        try self.wrap(first, Prec.atom),
                        name[1..],
                        (try self.coerce(second, first.ty, node)).text,
                    }),
                    .ty = first.ty,
                };
                const narrower = name[2] == 'i' and !have.signed and w == .int and !have.fits(w.int) and w.int.holds(v);
                return if (narrower) self.cast(x, w, node) else x;
            }
            if (first.ty == .int and second.ty == .int and !first.ty.int.eql(second.ty.int)) {
                const p = types.Types.peer(first.ty, second.ty);
                if (p != .int) return self.gap(try self.print("{s} of a signed and an unsigned type", .{name}), node);
                const x: X = .{
                    .text = try self.print("{s}.{s}({s})", .{
                        try self.wrap(try self.coerce(first, p, node), Prec.atom),
                        name[1..],
                        (try self.coerce(second, p, node)).text,
                    }),
                    .ty = p,
                };
                const small = if (first.ty.int.eql(p.int)) second.ty else first.ty;
                return if (name[2] == 'i' and !small.int.signed) self.cast(x, small, node) else x;
            }
            return .{
                .text = try self.print("{s}.{s}({s})", .{
                    try self.wrap(try self.coerce(first, t, node), Prec.atom),
                    name[1..],
                    (try self.coerce(second, t, node)).text,
                }),
                .ty = t,
            };
        }
        if (eql(u8, name, "@divTrunc") or eql(u8, name, "@rem")) {
            return self.arithmetic(s, if (eql(u8, name, "@rem")) .mod else .div, args[0], args[1], node, want);
        }
        if (eql(u8, name, "@mod") or eql(u8, name, "@divFloor")) {
            if (try self.fold(s, node, args[0], args[1])) |x| return x;
            const d = try self.types.int(s, args[1]);
            if (d == null or d.? <= 0) {
                return self.gap(try self.print("{s} by a divisor that may be negative", .{name}), node);
            }
            const l = try self.raw(s, args[0], w);
            const r = try self.expr(s, args[1], l.ty);
            return .{
                .text = try self.print("{s}.{s}({s})", .{
                    try self.wrap(l, Prec.atom),
                    if (name[1] == 'm') "rem_euclid" else "div_euclid",
                    r.text,
                }),
                .ty = l.ty,
            };
        }
        if (eql(u8, name, "@divExact")) {
            if (!t.known()) return self.gap("@divExact of unresolved types", node);
            const l = try self.expr(s, args[0], t);
            const r = try self.expr(s, args[1], t);
            return .{
                .text = try self.print("{{ let (a, b) = ({s}, {s}); assert!(a % b == 0); a / b }}", .{
                    l.text,
                    r.text,
                }),
                .ty = t,
                .prec = Prec.block,
            };
        }
        if (eql(u8, name, "@popCount") or eql(u8, name, "@ctz") or eql(u8, name, "@clz")) {
            const x = try self.raw(s, args[0], .unknown);
            if (x.ty != .int) return self.unresolved(x, try self.print("{s} of unresolved type", .{name}), node);
            if (self.options.released and odd(x.ty)) return self.gap("released: methods of odd-width integers", node);
            const method: []const u8 = if (eql(u8, name, "@popCount"))
                "count_ones"
            else if (eql(u8, name, "@ctz"))
                "trailing_zeros"
            else
                "leading_zeros";
            return .{ .text = try self.print("{s}.{s}()", .{ try self.wrap(x, Prec.atom), method }), .ty = Ty.u32_ };
        }
        if (eql(u8, name, "@abs")) {
            const x = try self.raw(s, args[0], w);
            if (x.ty == .int) {
                return .{
                    .text = try self.print("{s}.unsigned_abs()", .{try self.wrap(x, Prec.atom)}),
                    .ty = .{ .int = .{ .signed = false, .bits = x.ty.int.bits } },
                };
            }
            if (x.ty == .float) {
                return .{ .text = try self.print("{s}.abs()", .{try self.wrap(x, Prec.atom)}), .ty = x.ty };
            }
            return self.unresolved(x, "@abs of unresolved type", node);
        }
        if (eql(u8, name, "@byteSwap") or eql(u8, name, "@bitReverse")) {
            const x = try self.raw(s, args[0], w);
            if (x.ty != .int) return self.unresolved(x, try self.print("{s} of unresolved type", .{name}), node);
            return .{
                .text = try self.print("{s}.{s}()", .{
                    try self.wrap(x, Prec.atom),
                    if (name[2] == 'y') "swap_bytes" else "reverse_bits",
                }),
                .ty = x.ty,
            };
        }
        if (eql(u8, name, "@addWithOverflow") or
            eql(u8, name, "@subWithOverflow") or
            eql(u8, name, "@mulWithOverflow"))
        {
            if (t != .tuple or t.tuple[0] != .int) {
                return self.gap(try self.print("{s} of unresolved types", .{name}), node);
            }
            const p = t.tuple[0];
            const l = try self.expr(s, args[0], p);
            const r = try self.expr(s, args[1], p);
            return .{
                .text = try self.print("{{ let (v, o) = {s}.overflowing_{s}({s}); (v, o as u1) }}", .{
                    try self.wrap(l, Prec.atom),
                    name[1..4],
                    r.text,
                }),
                .ty = t,
                .prec = Prec.block,
            };
        }
        if (eql(u8, name, "@memset")) {
            const to = try self.raw(s, args[0], .unknown);
            const child = to.ty.element();
            if (!child.known()) return self.unresolved(to, "@memset of unresolved type", node);
            if (eql(u8, s.file.text(args[1]), undefined_word)) return .{ .text = "()", .ty = .void };
            const v = try self.expr(s, args[1], child);
            return .{ .text = try self.print("{s}.fill({s})", .{ try self.borrowed(to), v.text }), .ty = .void };
        }
        if (eql(u8, name, "@memcpy") or eql(u8, name, "@memmove")) {
            const to = try self.raw(s, args[0], .unknown);
            const from = try self.raw(s, args[1], .unknown);
            if (!to.ty.element().known()) return self.unresolved(to, "@memcpy of unresolved type", node);
            if (!from.ty.element().known()) return self.unresolved(from, "@memcpy of unresolved type", node);
            // Overlap: `@memcpy` traps in safe builds, and two borrows of one list do not compile.
            const source = if (from.ty == .array)
                try self.print("&{s}", .{try self.wrap(from, Prec.unary)})
            else if (mem.startsWith(u8, from.text, mut_ref))
                try self.print("&{s}", .{from.text[5..]})
            else
                from.text;
            return .{
                .text = try self.print("{s}.copy_from_slice({s})", .{ try self.borrowed(to), source }),
                .ty = .void,
            };
        }
        if (eql(u8, name, "@splat")) {
            if (w != .array) return self.gap(if (w == .vector) "@Vector" else "@splat to unresolved type", node);
            const x = try self.expr(s, args[0], w.array.child.*);
            return .{ .text = try self.print("[{s}; {s}]", .{ x.text, try self.lenText(w, node) }), .ty = w };
        }
        if (eql(u8, name, "@panic")) {
            return .{
                .text = if (self.isString(s, args[0])) |text|
                    try self.print("panic!({s})", .{text})
                else
                    return self.gap("@panic with a computed text", node),
                .ty = .noreturn,
            };
        }
        if (eql(u8, name, "@compileError")) {
            return .{
                .text = if (self.isString(s, args[0])) |text|
                    try self.print("panic!({s})", .{text})
                else
                    return self.gap("@compileError with a computed text", node),
                .ty = .noreturn,
            };
        }
        if (eql(u8, name, "@sizeOf") or eql(u8, name, "@alignOf")) {
            const of = try self.types.eval(s, args[0]);
            if (!of.known()) return self.gap(no_type, args[0]);
            return .{
                .text = try self.print("core::mem::{s}::<{s}>()", .{
                    if (name[1] == 's') "size_of" else "align_of",
                    try self.tyText(of, "", node),
                }),
                .ty = Ty.usize_,
                .konst = true,
            };
        }
        if (eql(u8, name, "@bitSizeOf")) {
            const of = try self.types.eval(s, args[0]);
            if (of == .int) return .{ .text = try self.print("{d}", .{of.int.width()}), .ty = .comptime_int };
        }
        if (eql(u8, name, "@branchHint") or
            eql(u8, name, "@setRuntimeSafety") or
            eql(u8, name, "@setEvalBranchQuota"))
        {
            // Hints to Zig's optimizer; the safety switch would change what traps.
            if (name[2] != 'r' and mem.indexOf(u8, name, "Safety") != null) return self.gap(name, node);
            return .{ .text = "()", .ty = .void };
        }
        return self.gap(name, node);
    }

    fn isString(self: *Converter, s: *Scope, node: Node.Index) ?[]const u8 {
        _ = self;
        if (s.file.tree.nodeTag(node) != .string_literal) return null;
        const text = s.file.token(s.file.tree.nodeMainToken(node));
        return if (mem.indexOfAny(u8, text, "{}\\") == null) text else null;
    }

    /// The place itself when a method borrows it anyway.
    fn borrowed(self: *Converter, x: X) Error![]const u8 {
        if (mem.startsWith(u8, x.text, mut_ref)) return x.text[5..];
        if (x.text[0] == '&') return x.text[1..];
        return self.wrap(x, Prec.atom);
    }

    fn transmute(self: *Converter, x: X, to: Ty, node: Node.Index) Error!X {
        const packed_ = (x.ty.place() == .inst and x.ty.place().inst.decl.@"packed") or
            (to == .inst and to.inst.decl.@"packed");
        if (!packed_) return self.gap("@bitCast between aggregates", node);
        return .{
            .text = try self.print("unsafe {{ core::mem::transmute::<{s}, {s}>({s}) }}", .{
                try self.tyText(x.ty.place(), "", node),
                try self.tyText(to, "", node),
                if (x.ty == .ptr) try self.print("*{s}", .{x.text}) else x.text,
            }),
            .ty = to,
            .prec = Prec.block,
        };
    }

    // ---- declarations ----

    const Receiver = enum { none, value, shared, unique };

    /// How the first parameter becomes `self`.
    fn receiverOf(self: *Converter, f: *Func) Error!Receiver {
        const inst = f.inst orelse return .none;
        const ps = try self.types.params(f.file, f.node);
        if (ps.len == 0 or ps[0].is_comptime) return .none;
        const t = try self.types.eval(inst.scope, ps[0].node orelse return .none);
        const p = t.place();
        if (p != .inst or p.inst.decl != inst.decl) return .none;
        if (t == .ptr) return if (t.ptr.is_const) .shared else .unique;
        return if (try self.copies(t)) .value else .shared;
    }

    fn docs(self: *Converter, out: *ArrayList(u8), file: *File, node: Node.Index, t: []const u8) Error!void {
        const tree = &file.tree;
        const first = tree.firstToken(node);
        var i = first;
        while (i > 0 and tree.tokenTag(i - 1) == .doc_comment) i -= 1;
        // Ordinary comments between the previous declaration and this one.
        if (i > 0) try self.comments(out, file, i - 1, i, t, true);
        while (i < first) : (i += 1) try out.print(self.a, "{s}{s}\n", .{ t, mem.trimEnd(u8, file.token(i), " \r\n") });
    }

    fn isPub(file: *File, node: Node.Index) bool {
        const tree = &file.tree;
        var t = tree.firstToken(node);
        while (true) : (t += 1) switch (tree.tokenTag(t)) {
            .keyword_pub => return true,
            .keyword_export, .keyword_extern, .keyword_inline, .keyword_noinline, .string_literal => {},
            else => return false,
        };
    }

    /// Runs `body`'s gaps into the score of one declaration.
    fn score(self: *Converter, before: usize) void {
        self.seen += 1;
        if (self.gap_count == before) self.whole += 1;
    }

    /// The function's own scope: generic parameters stand for themselves.
    fn declScope(self: *Converter, f: *Func) Error!*Scope {
        const sc = try self.a.create(Scope);
        sc.* = .{ .parent = f.scope, .file = f.file, .func = f };
        const mode = try self.receiverOf(f);
        for (try self.types.params(f.file, f.node), 0..) |p, i| {
            if (p.name.len == 0) continue;
            var l: types.Local = .{ .is_param = true, .is_comptime = p.is_comptime };
            if (p.is_type) {
                l.ty = .{ .meta = try self.types.new(.{ .param = .{
                    .name = try names.pascal(self.a, p.name),
                    .like = if (self.types.given.getPtr(types.Types.place(f, i))) |x| x else null,
                } }) };
            } else if (p.is_any) {
                const kind, const t = try self.anyKind(f, i);
                l.ty = t;
                l.why = try self.print("anytype, {s}", .{@tagName(kind)});
                if (kind == .@"a function") l.funcs = self.sites.get(types.Types.place(f, i)).?.items;
                if (kind == .@"any type, operators only") {
                    l.ty = .{ .param = .{ .name = try self.print("P{d}", .{i}) } };
                }
                if (kind == .@"fixed set of methods" or kind == .@"asks for the type") {
                    if (self.sites.get(types.Types.place(f, i))) |list| {
                        for (list.items) |given| {
                            // The caller is generic too, and its parameter's name means nothing here.
                            const x = if (given == .param and given.param.like != null) given.param.like.?.* else given;
                            if (!x.known() or
                                x == .param or
                                x == .tuple or
                                x == .comptime_int or
                                x == .enum_literal or
                                x == .null)
                            {
                                continue;
                            }
                            l.ty = .{ .param = .{
                                .name = try self.print("P{d}", .{i}),
                                .like = try self.types.new(x),
                            } };
                            break;
                        }
                    }
                }
            } else if (p.node) |n| {
                l.ty = try self.types.eval(sc, n);
                if (p.is_comptime) l.text = try names.upper(self.a, p.name);
            }
            if (i == 0 and mode != .none) l.text = "self";
            if (self.isAllocator(l.ty)) {
                l.is_allocator = true;
                l.text = try names.snake(self.a, p.name);
            }
            try sc.names.put(self.a, p.name, l);
        }
        return sc;
    }

    pub fn anyKind(self: *Converter, f: *Func, index_: usize) Error!struct { AnyKind, Ty } {
        const tree = &f.file.tree;
        const ps = try self.types.params(f.file, f.node);
        const name = ps[index_].name;
        const list: []const Ty = if (self.sites.get(types.Types.place(f, index_))) |l| l.items else &.{};
        var asks = false;
        var methods = false;
        var t = tree.firstToken(f.node);
        const last = tree.lastToken(f.node);
        while (t < last) : (t += 1) {
            if (tree.tokenTag(t) != .identifier or !mem.eql(u8, f.file.token(t), name)) continue;
            if (t > 1 and
                tree.tokenTag(t - 1) == .l_paren and
                tree.tokenTag(t - 2) == .builtin and
                mem.eql(u8, f.file.token(t - 2), "@TypeOf"))
            {
                asks = true;
            }
            if (tree.tokenTag(t + 1) == .period) methods = true;
        }
        if (list.len == 1 and
            list[0].known() and
            list[0] != .param and
            list[0] != .comptime_int and
            list[0] != .meta and
            list[0] != .enum_literal and
            list[0] != .null)
        {
            return .{ .@"one concrete type", list[0] };
        }
        if (list.len == 0) return .{ .@"no call seen", .unknown };
        if (for (list) |x| {
            if (x != .func) break false;
        } else true) return .{ .@"a function", .unknown };
        for (list) |x| if (x == .param and x.param.like == null) return .{ .@"any type, operators only", .unknown };
        for (list) |x| if (x == .unknown) return .{ .@"caller not resolved", .unknown };
        for (list) |x| {
            if (x == .tuple or x == .comptime_int or x == .enum_literal or x == .null) {
                return .{ if (asks) .@"asks for the type" else .@"rows or comptime literals", .unknown };
            }
        }
        if (asks) return .{ .@"asks for the type", .unknown };
        if (methods) return .{ .@"fixed set of methods", .unknown };
        return .{ .@"any type, operators only", .unknown };
    }

    fn function(self: *Converter, out: *ArrayList(u8), f: *Func, owner: ?*Inst) Error!void {
        const file = f.file;
        const tree = &file.tree;
        const before = self.gap_count;
        const node = f.node;
        const t = try self.tab();
        var buffer: [1]Node.Index = undefined;
        const proto = tree.fullFnProto(&buffer, node).?;
        const result = proto.ast.return_type.unwrap() orelse return;
        if (mem.eql(u8, file.text(result), "type")) return self.genericType(out, f);
        defer self.score(before);
        try self.docs(out, file, node, t);
        const old_bounds = self.bounds;
        self.bounds = .empty;
        defer self.bounds = old_bounds;
        const sc = try self.declScope(f);
        const mode = try self.receiverOf(f);
        const ps = try self.types.params(file, node);
        self.alloc_name = "";
        self.tried = false;
        var life: []const u8 = "";
        const back0 = try self.types.eval(sc, result);
        const inferred = tree.tokenTag(tree.firstToken(result) - 1) == .bang;
        const back: Ty = if (inferred)
            .{ .result = .{ .set = &Ty{ .err = null }, .ok = try self.types.new(back0) } }
        else
            back0;
        const back_borrows = try self.borrows(back);
        var borrowed_params: usize = 0;
        for (ps, 0..) |p, i| {
            if (sc.names.get(p.name)) |l| {
                if (!p.is_type and
                    !(i == 0 and mode == .value) and
                    try self.borrows(l.ty) and
                    !self.isAllocator(l.ty))
                {
                    borrowed_params += 1;
                }
            }
        }
        const by_self = mode == .shared or mode == .unique;
        if (back_borrows and borrowed_params == 0 and !by_self) {
            life = static_life;
        } else if (back_borrows and borrowed_params > 1 and !by_self) {
            life = "'x";
        }
        var generics: ArrayList([]const u8) = .empty;
        if (mem.eql(u8, life, "'x")) try generics.append(self.a, "'x");
        var params: ArrayList(u8) = .empty;
        var using: ArrayList(u8) = .empty;
        for (ps, 0..) |p, i| {
            const l = sc.names.get(p.name) orelse
                types.Local{ .ty = if (p.node) |n| try self.types.eval(sc, n) else .unknown };
            const at = p.node orelse node;
            if (p.is_type) {
                try generics.append(self.a, l.ty.meta.param.name);
                continue;
            }
            if (p.is_comptime) {
                const g = try self.tyText(l.ty, static_life, at);
                if (l.ty != .int and l.ty != .bool and l.ty.known()) {
                    _ = try self.gap("comptime parameter that is not a number, bool or type", at);
                }
                try generics.append(self.a, try self.print("const {s}: {s}", .{ l.text orelse "_", g }));
                continue;
            }
            // Only one can be bound; the others are ordinary values.
            if (l.is_allocator and using.items.len == 0) {
                self.uses_alloc = true;
                self.alloc_name = l.text.?;
                try using.print(self.a, "using {s}: Alloc<'_> ", .{l.text.?});
                continue;
            }
            if (params.items.len != 0) try params.appendSlice(self.a, ", ");
            if (i == 0 and mode != .none) {
                try params.appendSlice(self.a, switch (mode) {
                    .value => "self",
                    .shared => "&self",
                    else => "&mut self",
                });
                continue;
            }
            if (p.is_any) {
                const kind, _ = try self.anyKind(f, i);
                if (l.ty == .param) {
                    try generics.append(self.a, l.ty.param.name);
                    if (kind != .@"any type, operators only") {
                        _ = try self.gap(try self.print("anytype: {s}", .{@tagName(kind)}), node);
                    }
                } else if (!l.ty.known()) {
                    try params.appendSlice(
                        self.a,
                        (try self.gap(try self.print("anytype: {s}", .{@tagName(kind)}), node)).text,
                    );
                    continue;
                }
            }
            const label = if (p.name.len == 0 or mem.eql(u8, p.name, "_")) "_" else try names.snake(self.a, p.name);
            try params.print(self.a, "{s}: {s}", .{
                label,
                try self.tyText(l.ty, if (mem.eql(u8, life, "'x")) life else "", at),
            });
        }
        if (proto.ast.callconv_expr != .none) _ = try self.gap("callconv", node);
        if (proto.extern_export_inline_token) |x| switch (tree.tokenTag(x)) {
            .keyword_extern => _ = try self.gap("extern function", node),
            .keyword_export => _ = try self.gap("export function", node),
            else => {},
        };
        const back_text = if (back == .void) "" else try self.print("-> {s} ", .{try self.tyText(back, life, result)});
        self.ret = back;
        self.loops = .empty;
        const old_here = self.here;
        self.here = owner;
        defer self.here = old_here;
        if (tree.nodeTag(node) != .fn_decl) {
            try out.print(self.a, "{s}{s};\n", .{ t, (try self.gap("function without a body", node)).text });
            return;
        }
        const body = tree.nodeData(node).node_and_node[1];
        const tail: []const u8 = if (back == .result and back.result.ok.* == .void and !try self.diverges(sc, body))
            "Ok(())"
        else
            "";
        self.alloc_around = "";
        const text = try self.bindAround(try self.block(sc, body, tail));
        var gens: ArrayList(u8) = .empty;
        for (generics.items) |g| {
            if (gens.items.len != 0) try gens.appendSlice(self.a, ", ");
            try gens.appendSlice(self.a, g);
            if (mem.indexOfScalar(u8, g, ' ') == null and g[0] != '\'') {
                try gens.appendSlice(self.a, ": Copy");
                for (self.bounds.keys()) |b| {
                    if (mem.startsWith(u8, b, g) and b[g.len] == ':') {
                        try gens.print(self.a, " + {s}", .{b[g.len + 2 ..]});
                    }
                }
            }
        }
        const const_fn: []const u8 = "";
        try out.print(self.a, "{s}{s}{s}fn {s}{s}({s}) {s}{s}{s}\n", .{
            t,
            if (isPub(file, node)) "pub " else "",
            const_fn,
            try names.snake(self.a, f.name),
            if (gens.items.len != 0) try self.print("<{s}>", .{gens.items}) else "",
            params.items,
            back_text,
            using.items,
            text,
        });
    }

    fn genericType(self: *Converter, out: *ArrayList(u8), f: *Func) Error!void {
        const before = self.gap_count;
        const sc = try self.declScope(f);
        const t = try self.types.typeReturned(f, sc);
        var buffer: [2]Node.Index = undefined;
        if (t != .meta or
            t.meta.* != .inst or
            t.meta.inst.decl.file != f.file or
            f.file.tree.fullContainerDecl(&buffer, t.meta.inst.decl.node) == null)
        {
            defer self.score(before);
            try out.print(self.a, "{s}{s};\n", .{
                try self.tab(),
                (try self.gap("function that computes a type", f.node)).text,
            });
            return;
        }
        const statements = f.file.tree.blockStatements(&buffer, f.file.tree.nodeData(f.node).node_and_node[1]) orelse
            &.{};
        if (statements.len != 1) _ = try self.gap("generic type with statements before it", f.node);
        try self.docs(out, f.file, f.node, try self.tab());
        try self.pending.append(self.a, t.meta.inst);
        self.score(before);
    }

    fn container(self: *Converter, inst: *Inst) Error!void {
        const d = inst.decl;
        if (d.emitted) return;
        d.emitted = true;
        const before = self.gap_count;
        const file = d.file;
        const old_bounds = self.bounds;
        self.bounds = .empty;
        defer self.bounds = old_bounds;
        const old_indent = self.indent;
        self.indent = 0;
        defer self.indent = old_indent;
        const namespace = d.node == .root and d.fields.count() == 0;
        var free: ArrayList(u8) = .empty;
        var assoc: ArrayList(u8) = .empty;
        var fields: ArrayList(u8) = .empty;
        const me: Ty = .{ .inst = inst };
        const name = if (namespace) "" else try self.nameOf(d);
        const node: Node.Index = if (d.node == .root)
            (if (d.fields.count() != 0) d.fields.values()[0] else .root)
        else
            d.node;
        const life: []const u8 = if (!namespace and try self.borrows(me)) "'a" else "";
        self.here = if (namespace) null else inst;
        if (!namespace) {
            if (d.kind == .@"opaque") _ = try self.gap("opaque", node);
            if (d.kind == .@"union" and !d.tagged) _ = try self.gap("bare union", node);
            if (d.kind == .@"enum" and d.arg == null) {}
            for (d.fields.keys(), d.fields.values()) |fname, fnode| {
                const field_ = file.tree.fullContainerField(fnode).?;
                if (!(fnode == d.fields.values()[0])) try self.docs(&fields, file, fnode, "    ") else {
                    const first = file.tree.firstToken(fnode);
                    var i = first;
                    while (i > 0 and file.tree.tokenTag(i - 1) == .doc_comment) i -= 1;
                    while (i < first) : (i += 1) try fields.print(self.a, "    {s}\n", .{file.token(i)});
                }
                const value = field_.ast.value_expr.unwrap();
                if (d.kind != .@"struct") {
                    if (d.open) continue;
                    try fields.print(self.a, "    {s}", .{try names.pascal(self.a, fname)});
                    if (d.kind == .@"union") {
                        const ft = (try self.types.fieldType(inst, fname)).?;
                        if (ft != .void) try fields.print(self.a, "({s})", .{try self.tyText(ft, life, fnode)});
                    }
                    if (value) |v| {
                        try fields.print(self.a, " = {s}", .{(try self.expr(
                            inst.scope,
                            v,
                            try self.types.backing(d, inst.scope),
                        )).text});
                    }
                    try fields.appendSlice(self.a, ",\n");
                    continue;
                }
                const ft = (try self.types.fieldType(inst, fname)).?;
                if (ft == .ptr and ft.ptr.size == .one and !ft.ptr.is_const) {
                    _ = try self.gap("stored mutable pointer", fnode);
                }
                if (field_.ast.align_expr != .none) _ = try self.gap("aligned field", fnode);
                const ftext = try self.tyText(ft, life, fnode);
                if (ascii.isDigit(fname[0])) try fields.print(self.a, "    pub {s},\n", .{ftext}) else {
                    try fields.print(self.a, "    pub {s}: {s}", .{ try names.snake(self.a, fname), ftext });
                    if (value) |v| try fields.print(self.a, " = {s}", .{(try self.expr(inst.scope, v, ft)).text});
                    try fields.appendSlice(self.a, ",\n");
                }
            }
            self.score(before);
        }
        const tree = &file.tree;
        var buffer: [2]Node.Index = undefined;
        const members = if (d.node == .root)
            tree.rootDecls()
        else
            tree.fullContainerDecl(&buffer, d.node).?.ast.members;
        for (members) |m| {
            if (tree.fullContainerField(m) != null) continue;
            self.indent = if (namespace) 0 else 1;
            self.alloc_name = "";
            self.loops = .empty;
            const to = if (namespace) &free else &assoc;
            const start = to.items.len;
            try self.memberItem(inst, m, to, &free);
            if (to.items.len != start) try to.append(self.a, '\n');
        }
        self.indent = 0;
        var gens: ArrayList(u8) = .empty;
        var args: ArrayList(u8) = .empty;
        if (life.len != 0) {
            try gens.appendSlice(self.a, life);
            try args.appendSlice(self.a, life);
        }
        if (inst.origin != null) {
            for (inst.scope.parent.?.names.keys(), inst.scope.parent.?.names.values()) |_, l| {
                if (!l.is_param) continue;
                if (gens.items.len != 0) {
                    try gens.appendSlice(self.a, ", ");
                    try args.appendSlice(self.a, ", ");
                }
                if (l.ty == .meta and l.ty.meta.* == .param) {
                    const p = l.ty.meta.param.name;
                    try gens.print(self.a, "{s}: Copy", .{p});
                    for (self.bounds.keys()) |b| {
                        if (mem.startsWith(u8, b, p) and b[p.len] == ':') {
                            try gens.print(self.a, " + {s}", .{b[p.len + 2 ..]});
                        }
                    }
                    try args.appendSlice(self.a, p);
                } else {
                    try gens.print(self.a, "const {s}: {s}", .{ l.text orelse "_", try self.tyText(l.ty, "", node) });
                    try args.appendSlice(self.a, l.text orelse "_");
                }
            }
        }
        const g = if (gens.items.len != 0) try self.print("<{s}>", .{gens.items}) else "";
        const a = if (args.items.len != 0) try self.print("<{s}>", .{args.items}) else "";
        const out = &self.items;
        if (!namespace) {
            const copy = try self.copies(me);
            const backing = try self.types.backing(d, inst.scope);
            if (d.kind == .@"enum" or (d.kind == .@"union" and d.tagged)) {
                if (d.open) {
                    const under = try self.tyText(backing, "", node);
                    try out.print(
                        self.a,
                        "#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]\npub struct {s}(pub {s});\n\n",
                        .{ name, under },
                    );
                    var next: i128 = 0;
                    var consts: ArrayList(u8) = .empty;
                    for (d.fields.keys(), d.fields.values()) |fname, fnode| {
                        if (tree.fullContainerField(fnode).?.ast.value_expr.unwrap()) |v| {
                            const text = (try self.expr(inst.scope, v, backing)).text;
                            next = (try self.types.int(inst.scope, v)) orelse blk: {
                                _ = try self.gap("enum value not a plain number", fnode);
                                break :blk 0;
                            };
                            try consts.print(self.a, "    pub const {s}: Self = Self({s});\n", .{
                                try names.upper(self.a, fname),
                                text,
                            });
                        } else try consts.print(self.a, "    pub const {s}: Self = Self({d});\n", .{
                            try names.upper(self.a, fname),
                            next,
                        });
                        next += 1;
                    }
                    if (consts.items.len != 0) try out.print(self.a, "impl {s} {{\n{s}}}\n\n", .{ name, consts.items });
                } else {
                    if (copy) {
                        try out.print(
                            self.a,
                            "#[derive(Clone, Copy, PartialEq{s}, Debug)]\n",
                            .{if (d.kind == .@"enum") ", Eq, PartialOrd, Ord, Hash" else ""},
                        );
                    }
                    if (d.kind == .@"enum" and d.arg != null and backing == .int and !odd(backing)) {
                        try out.print(self.a, "#[repr({s})]\n", .{try self.intText(backing.int)});
                    }
                    try out.print(self.a, "pub enum {s}{s} {{\n{s}}}\n\n", .{ name, g, fields.items });
                }
                if (d.needs_name or d.needs_from or d.needs_try or d.needs_all) {
                    try self.helpers(inst, name, g, a, backing);
                }
                if (d.tags) |tags| {
                    const other = try self.nameOf(tags.decl);
                    try out.print(
                        self.a,
                        "#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]\npub enum {s} {{\n",
                        .{other},
                    );
                    for (d.fields.keys()) |f| try out.print(self.a, "    {s},\n", .{try names.pascal(self.a, f)});
                    try out.print(
                        self.a,
                        "}}\n\nimpl{s} {s}{s} {{\n    pub fn tag(&self) -> {s} {{\n        match self {{\n",
                        .{ g, name, a, other },
                    );
                    for (d.fields.keys()) |f| {
                        const v = try names.pascal(self.a, f);
                        try out.print(self.a, "            Self::{s}{s} => {s}::{s},\n", .{
                            v,
                            if ((try self.types.fieldType(inst, f)).? == .void) "" else "(_)",
                            other,
                            v,
                        });
                    }
                    try out.appendSlice(self.a, "        }\n    }\n}\n\n");
                    if (tags.decl.needs_name or tags.decl.needs_from or tags.decl.needs_try or tags.decl.needs_all) {
                        try self.helpers(tags, other, "", "", try self.types.backing(tags.decl, tags.scope));
                    }
                }
            } else {
                var narrow = false;
                for (d.fields.keys()) |f| narrow = narrow or odd((try self.types.fieldType(inst, f)) orelse .unknown);
                narrow = (narrow or d.@"packed") and self.options.released and copy;
                if (copy) {
                    try out.appendSlice(
                        self.a,
                        if (narrow) "#[derive(Clone, Copy)]\n" else "#[derive(Clone, Copy, PartialEq, Debug)]\n",
                    );
                }
                if (d.@"packed") try out.appendSlice(self.a, "#[repr(packed)]\n");
                if (d.@"extern") try out.appendSlice(self.a, "#[repr(C)]\n");
                if (d.fields.count() != 0 and ascii.isDigit(d.fields.keys()[0][0])) {
                    try out.print(self.a, "pub struct {s}{s}(\n{s});\n\n", .{ name, g, fields.items });
                } else try out.print(self.a, "pub struct {s}{s} {{\n{s}}}\n\n", .{ name, g, fields.items });
                if (narrow) {
                    // The released compiler derives nothing over an integer of odd width.
                    try out.print(
                        self.a,
                        "impl{s} PartialEq for {s}{s} {{\n    fn eq(&self, other: &Self) -> bool {{\n        true",
                        .{ g, name, a },
                    );
                    for (d.fields.keys()) |f| {
                        const as: []const u8 = if (odd((try self.types.fieldType(inst, f)) orelse .unknown))
                            " as i128"
                        else
                            "";
                        const n = try names.snake(self.a, f);
                        try out.print(self.a, " && (self.{s}{s}) == (other.{s}{s})", .{ n, as, n, as });
                    }
                    try out.print(
                        self.a,
                        "\n    }}\n}}\n\nimpl{s} core::fmt::Debug for {s}{s} {{\n    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{\n        f.write_str(\"{s}\")\n    }}\n}}\n\n",
                        .{ g, name, a, name },
                    );
                }
            }
            if (assoc.items.len != 0) {
                try out.print(self.a, "impl{s} {s}{s} {{\n{s}}}\n\n", .{
                    g,
                    name,
                    a,
                    mem.trimEnd(u8, assoc.items, "\n").ptr[0 .. mem.trimEnd(u8, assoc.items, "\n").len + 1],
                });
            }
        }
        try out.appendSlice(self.a, free.items);
        self.here = null;
    }

    fn helpers(self: *Converter, inst: *Inst, name: []const u8, g: []const u8, a: []const u8, backing: Ty) Error!void {
        const d = inst.decl;
        const out = &self.items;
        try out.print(self.a, "impl{s} {s}{s} {{\n", .{ g, name, a });
        if (d.needs_name) {
            try out.appendSlice(self.a, "    pub fn tag_name(&self) -> &'static [u8] {\n        match self {\n");
            for (d.fields.keys()) |f| {
                const v = try names.pascal(self.a, f);
                const none = d.kind == .@"enum" or (try self.types.fieldType(inst, f)).? == .void;
                try out.print(self.a, "            Self::{s}{s} => b\"{s}\",\n", .{
                    v,
                    if (none) "" else "(_)",
                    if (f[0] == '@') f[2 .. f.len - 1] else f,
                });
            }
            try out.appendSlice(self.a, "        }\n    }\n");
        }
        if (d.needs_all) {
            try out.appendSlice(self.a, "    pub const ALL: &'static [Self] = &[");
            for (d.fields.keys(), 0..) |f, i| {
                try out.print(self.a, "{s}Self::{s}", .{ if (i == 0) "" else ", ", try names.pascal(self.a, f) });
            }
            try out.appendSlice(self.a, "];\n");
        }
        for ([_]bool{ d.needs_from, d.needs_try }, [_][3][]const u8{
            .{ "from_int", "Self", "" },
            .{ "try_from_int", "Option<Self>", "Some(" },
        }) |needed, form| {
            if (needed) {
                try out.print(self.a, "    pub fn {s}(value: {s}) -> {s} {{\n        match value {{\n", .{
                    form[0], try self.tyText(backing, "", d.node),
                    form[1],
                });
                const checked = form[2].len != 0;
                var next: i128 = 0;
                for (d.fields.keys(), d.fields.values()) |f, node| {
                    if (d.file.tree.fullContainerField(node).?.ast.value_expr.unwrap()) |v| {
                        next = (try self.types.int(inst.scope, v)) orelse blk: {
                            _ = try self.gap("enum value not a plain number", node);
                            break :blk next;
                        };
                    }
                    try out.print(self.a, "            {d} => {s}Self::{s}{s},\n", .{
                        next,                     form[2], try names.pascal(self.a, f),
                        if (checked) ")" else "",
                    });
                    next += 1;
                }
                const all = d.fields.count() == @as(u128, 1) << @intCast(@min(backing.int.width(), 100));
                if (!all) {
                    try out.appendSlice(
                        self.a,
                        if (checked) "            _ => None,\n" else "            _ => panic!(\"no such value\"),\n",
                    );
                }
                try out.appendSlice(self.a, "        }\n    }\n");
            }
        }
        try out.appendSlice(self.a, "}\n\n");
    }

    fn memberItem(
        self: *Converter,
        inst: *Inst,
        node: Node.Index,
        out: *ArrayList(u8),
        free: *ArrayList(u8),
    ) Error!void {
        const file = inst.decl.file;
        const tree = &file.tree;
        const before = self.gap_count;
        const t = try self.tab();
        switch (tree.nodeTag(node)) {
            .test_decl => {
                defer self.score(before);
                const old = self.indent;
                self.indent = 0;
                defer self.indent = old;
                const token, const body = tree.nodeData(node).opt_token_and_node;
                const label = if (token.unwrap()) |x| file.token(x) else "unnamed";
                const name = try names.snake(self.a, mem.trim(u8, label, "\""));
                try self.docs(free, file, node, "");
                self.ret = .{ .result = .{ .set = &Ty{ .err = null }, .ok = &Ty.void_ } };
                self.tried = false;
                const sc = try self.types.scopeIn(inst.scope);
                self.alloc_around = "";
                self.needs_heap = false;
                var text = try self.block(sc, body, "Ok(())");
                if (self.needs_heap and mem.indexOf(u8, text, "= heap.alloc() {") == null) {
                    self.alloc_around = "heap.alloc()";
                    text = try self.bindAround(text);
                }
                if (self.needs_heap) {
                    try free.print(self.a, "{s}fn test_{s}(heap: Heap) -> Result<(), {s}> {s}\n\n", .{
                        if (self.options.released)
                            "// The released compiler grants a test no heap: called from `main`.\npub "
                        else
                            "#[test]\n",
                        name,
                        try self.errText(.{ .err = null }, node),
                        text,
                    });
                } else {
                    try free.print(self.a, "#[test]\nfn test_{s}() -> Result<(), {s}> {s}\n\n", .{
                        name, try self.errText(.{ .err = null }, node),
                        text,
                    });
                }
                return;
            },
            .@"comptime" => {
                defer self.score(before);
                const sc = try self.types.scopeIn(inst.scope);
                try free.print(self.a, "const _: () = {s};\n", .{try self.block(sc, tree.nodeData(node).node, "")});
                return;
            },
            else => {},
        }
        const v = tree.fullVarDecl(node) orelse {
            const ty = try self.types.memberType(inst, node);
            if (ty != .func) return;
            // A generic type is an item of its own; everything else stays with its container.
            return self.function(out, ty.func, ty.func.inst);
        };
        defer self.score(before);
        const name = file.token(v.ast.mut_token + 1);
        const ty = try self.types.memberType(inst, node);
        if (ty == .meta) {
            const m = ty.meta.*;
            switch (m) {
                .inst => |i| {
                    if (i.decl.file == file and i.decl.node != .root and v.ast.init_node.unwrap() == i.decl.node) {
                        return self.pending.append(self.a, i);
                    }
                    return; // a use of a type names the type itself
                },
                .err => {
                    if (!self.options.released) {
                        try free.print(self.a, "pub type {s} = {s};\n", .{
                            try names.pascal(self.a, name),
                            try self.errText(m, node),
                        });
                    }
                    return;
                },
                else => {
                    try free.print(self.a, "{s}type {s} = {s};\n", .{
                        if (isPub(file, node)) "pub " else "", try names.pascal(self.a, name),
                        try self.tyText(m, static_life, node),
                    });
                    return;
                },
            }
        }
        if (ty == .func) return; // calls go to the function itself
        try self.docs(out, file, node, t);
        if (tree.tokenTag(v.ast.mut_token) == .keyword_var) {
            try out.print(self.a, "{s}{s};\n", .{ t, (try self.gap("mutable global", node)).text });
            return;
        }
        const init = v.ast.init_node.unwrap() orelse {
            try out.print(self.a, "{s}{s};\n", .{ t, (try self.gap("extern variable", node)).text });
            return;
        };
        // The module itself; what is read from it is converted, or a gap, where it is read.
        if (mem.eql(u8, file.text(init), "@import(\"builtin\")")) return;
        if (!ty.known()) {
            try out.print(self.a, "{s}{s};\n", .{ t, (try self.gap("constant of unresolved type", node)).text });
            return;
        }
        var x = try self.expr(inst.scope, init, ty);
        if (ty == .comptime_int and mem.endsWith(u8, x.text, "::MAX")) {
            x = .{
                .text = try self.print("{s} as {s}", .{ x.text, numberType(ty, try self.types.int(inst.scope, init)) }),
                .ty = ty,
            };
        }
        const type_text = if (ty == .comptime_int or ty == .comptime_float)
            numberType(ty, try self.types.int(inst.scope, init))
        else
            try self.tyText(ty, static_life, node);
        try out.print(self.a, "{s}{s}const {s}: {s} = {s};\n", .{
            t,                             if (isPub(file, node)) "pub " else "",
            try names.upper(self.a, name), type_text,
            x.text,
        });
    }

    /// One Zig file to one Blaze module.
    pub fn convertFile(self: *Converter, file: *File) Error![]const u8 {
        self.file = file;
        self.items = .empty;
        self.pending = .empty;
        self.uses = .empty;
        self.uses_alloc = false;
        self.steps = 0;
        self.here = null;
        self.indent = 0;
        const root = try self.types.root(file);
        try self.container(root);
        while (self.pending.items.len != 0) {
            const next = self.pending.orderedRemove(0);
            try self.container(next);
        }
        var head: ArrayList(u8) = .empty;
        const tree = &file.tree;
        for (tree.tokens.items(.tag), 0..) |tag, i| {
            if (tag != .container_doc_comment) break;
            try head.print(self.a, "{s}\n", .{mem.trimEnd(u8, file.token(@intCast(i)), " \r\n")});
        }
        for (std.enums.values(Held)) |h| {
            if (self.uses.contains(h)) try head.print(self.a, "use std::cap::{s};\n", .{h.name()});
        }
        if (mem.indexOf(u8, self.items.items, "heap: Heap") != null) {
            try head.appendSlice(self.a, "use std::mem::Heap;\n");
        }
        if (self.uses_alloc) try head.appendSlice(self.a, "use std::mem::Alloc;\n");
        if (head.items.len != 0) try head.append(self.a, '\n');
        try head.appendSlice(self.a, self.items.items);
        const text = mem.trimEnd(u8, head.items, "\n");
        return self.print("{s}\n", .{text});
    }

    /// Forgets what a pass wrote and keeps what it learned.
    pub fn restart(self: *Converter, final: bool) void {
        self.final = final;
        self.sites = self.next;
        self.next = .empty;
        self.seen = 0;
        self.whole = 0;
        self.gap_count = 0;
        var it = self.types.decls.valueIterator();
        while (it.next()) |d| d.*.emitted = false;
    }

    pub fn modulePath(self: *Converter, file: *File) Error![]const u8 {
        const path_text = (try self.module(file))["crate::".len..];
        return mem.replaceOwned(u8, self.a, path_text, "::", "/");
    }

    pub fn report(self: *Converter, out: *std.Io.Writer, program: *prog.Program, top: usize) !void {
        try self.gaps.print(out, "gaps", top);
        var kinds: Counts = .{};
        for (program.files.items) |file| {
            for (0..file.tree.nodes.len) |i| {
                const node: Node.Index = @fromBackingInt(@intCast(i));
                if (file.tree.nodeTag(node) != .fn_decl) continue;
                var f: Func = .{ .file = file, .node = node, .scope = undefined, .name = "", .inst = null };
                for (try self.types.params(file, node), 0..) |p, n| {
                    if (p.is_any) {
                        const kind, _ = try self.anyKind(&f, n);
                        try kinds.add(self.a, @tagName(kind));
                    }
                }
            }
        }
        try kinds.print(out, "anytype parameters by what they are given", 10);
        const share = if (self.seen == 0)
            0
        else
            @as(f64, @floatFromInt(self.whole)) * 100 / @as(f64, @floatFromInt(self.seen));
        try out.print(
            "\n{d} of {d} declarations without a gap ({d:.1}%), {d} gaps, {d} files. Not compiled: a declaration without a gap may still be refused.\n",
            .{ self.whole, self.seen, share, self.gap_count, program.files.items.len },
        );
    }

    pub fn supportFile(self: *Converter) Error![]const u8 {
        var out: ArrayList(u8) = .empty;
        try out.appendSlice(self.a, "//! Functions of Zig's library that Blaze's slices do not have.\n");
        for (self.support.keys()) |k| try out.print(self.a, "\n{s}", .{library.support.get(k).?});
        return out.items;
    }

    pub fn errorsFile(self: *Converter) Error![]const u8 {
        var out: ArrayList(u8) = .empty;
        if (!self.options.released) {
            for (self.errors.keys()) |e| {
                try out.print(
                    self.a,
                    "#[derive(Clone, Copy, PartialEq, Eq, Debug)]\npub struct {s};\n",
                    .{try names.pascal(self.a, e)},
                );
            }
            return out.items;
        }
        try out.appendSlice(self.a, "#[derive(Clone, Copy, PartialEq, Eq, Debug)]\npub enum Fault {\n    None_,\n");
        for (self.errors.keys()) |e| try out.print(self.a, "    {s},\n", .{try names.pascal(self.a, e)});
        try out.appendSlice(
            self.a,
            "}\n\nimpl Fault {\n    pub fn name(self) -> &'static [u8] {\n        match self {\n            Fault::None_ => b\"\",\n",
        );
        for (self.errors.keys()) |e| {
            try out.print(self.a, "            Fault::{s} => b\"{s}\",\n", .{ try names.pascal(self.a, e), e });
        }
        try out.appendSlice(self.a, "        }\n    }\n}\n");
        return out.items;
    }
};
