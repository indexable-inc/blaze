//! What declarations and signatures say about a value's type, across files and into the
//! Zig standard library's source. Not a type checker: whatever is not evident is `unknown`,
//! and the converter then writes a gap instead of choosing.
//!
//! Why the syntax tree and not ZIR: ZIR resolves names in one file but has no types either,
//! and it drops comments, names of temporaries and the shape of loops, which the output keeps.
const std = @import("std");
const prog = @import("program.zig");
const Ast = prog.Ast;
const Node = Ast.Node;
const File = prog.File;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const AutoHashMapUnmanaged = std.AutoHashMapUnmanaged;
const fmt = std.fmt;
const fs = std.fs;
const math = std.math;
const mem = std.mem;

pub const Int = struct {
    signed: bool,
    /// 0 is pointer sized.
    bits: u16,
    pub const usize_: Int = .{ .signed = false, .bits = 0 };

    pub fn eql(l: Int, r: Int) bool {
        return l.signed == r.signed and l.bits == r.bits;
    }

    pub fn width(self: Int) u16 {
        return if (self.bits == 0) 64 else self.bits;
    }

    pub fn holds(self: Int, value: i128) bool {
        const bits = self.width() - @intFromBool(self.signed);
        if (value < 0) return self.signed and (bits >= 127 or value >= -(@as(i128, 1) << @intCast(bits)));
        return bits >= 127 or value < @as(i128, 1) << @intCast(bits);
    }

    /// The least and greatest value; the greatest of `u128` is cut to what `i128` holds.
    pub fn range(self: Int) [2]i128 {
        const bits: u7 = @intCast(@min(self.width() - @intFromBool(self.signed), 127));
        const high = @as(i128, math.maxInt(i128)) >> (127 - bits);
        return .{ if (self.signed) -high - 1 else 0, high };
    }

    /// Whether every value of `self` is a value of `to`.
    pub fn fits(self: Int, to: Int) bool {
        if (self.signed and !to.signed) return false;
        return self.width() + @intFromBool(to.signed and !self.signed) <= to.width();
    }
};

pub const Size = enum { one, many, slice, c };
pub const Ref = struct { scope: *Scope, node: Node.Index };

pub const Ty = union(enum) {
    unknown,
    void,
    noreturn,
    bool,
    null,
    undefined,
    enum_literal,
    comptime_int,
    comptime_float,
    anyopaque,
    int: Int,
    float: u16,
    /// A generic parameter, inside the function or type that declares it.
    param: struct {
        name: []const u8,
        /// One of the types it is given: a trait over them would say what this one's members say.
        like: ?*const Ty = null,
    },
    optional: *const Ty,
    result: struct { set: *const Ty, ok: *const Ty },
    /// An error value. The set when it is written down.
    err: ?Ref,
    ptr: struct { child: *const Ty, size: Size, is_const: bool, sentinel: bool = false },
    array: struct { child: *const Ty, len: ?Ref, text: []const u8 = "" },
    vector: struct { child: *const Ty, len: ?Ref },
    tuple: []const Ty,
    inst: *Inst,
    func: *Func,
    fn_ptr: Ref,
    /// The value is itself a type.
    meta: *const Ty,

    pub const void_: Ty = .void;
    pub const bool_: Ty = .bool;
    pub const u8_: Ty = .{ .int = .{ .signed = false, .bits = 8 } };
    pub const u32_: Ty = .{ .int = .{ .signed = false, .bits = 32 } };
    pub const usize_: Ty = .{ .int = .usize_ };
    pub const i128_: Ty = .{ .int = .{ .signed = true, .bits = 128 } };

    pub fn known(self: Ty) bool {
        return self != .unknown;
    }

    /// The pointee of a one-item pointer, else the type itself.
    pub fn place(self: Ty) Ty {
        return if (self == .ptr and self.ptr.size == .one) self.ptr.child.* else self;
    }

    /// The type whose members a generic value has.
    pub fn shape(self: Ty) Ty {
        const t = self.place();
        return if (t == .param and t.param.like != null) t.param.like.?.place() else t;
    }

    /// The element of a slice, array, vector, or of a pointer to one.
    pub fn element(self: Ty) Ty {
        const t = self.place();
        return switch (t) {
            .ptr => |p| p.child.*,
            .array => |x| x.child.*,
            .vector => |x| x.child.*,
            else => .unknown,
        };
    }
};

pub const Kind = enum { @"struct", @"enum", @"union", @"opaque" };

pub const Decl = struct {
    file: *File,
    node: Node.Index,
    kind: Kind,
    name: []const u8,
    parent: ?*Decl,
    members: std.array_hash_map.String(Node.Index) = .empty,
    fields: std.array_hash_map.String(Node.Index) = .empty,
    /// `enum(u32)`, `union(Tag)`, `packed struct(u64)`.
    arg: ?Node.Index = null,
    /// A union with a tag; every enum.
    tagged: bool = false,
    @"packed": bool = false,
    @"extern": bool = false,
    /// An enum that ends in `_`: any backing value is a value of it.
    open: bool = false,
    borrows: enum { unasked, asking, no, yes } = .unasked,
    copies: enum { unasked, asking, no, yes } = .unasked,
    /// Helpers the converted code calls; written after the file is done.
    needs_name: bool = false,
    needs_from: bool = false,
    needs_try: bool = false,
    needs_all: bool = false,
    emitted: bool = false,
    /// Made by `@Enum`: it is an enum, and which names it has is not known here.
    computed: bool = false,
    /// The enum of a union's tags, once something names it, and back.
    tags: ?*Inst = null,
    of_union: ?*Inst = null,

    pub fn has(self: *const Decl, name: []const u8) bool {
        return self.kind != .@"struct" and (self.computed or self.fields.contains(name));
    }
};

/// A container as seen from one place: a generic one has the arguments in `scope`.
pub const Inst = struct {
    decl: *Decl,
    /// Members are resolved here.
    scope: *Scope,
    /// The function that returned it, for a generic container.
    origin: ?*Func = null,
    args: []const Ty = &.{},
};

pub const Func = struct {
    file: *File,
    /// `fn_decl` or a prototype.
    node: Node.Index,
    scope: *Scope,
    name: []const u8,
    /// The container it is declared in; null for a file's own function.
    inst: ?*Inst,
    /// Called as `value.f()`, so the first parameter is given.
    bound: bool = false,
};

pub const Local = struct {
    ty: Ty = .unknown,
    /// How the output names it, when not by its own name.
    text: ?[]const u8 = null,
    mutable: bool = false,
    is_param: bool = false,
    is_comptime: bool = false,
    is_allocator: bool = false,
    value: ?Ref = null,
    /// The functions an `anytype` parameter is given, when it is given only functions.
    funcs: []const Ty = &.{},
    /// Why `ty` is unknown.
    why: []const u8 = "",
};

pub const Scope = struct {
    parent: ?*Scope,
    file: *File,
    /// The container whose members this scope adds.
    inst: ?*Inst = null,
    /// The declaration being typed is a member here, so a body's locals do not hide it.
    names: std.array_hash_map.String(Local) = .empty,
    label: []const u8 = "",
    /// The function this body belongs to.
    func: ?*Func = null,
};

pub const Found = union(enum) { local: *Local, member: struct { inst: *Inst, node: Node.Index }, none };

pub const Types = struct {
    a: A,
    program: *prog.Program,
    roots: AutoHashMapUnmanaged(*File, *Inst) = .empty,
    decls: AutoHashMapUnmanaged(struct { *File, Node.Index }, *Decl) = .empty,
    insts: std.StringHashMapUnmanaged(*Inst) = .empty,
    member_types: AutoHashMapUnmanaged(struct { *Inst, Node.Index }, Ty) = .empty,
    depth: u32 = 0,
    /// The first type each type parameter is given, by function and place.
    given: AutoHashMapUnmanaged(struct { *File, u32 }, Ty) = .empty,

    pub const Error = A.Error;

    pub fn new(self: *Types, value: Ty) Error!*const Ty {
        const p = try self.a.create(Ty);
        p.* = value;
        return p;
    }

    pub fn scopeIn(self: *Types, parent: *Scope) Error!*Scope {
        const s = try self.a.create(Scope);
        s.* = .{ .parent = parent, .file = parent.file, .func = parent.func };
        return s;
    }

    pub fn root(self: *Types, file: *File) Error!*Inst {
        if (self.roots.get(file)) |inst| return inst;
        const inst = try self.a.create(Inst);
        const scope = try self.a.create(Scope);
        scope.* = .{ .parent = null, .file = file, .inst = inst };
        const base = fs.path.stem(file.path);
        const decl = try self.declare(
            file,
            .root,
            if (mem.eql(u8, base, "mod") or mem.eql(u8, base, "main"))
                fs.path.basename(fs.path.dirname(file.path) orelse base)
            else
                base,
            null,
        );
        inst.* = .{ .decl = decl, .scope = scope };
        try self.roots.put(self.a, file, inst);
        return inst;
    }

    /// The one `Decl` of a container's syntax. `name` counts the first time only.
    pub fn declare(self: *Types, file: *File, node: Node.Index, name: []const u8, parent: ?*Decl) Error!*Decl {
        const slot = try self.decls.getOrPut(self.a, .{ file, node });
        if (slot.found_existing) return slot.value_ptr.*;
        const d = try self.a.create(Decl);
        slot.value_ptr.* = d;
        d.* = .{ .file = file, .node = node, .kind = .@"struct", .name = name, .parent = parent };
        const tree = &file.tree;
        var members: []const Node.Index = undefined;
        var buffer: [2]Node.Index = undefined;
        if (node == .root) {
            members = tree.rootDecls();
            d.name = try @import("names.zig").pascal(self.a, name);
        } else {
            const full = tree.fullContainerDecl(&buffer, node).?;
            members = full.ast.members;
            d.arg = full.ast.arg.unwrap();
            if (full.layout_token) |t| switch (tree.tokenTag(t)) {
                .keyword_packed => d.@"packed" = true,
                .keyword_extern => d.@"extern" = true,
                else => {},
            };
            d.kind = switch (tree.tokenTag(full.ast.main_token)) {
                .keyword_struct => .@"struct",
                .keyword_enum => .@"enum",
                .keyword_union => .@"union",
                else => .@"opaque",
            };
            d.tagged = d.kind == .@"enum" or
                (d.kind == .@"union" and (full.ast.enum_token != null or (d.arg != null and !d.@"packed")));
        }
        for (members) |member| {
            if (tree.fullContainerField(member)) |field| {
                const field_name = file.token(field.ast.main_token);
                if (d.kind == .@"enum" and mem.eql(u8, field_name, "_")) {
                    d.open = true;
                    continue;
                }
                try d.fields.put(
                    self.a,
                    if (field.ast.tuple_like and d.kind == .@"struct")
                        try fmt.allocPrint(self.a, "{d}", .{d.fields.count()})
                    else
                        field_name,
                    member,
                );
            } else if (memberName(file, member)) |member_name| {
                try d.members.put(self.a, member_name, member);
            }
        }
        return d;
    }

    pub fn memberName(file: *const File, member: Node.Index) ?[]const u8 {
        const tree = &file.tree;
        if (tree.fullVarDecl(member)) |v| return file.token(v.ast.mut_token + 1);
        var buffer: [1]Node.Index = undefined;
        if (tree.fullFnProto(&buffer, member)) |f| return if (f.name_token) |t| file.token(t) else null;
        return null;
    }

    pub fn lookup(self: *Types, scope: *Scope, name: []const u8) Error!Found {
        _ = self;
        var at: ?*Scope = scope;
        while (at) |s| : (at = s.parent) {
            if (s.names.getPtr(name)) |local| return .{ .local = local };
            if (s.inst) |inst| {
                if (inst.decl.members.get(name)) |node| return .{ .member = .{ .inst = inst, .node = node } };
            }
        }
        return .none;
    }

    pub fn thisInst(scope: *Scope) ?*Inst {
        var at: ?*Scope = scope;
        while (at) |s| : (at = s.parent) if (s.inst) |inst| return inst;
        return null;
    }

    /// The type of a container's `const`, `var` or `fn`.
    pub fn memberType(self: *Types, inst: *Inst, node: Node.Index) Error!Ty {
        const slot = try self.member_types.getOrPut(self.a, .{ inst, node });
        if (slot.found_existing) return slot.value_ptr.*;
        slot.value_ptr.* = .unknown; // what a cycle sees
        const file = inst.decl.file;
        const tree = &file.tree;
        var ty: Ty = .unknown;
        if (tree.fullVarDecl(node)) |v| {
            ty = try self.varType(inst.scope, v, inst.decl);
        } else {
            const f = try self.a.create(Func);
            f.* = .{
                .file = file,
                .node = node,
                .scope = inst.scope,
                .name = memberName(file, node) orelse "",
                .inst = if (inst.decl.node == .root and inst.decl.fields.count() == 0) null else inst,
            };
            ty = .{ .func = f };
        }
        try self.member_types.put(self.a, .{ inst, node }, ty);
        return ty;
    }

    pub fn varType(self: *Types, scope: *Scope, v: Ast.full.VarDecl, parent: ?*Decl) Error!Ty {
        if (v.ast.type_node.unwrap()) |t| {
            const ty = try self.eval(scope, t);
            if (ty == .array and ty.array.len == null) {
                if (v.ast.init_node.unwrap()) |init| {
                    const value = try self.of(scope, init);
                    if (value == .array) return value;
                }
            }
            return ty;
        }
        const init = v.ast.init_node.unwrap() orelse return .unknown;
        const name = scope.file.token(v.ast.mut_token + 1);
        const tree = &scope.file.tree;
        var buffer: [2]Node.Index = undefined;
        if (tree.fullContainerDecl(&buffer, init) != null) _ = try self.declare(scope.file, init, name, parent);
        const ty = try self.of(scope, init);
        if (!ty.known() and std.ascii.isUpper(name[0]) and mem.indexOf(u8, scope.file.text(init), "@Enum(") != null) {
            const inst = try self.a.create(Inst);
            const d = try self.a.create(Decl);
            d.* = .{
                .file = scope.file,
                .node = init,
                .kind = .@"enum",
                .name = name,
                .parent = parent,
                .tagged = true,
                .computed = true,
                .emitted = true,
            };
            inst.* = .{ .decl = d, .scope = scope };
            return self.metaOf(.{ .inst = inst });
        }
        if (ty == .meta and ty.meta.* == .inst) {
            const d = ty.meta.inst.decl;
            if (d.name.len == 0) d.name = name;
        }
        return ty;
    }

    /// The type an expression in type position means.
    pub fn eval(self: *Types, scope: *Scope, node: Node.Index) Error!Ty {
        const t = try self.of(scope, node);
        return switch (t) {
            .meta => |m| m.*,
            else => .unknown,
        };
    }

    fn metaOf(self: *Types, t: Ty) Error!Ty {
        return .{ .meta = try self.new(t) };
    }

    pub fn primitive(self: *Types, name: []const u8) Error!?Ty {
        const plain = std.StaticStringMap(Ty).initComptime(.{
            .{ "bool", Ty.bool },
            .{ "void", Ty.void },
            .{ "noreturn", Ty.noreturn },
            .{ "usize", Ty.usize_ },
            .{ "isize", Ty{ .int = .{ .signed = true, .bits = 0 } } },
            .{ "comptime_int", Ty.comptime_int },
            .{ "comptime_float", Ty.comptime_float },
            .{ "anyopaque", Ty.anyopaque },
            .{ "f16", Ty{ .float = 16 } },
            .{ "f32", Ty{ .float = 32 } },
            .{ "f64", Ty{ .float = 64 } },
            .{ "f128", Ty{ .float = 128 } },
            .{ "type", Ty.unknown },
            .{ "anyerror", Ty{ .err = null } },
            .{ "c_int", Ty{ .int = .{ .signed = true, .bits = 32 } } },
            .{ "c_uint", Ty{ .int = .{ .signed = false, .bits = 32 } } },
            .{ "c_long", Ty{ .int = .{ .signed = true, .bits = 64 } } },
            .{ "c_ulong", Ty{ .int = .{ .signed = false, .bits = 64 } } },
            .{ "c_char", Ty{ .int = .{ .signed = true, .bits = 8 } } },
            .{ "c_short", Ty{ .int = .{ .signed = true, .bits = 16 } } },
            .{ "c_ushort", Ty{ .int = .{ .signed = false, .bits = 16 } } },
            .{ "c_longlong", Ty{ .int = .{ .signed = true, .bits = 64 } } },
        });
        if (plain.get(name)) |t| return try self.metaOf(t);
        if (name.len > 1 and (name[0] == 'u' or name[0] == 'i')) {
            if (fmt.parseInt(u16, name[1..], 10)) |bits| {
                return try self.metaOf(.{ .int = .{ .signed = name[0] == 'i', .bits = bits } });
            } else |_| {}
        }
        if (mem.eql(u8, name, "true") or mem.eql(u8, name, "false")) return .bool;
        if (mem.eql(u8, name, "null")) return .null;
        if (mem.eql(u8, name, "undefined")) return .undefined;
        return null;
    }

    pub fn instantiate(self: *Types, scope: *Scope, node: Node.Index, name: []const u8) Error!*Inst {
        const parent = thisInst(scope);
        const d = try self.declare(scope.file, node, name, if (parent) |p| p.decl else null);
        // One per scope that can hold arguments; `scope` is stable for a container's members.
        const key = try fmt.allocPrint(self.a, "{x}:{x}", .{ @intFromPtr(d), @intFromPtr(scope) });
        const slot = try self.insts.getOrPut(self.a, key);
        if (slot.found_existing) return slot.value_ptr.*;
        const inst = try self.a.create(Inst);
        const inner = try self.a.create(Scope);
        inner.* = .{ .parent = scope, .file = scope.file, .inst = inst };
        inst.* = .{ .decl = d, .scope = inner };
        slot.value_ptr.* = inst;
        return inst;
    }

    /// The type of an expression, or `.meta` for an expression that is a type.
    pub fn of(self: *Types, scope: *Scope, node: Node.Index) Error!Ty {
        if (self.depth > 60) return .unknown;
        self.depth += 1;
        defer self.depth -= 1;
        const file = scope.file;
        const tree = &file.tree;
        const data = tree.nodeData(node);
        switch (tree.nodeTag(node)) {
            .identifier => {
                const name = file.token(tree.nodeMainToken(node));
                return switch (try self.lookup(scope, name)) {
                    .local => |l| l.ty,
                    .member => |m| self.memberType(m.inst, m.node),
                    .none => (try self.primitive(name)) orelse .unknown,
                };
            },
            .number_literal => {
                const text = file.token(tree.nodeMainToken(node));
                return if (std.zig.parseNumberLiteral(text) == .float) .comptime_float else .comptime_int;
            },
            .char_literal => return .comptime_int,
            .enum_literal => return .enum_literal,
            .string_literal, .multiline_string_literal => return .{ .ptr = .{
                .size = .one,
                .is_const = true,
                .child = try self.new(.{ .array = .{ .child = &Ty.u8_, .len = null, .text = "str" } }),
            } },
            .unreachable_literal => return .noreturn,
            .grouped_expression => return self.of(scope, data.node_and_token[0]),
            .@"comptime", .@"nosuspend" => return self.of(scope, data.node),
            .error_value => return .{ .err = null },
            .error_set_decl, .merge_error_sets => return self.metaOf(.{ .err = .{ .scope = scope, .node = node } }),
            .field_access => return self.fieldOf(scope, data.node_and_token[0], file.token(data.node_and_token[1])),
            .unwrap_optional => {
                const t = try self.of(scope, data.node_and_token[0]);
                return if (t == .optional) t.optional.* else if (t == .ptr and t.ptr.size == .c) t else .unknown;
            },
            .deref => {
                const t = try self.of(scope, data.node);
                if (t == .param and t.param.like != null and t.param.like.?.* == .ptr) {
                    return t.param.like.?.ptr.child.*;
                }
                return if (t == .ptr) t.ptr.child.* else .unknown;
            },
            .array_access => {
                const t = try self.of(scope, data.node_and_node[0]);
                if (t.place() == .tuple) {
                    const items = t.place().tuple;
                    const i = (try self.int(scope, data.node_and_node[1])) orelse return .unknown;
                    return if (i >= 0 and i < items.len) items[@intCast(i)] else .unknown;
                }
                return t.element();
            },
            .slice, .slice_open, .slice_sentinel => return self.sliceOf(scope, node),
            .address_of => {
                const t = try self.of(scope, data.node);
                if (!t.known() or t == .meta) return .unknown;
                return .{ .ptr = .{
                    .child = try self.new(t),
                    .size = .one,
                    .is_const = !(try self.isMutable(scope, data.node)),
                } };
            },
            .bool_and,
            .bool_or,
            .bool_not,
            .equal_equal,
            .bang_equal,
            .less_than,
            .greater_than,
            .less_or_equal,
            .greater_or_equal,
            => {
                if (tree.nodeTag(node) != .bool_not and
                    tree.nodeTag(node) != .bool_and and
                    tree.nodeTag(node) != .bool_or)
                {
                    const l = try self.of(scope, data.node_and_node[0]);
                    if (l == .vector) return .{ .vector = .{ .child = &Ty.bool_, .len = l.vector.len } };
                }
                return .bool;
            },
            .negation, .negation_wrap, .bit_not => return self.of(scope, data.node),
            .@"try" => {
                const t = try self.of(scope, data.node);
                return if (t == .result) t.result.ok.* else .unknown;
            },
            .add,
            .sub,
            .mul,
            .div,
            .mod,
            .add_wrap,
            .sub_wrap,
            .mul_wrap,
            .add_sat,
            .sub_sat,
            .mul_sat,
            .bit_and,
            .bit_or,
            .bit_xor,
            => {
                const l = try self.of(scope, data.node_and_node[0]);
                const r = try self.of(scope, data.node_and_node[1]);
                // Many-item pointer arithmetic keeps the pointer.
                if (l == .ptr) return if (r == .ptr) Ty.usize_ else l;
                return peer(l, r);
            },
            .shl, .shr, .shl_sat => return self.of(scope, data.node_and_node[0]),
            .@"orelse" => {
                const l = try self.of(scope, data.node_and_node[0]);
                const r = try self.of(scope, data.node_and_node[1]);
                if (l != .optional) return .unknown;
                return if (r == .optional or r == .null) l else peer(l.optional.*, r);
            },
            .@"catch" => {
                const l = try self.of(scope, data.node_and_node[0]);
                return if (l == .result) l.result.ok.* else .unknown;
            },
            .@"return", .@"break", .@"continue" => return .noreturn,
            .optional_type => return self.metaOf(.{ .optional = try self.new(try self.eval(scope, data.node)) }),
            .error_union => return self.metaOf(.{ .result = .{
                .set = try self.new(try self.eval(scope, data.node_and_node[0])),
                .ok = try self.new(try self.eval(scope, data.node_and_node[1])),
            } }),
            .array_type, .array_type_sentinel => {
                const t = tree.fullArrayType(node).?;
                const inferred = mem.eql(u8, file.text(t.ast.elem_count), "_");
                return self.metaOf(.{ .array = .{
                    .child = try self.new(try self.eval(scope, t.ast.elem_type)),
                    .len = if (inferred) null else .{ .scope = scope, .node = t.ast.elem_count },
                } });
            },
            .ptr_type_aligned, .ptr_type_sentinel, .ptr_type, .ptr_type_bit_range => {
                const t = tree.fullPtrType(node).?;
                const child = try self.eval(scope, t.ast.child_type);
                return self.metaOf(.{ .ptr = .{
                    .child = try self.new(child),
                    .is_const = t.const_token != null,
                    .sentinel = t.ast.sentinel != .none,
                    .size = switch (t.size) {
                        .one => .one,
                        .many => .many,
                        .slice => .slice,
                        .c => .c,
                    },
                } });
            },
            .fn_proto_simple, .fn_proto_multi, .fn_proto_one, .fn_proto => return self.metaOf(.{ .fn_ptr = .{
                .scope = scope,
                .node = node,
            } }),
            .container_decl,
            .container_decl_trailing,
            .container_decl_two,
            .container_decl_two_trailing,
            .container_decl_arg,
            .container_decl_arg_trailing,
            .tagged_union,
            .tagged_union_trailing,
            .tagged_union_two,
            .tagged_union_two_trailing,
            .tagged_union_enum_tag,
            .tagged_union_enum_tag_trailing,
            => {
                const inst = try self.instantiate(scope, node, "");
                // `struct { A, B }` with nothing else is Blaze's tuple.
                const d = inst.decl;
                if (d.kind == .@"struct" and
                    !d.@"packed" and
                    !d.@"extern" and
                    d.fields.count() != 0 and
                    d.members.count() == 0 and
                    std.ascii.isDigit(d.fields.keys()[0][0]))
                {
                    const items = try self.a.alloc(Ty, d.fields.count());
                    for (items, d.fields.keys()) |*to, name| to.* = (try self.fieldType(inst, name)) orelse .unknown;
                    return self.metaOf(.{ .tuple = items });
                }
                return self.metaOf(.{ .inst = inst });
            },
            .builtin_call, .builtin_call_comma, .builtin_call_two, .builtin_call_two_comma => return self.builtinOf(
                scope,
                node,
            ),
            .call, .call_comma, .call_one, .call_one_comma => {
                var buffer: [1]Node.Index = undefined;
                const call = tree.fullCall(&buffer, node).?;
                const callee = try self.of(scope, call.ast.fn_expr);
                if (callee == .fn_ptr) {
                    var b: [1]Node.Index = undefined;
                    const proto = callee.fn_ptr.scope.file.tree.fullFnProto(&b, callee.fn_ptr.node) orelse
                        return .unknown;
                    return self.eval(callee.fn_ptr.scope, proto.ast.return_type.unwrap() orelse return .unknown);
                }
                if (callee == .ptr and callee.ptr.child.* == .fn_ptr) {
                    const r = callee.ptr.child.fn_ptr;
                    var b: [1]Node.Index = undefined;
                    const proto = r.scope.file.tree.fullFnProto(&b, r.node) orelse return .unknown;
                    return self.eval(r.scope, proto.ast.return_type.unwrap() orelse return .unknown);
                }
                if (callee != .func) return .unknown;
                if (!callee.func.file.ours) if (try self.reflected(callee.func, scope, call.ast)) |t| return t;
                return self.returnOf(callee.func, scope, call.ast.params);
            },
            .struct_init, .struct_init_comma, .struct_init_one, .struct_init_one_comma => {
                var buffer: [2]Node.Index = undefined;
                return self.eval(
                    scope,
                    tree.fullStructInit(&buffer, node).?.ast.type_expr.unwrap() orelse return .unknown,
                );
            },
            .array_init, .array_init_comma, .array_init_one, .array_init_one_comma => {
                var buffer: [2]Node.Index = undefined;
                const full = tree.fullArrayInit(&buffer, node).?;
                var t = try self.eval(scope, full.ast.type_expr.unwrap() orelse return .unknown);
                if (t == .array and t.array.len == null) {
                    t.array.text = try fmt.allocPrint(self.a, "{d}", .{full.ast.elements.len});
                }
                return t;
            },
            .if_simple, .@"if" => {
                const full = tree.fullIf(node).?;
                const other = full.ast.else_expr.unwrap() orelse return .void;
                const inner = try self.scopeIn(scope);
                if (full.payload_token) |t| {
                    const c = try self.of(scope, full.ast.cond_expr);
                    const name = file.token(if (tree.tokenTag(t) == .asterisk) t + 1 else t);
                    try inner.names.put(self.a, name, .{ .ty = switch (c) {
                        .optional => |o| o.*,
                        .result => |r| r.ok.*,
                        else => .unknown,
                    } });
                }
                return peer(try self.of(inner, full.ast.then_expr), try self.of(scope, other));
            },
            .@"switch", .switch_comma => {
                const full = tree.fullSwitch(node).?;
                var ty: Ty = .noreturn;
                for (full.ast.cases) |c| {
                    const case = tree.fullSwitchCase(c).?;
                    // The converter knows what a capture is; here it would be left out of the peers.
                    if (case.payload_token != null) return .unknown;
                    ty = peer(ty, try self.of(scope, case.ast.target_expr));
                }
                return if (ty == .noreturn) .unknown else ty;
            },
            // A labelled block's type needs every `break` below it, with their locals: see `Converter.probe`.
            .block,
            .block_semicolon,
            .block_two,
            .block_two_semicolon,
            => return if (tree.tokenTag(tree.firstToken(node)) == .identifier) .unknown else .void,
            else => return .unknown,
        }
    }

    /// The enum of a union's tags, as `std.meta.Tag` gives it.
    pub fn tagsOf(self: *Types, inst: *Inst) Error!?Ty {
        const d = inst.decl;
        if (d.kind != .@"union" or !d.tagged) return null;
        if (d.arg) |arg| {
            if (!mem.eql(u8, d.file.text(arg), "enum")) {
                const t = try self.eval(inst.scope, arg);
                if (t == .inst) return t;
            }
        }
        if (d.tags == null) {
            const tags = try self.a.create(Decl);
            tags.* = .{
                .file = d.file,
                .node = d.node,
                .kind = .@"enum",
                .name = try fmt.allocPrint(self.a, "{s}Tag", .{d.name}),
                .parent = d.parent,
                .fields = d.fields,
                .tagged = true,
                .emitted = true,
                .of_union = inst,
            };
            const made = try self.a.create(Inst);
            made.* = .{ .decl = tags, .scope = inst.scope };
            d.tags = made;
        }
        return .{ .inst = d.tags.? };
    }

    /// The innermost part of an expression whose type is unknown, as a name to count by.
    pub fn cause(self: *Types, scope: *Scope, node: Node.Index) Error![]const u8 {
        const file = scope.file;
        const tree = &file.tree;
        const data = tree.nodeData(node);
        const base: ?Node.Index = switch (tree.nodeTag(node)) {
            .field_access, .unwrap_optional, .grouped_expression => data.node_and_token[0],
            .@"try", .deref, .address_of, .negation, .bit_not, .bool_not => data.node,
            .array_access, .shl, .shr, .@"catch", .@"orelse" => data.node_and_node[0],
            .slice, .slice_open, .slice_sentinel => tree.fullSlice(node).?.ast.sliced,
            .call, .call_comma, .call_one, .call_one_comma => blk: {
                var buffer: [1]Node.Index = undefined;
                break :blk tree.fullCall(&buffer, node).?.ast.fn_expr;
            },
            .equal_equal,
            .bang_equal,
            .less_than,
            .greater_than,
            .less_or_equal,
            .greater_or_equal,
            .add,
            .sub,
            .mul,
            .div,
            .mod,
            .bit_and,
            .bit_or,
            .bit_xor,
            => blk: {
                const l, const r = data.node_and_node;
                break :blk if ((try self.of(scope, l)).known()) r else l;
            },
            else => null,
        };
        if (base) |b| {
            const t = try self.of(scope, b);
            if (!t.known()) return self.cause(scope, b);
            switch (tree.nodeTag(node)) {
                .call, .call_comma, .call_one, .call_one_comma => if (t == .func)
                    return fmt.allocPrint(self.a, "result of {s}{s}", .{
                        if (t.func.file.ours) "" else "std ",
                        t.func.name,
                    }),
                .field_access => {
                    const name = file.token(data.node_and_token[1]);
                    const p = if (t == .meta) t.meta.* else t.place();
                    if (p == .inst) {
                        return fmt.allocPrint(self.a, "{s}{s}.{s}", .{
                            if (p.inst.decl.file.ours) "" else "std ",
                            if (p.inst.decl.name.len == 0) "struct" else p.inst.decl.name,
                            name,
                        });
                    }
                    return fmt.allocPrint(self.a, "field of {s}", .{@tagName(p)});
                },
                else => {},
            }
            return fmt.allocPrint(self.a, "{s} on {s}", .{ @tagName(tree.nodeTag(node)), @tagName(t) });
        }
        if (tree.nodeTag(node) == .identifier) switch (try self.lookup(scope, file.token(tree.nodeMainToken(node)))) {
            .local => |l| return if (l.why.len != 0)
                l.why
            else if (l.ty.known())
                "place of unknown type"
            else if (l.is_param)
                "parameter"
            else
                "capture",
            .member => |m| {
                const v = m.inst.decl.file.tree.fullVarDecl(m.node) orelse return "declaration";
                const init = v.ast.init_node.unwrap() orelse return "extern variable";
                if (self.depth > 30) return "declaration";
                self.depth += 1;
                defer self.depth -= 1;
                return self.cause(m.inst.scope, v.ast.type_node.unwrap() orelse init);
            },
            .none => return "undeclared name",
        };
        return switch (tree.nodeTag(node)) {
            .builtin_call, .builtin_call_comma, .builtin_call_two, .builtin_call_two_comma => if (mem.startsWith(
                u8,
                file.text(node),
                "@import(\"",
            )) fmt.allocPrint(
                self.a,
                "{s}",
                .{mem.trimEnd(u8, file.text(node), " ")},
            ) else file.token(tree.nodeMainToken(node)),
            else => |tag| @tagName(tag),
        };
    }

    /// Library functions whose result comes from `@typeInfo`, which this pass does not run.
    fn reflected(self: *Types, f: *Func, scope: *Scope, call: Ast.full.Call.Components) Error!?Ty {
        const file = fs.path.basename(f.file.path);
        const eql = mem.eql;
        if (eql(u8, file, "meta.zig") and call.params.len == 1) {
            if (eql(u8, f.name, "Tag")) {
                const t = try self.eval(scope, call.params[0]);
                if (t != .inst) return null;
                if (t.inst.decl.kind == .@"enum") return try self.metaOf(try self.backing(t.inst.decl, t.inst.scope));
                return try self.metaOf((try self.tagsOf(t.inst)) orelse return null);
            }
            if (eql(u8, f.name, "activeTag")) {
                const t = (try self.of(scope, call.params[0])).place();
                return if (t == .inst) self.tagsOf(t.inst) else null;
            }
            if (eql(u8, f.name, "Child") or eql(u8, f.name, "Elem")) {
                const t = try self.eval(scope, call.params[0]);
                const child = if (t == .optional) t.optional.* else t.element();
                return if (child.known()) try self.metaOf(child) else null;
            }
        }
        if (eql(u8, file, "multi_array_list.zig") and eql(u8, f.name, "items") and call.params.len == 1) {
            const row = switch (try self.lookup(f.scope, "T")) {
                .local => |l| l.ty,
                else => return null,
            };
            const name = mem.trimStart(u8, scope.file.text(call.params[0]), ".");
            if (row != .meta or row.meta.* != .inst) return null;
            const t = (try self.fieldType(row.meta.inst, name)) orelse return null;
            return .{ .ptr = .{ .child = try self.new(t), .size = .slice, .is_const = false } };
        }
        return null;
    }

    /// Whether the place an expression names may be written.
    pub fn isMutable(self: *Types, scope: *Scope, node: Node.Index) Error!bool {
        const tree = &scope.file.tree;
        const data = tree.nodeData(node);
        switch (tree.nodeTag(node)) {
            .identifier => return switch (try self.lookup(scope, scope.file.token(tree.nodeMainToken(node)))) {
                .local => |l| l.mutable,
                .member => |m| if (m.inst.decl.file.tree.fullVarDecl(m.node)) |v|
                    m.inst.decl.file.tree.tokenTag(v.ast.mut_token) == .keyword_var
                else
                    false,
                .none => false,
            },
            .field_access, .array_access, .unwrap_optional => {
                const base = switch (tree.nodeTag(node)) {
                    .array_access => data.node_and_node[0],
                    else => data.node_and_token[0],
                };
                const t = try self.of(scope, base);
                if (t == .ptr) return !t.ptr.is_const;
                return self.isMutable(scope, base);
            },
            .deref => {
                const t = try self.of(scope, data.node);
                return t == .ptr and !t.ptr.is_const;
            },
            .slice, .slice_open, .slice_sentinel => {
                const base = tree.fullSlice(node).?.ast.sliced;
                const t = try self.of(scope, base);
                if (t == .ptr) return !t.ptr.is_const;
                return self.isMutable(scope, base);
            },
            .grouped_expression => return self.isMutable(scope, data.node_and_token[0]),
            else => return false,
        }
    }

    pub fn peer(l: Ty, r: Ty) Ty {
        if (l == .noreturn) return r;
        if (r == .noreturn) return l;
        if (l == .comptime_int or l == .undefined or l == .enum_literal) return r;
        if (r == .comptime_int or r == .undefined or r == .enum_literal) return l;
        if (l == .comptime_float) return r;
        if (r == .comptime_float) return l;
        if (!l.known() or !r.known()) return .unknown;
        if (l == .int and r == .int) return if (l.int.fits(r.int)) r else if (r.int.fits(l.int)) l else .unknown;
        if (l == .float and r == .float) return if (l.float >= r.float) l else r;
        if (l == .null) return if (r == .optional) r else .unknown;
        if (r == .null) return if (l == .optional) l else .unknown;
        if (l == .optional and r != .optional) return l;
        if (r == .optional and l != .optional) return r;
        if (l == .result and r != .result) return l;
        if (r == .result and l != .result) return r;
        return l;
    }

    fn sliceOf(self: *Types, scope: *Scope, node: Node.Index) Error!Ty {
        const full = scope.file.tree.fullSlice(node).?;
        const t = try self.of(scope, full.ast.sliced);
        const child = t.element();
        if (!child.known()) return .unknown;
        if (t == .ptr and t.ptr.size == .many and full.ast.end == .none) return t;
        const end = full.ast.end.unwrap();
        // `s[a..][0..n]` with a constant `n` is a pointer to an array.
        const is_const = if (t == .ptr) t.ptr.is_const else !(try self.isMutable(scope, full.ast.sliced));
        if (end) |e| {
            if (try self.int(scope, e)) |stop| {
                if (try self.int(scope, full.ast.start)) |start| {
                    if (stop >= start) {
                        return .{ .ptr = .{
                            .size = .one,
                            .is_const = is_const,
                            .child = try self.new(.{ .array = .{
                                .child = try self.new(child),
                                .len = null,
                                .text = try fmt.allocPrint(self.a, "{d}", .{stop - start}),
                            } }),
                        } };
                    }
                }
            }
        }
        return .{ .ptr = .{ .child = try self.new(child), .size = .slice, .is_const = is_const } };
    }

    pub fn fieldType(self: *Types, inst: *Inst, name: []const u8) Error!?Ty {
        const node = inst.decl.fields.get(name) orelse return null;
        const field = inst.decl.file.tree.fullContainerField(node).?;
        if (inst.decl.kind == .@"enum") return .{ .inst = inst };
        if (field.ast.tuple_like and inst.decl.kind == .@"union") return .void;
        const t = field.ast.type_expr.unwrap() orelse return .void;
        const tree = &inst.decl.file.tree;
        var buffer: [2]Node.Index = undefined;
        if (tree.fullContainerDecl(&buffer, t) != null) {
            var own = try @import("names.zig").pascal(self.a, name);
            own = try mem.concat(self.a, u8, &.{ inst.decl.name, own });
            return .{ .inst = try self.instantiate(inst.scope, t, own) };
        }
        return try self.eval(inst.scope, t);
    }

    pub fn fieldOf(self: *Types, scope: *Scope, base: Node.Index, name: []const u8) Error!Ty {
        const t = try self.of(scope, base);
        if (t == .meta) switch (t.meta.*) {
            .inst => |inst| {
                if (inst.decl.members.get(name)) |node| return self.memberType(inst, node);
                if (inst.decl.has(name)) return .{ .inst = inst };
                return .unknown;
            },
            .err => return .{ .err = t.meta.err },
            else => return .unknown,
        };
        const p = t.shape();
        switch (p) {
            .inst => |inst| {
                if (try self.fieldType(inst, name)) |f| return f;
                const node = inst.decl.members.get(name) orelse return .unknown;
                const m = try self.memberType(inst, node);
                if (m != .func) return m;
                const bound = try self.a.create(Func);
                bound.* = m.func.*;
                bound.bound = true;
                return .{ .func = bound };
            },
            .array => return if (mem.eql(u8, name, "len")) Ty.usize_ else .unknown,
            .ptr => |q| {
                if (q.size != .slice) return .unknown;
                if (mem.eql(u8, name, "len")) return Ty.usize_;
                if (mem.eql(u8, name, "ptr")) {
                    return .{ .ptr = .{ .child = q.child, .size = .many, .is_const = q.is_const } };
                }
                return .unknown;
            },
            .tuple => |items| {
                if (mem.eql(u8, name, "len")) return Ty.usize_;
                const i = fmt.parseInt(usize, name, 10) catch return .unknown;
                return if (i < items.len) items[i] else .unknown;
            },
            else => return .unknown,
        }
    }

    fn builtinOf(self: *Types, scope: *Scope, node: Node.Index) Error!Ty {
        const tree = &scope.file.tree;
        var buffer: [2]Node.Index = undefined;
        const args = tree.builtinCallParams(&buffer, node).?;
        const name = scope.file.token(tree.nodeMainToken(node))[1..];
        const Tag = enum {
            import,
            This,
            as,
            TypeOf,
            sizeOf,
            alignOf,
            bitSizeOf,
            offsetOf,
            intFromPtr,
            frameAddress,
            returnAddress,
            min,
            max,
            tagName,
            errorName,
            typeName,
            intFromBool,
            ctz,
            clz,
            popCount,
            FieldType,
            field,
            Vector,
            backingInt,
            hasField,
            hasDecl,
            divTrunc,
            divFloor,
            divExact,
            rem,
            mod,
            abs,
            sqrt,
            embedFile,
            Int,
            byteSwap,
            bitReverse,
            addWithOverflow,
            subWithOverflow,
            mulWithOverflow,
            atomicLoad,
            compileError,
            panic,
            memset,
            memcpy,
            memmove,
            reduce,
            constCast,
            alignCast,
            call,
        };
        switch (std.meta.stringToEnum(Tag, name) orelse return .unknown) {
            .import => {
                const text = scope.file.text(args[0]);
                const file = (try self.program.import(scope.file, text[1 .. text.len - 1])) orelse return .unknown;
                return self.metaOf(.{ .inst = try self.root(file) });
            },
            .This => return if (thisInst(scope)) |inst| self.metaOf(.{ .inst = inst }) else .unknown,
            .as => return self.eval(scope, args[0]),
            .TypeOf => {
                if (args.len != 1) return .unknown;
                const t = try self.of(scope, args[0]);
                return if (t.known()) self.metaOf(t) else .unknown;
            },
            .sizeOf, .alignOf, .bitSizeOf, .offsetOf => return .comptime_int,
            .intFromPtr, .frameAddress, .returnAddress => return Ty.usize_,
            .min, .max, .divTrunc, .divFloor, .divExact, .rem, .mod => return peer(
                try self.of(scope, args[0]),
                try self.of(scope, args[1]),
            ),
            .abs, .sqrt, .byteSwap, .bitReverse, .constCast, .alignCast => return self.of(scope, args[0]),
            .tagName, .errorName, .typeName, .embedFile => return .{ .ptr = .{
                .child = &Ty.u8_,
                .size = .slice,
                .is_const = true,
            } },
            .intFromBool => return .{ .int = .{ .signed = false, .bits = 1 } },
            .ctz, .clz, .popCount => {
                const t = try self.of(scope, args[0]);
                if (t != .int) return .unknown;
                return .{ .int = .{ .signed = false, .bits = math.log2_int(u16, t.int.width()) + 1 } };
            },
            .hasField, .hasDecl => return .bool,
            .Vector => return self.metaOf(.{ .vector = .{
                .child = try self.new(try self.eval(scope, args[1])),
                .len = .{ .scope = scope, .node = args[0] },
            } }),
            .backingInt => {
                const t = (try self.of(scope, args[0])).place();
                if (t != .inst) return .unknown;
                return self.backing(t.inst.decl, t.inst.scope);
            },
            .FieldType => {
                const t = try self.eval(scope, args[0]);
                if (t != .inst) return .unknown;
                const wanted = (try self.nameOf(scope, args[1])) orelse return .unknown;
                return self.metaOf((try self.fieldType(t.inst, wanted)) orelse return .unknown);
            },
            .addWithOverflow, .subWithOverflow, .mulWithOverflow => {
                const items = try self.a.alloc(Ty, 2);
                items[0] = peer(try self.of(scope, args[0]), try self.of(scope, args[1]));
                items[1] = .{ .int = .{ .signed = false, .bits = 1 } };
                return .{ .tuple = items };
            },
            .atomicLoad => return self.eval(scope, args[0]),
            .compileError, .panic => return .noreturn,
            .memset, .memcpy, .memmove => return .void,
            .reduce => return (try self.of(scope, args[1])).element(),
            else => return .unknown,
        }
    }

    /// The integer behind an enum or a packed struct, as written.
    pub fn backing(self: *Types, d: *Decl, scope: *Scope) Error!Ty {
        const arg = d.arg orelse {
            if (d.kind != .@"enum") return .unknown;
            const n = d.fields.count();
            return .{ .int = .{ .signed = false, .bits = if (n <= 1) 0 else math.log2_int_ceil(usize, n) } };
        };
        const outer = if (d.node == .root) scope else scope.parent orelse scope;
        const t = try self.eval(outer, arg);
        // `union(Tag)`: the tag's integer.
        if (t == .inst) return self.backing(t.inst.decl, t.inst.scope);
        return t;
    }

    pub const Param = struct {
        name: []const u8,
        node: ?Node.Index,
        is_comptime: bool,
        is_type: bool,
        is_any: bool,
        token: ?Ast.TokenIndex,
    };

    pub fn params(self: *Types, file: *File, node: Node.Index) Error![]const Param {
        const tree = &file.tree;
        var buffer: [1]Node.Index = undefined;
        const proto = tree.fullFnProto(&buffer, node) orelse return &.{};
        var list: ArrayList(Param) = .empty;
        var it = proto.iterate(tree);
        while (it.next()) |p| try list.append(self.a, .{
            .name = if (p.name_token) |t| file.token(t) else "",
            .node = p.type_expr,
            .is_comptime = if (p.comptime_noalias) |t| tree.tokenTag(t) == .keyword_comptime else false,
            .is_type = if (p.type_expr) |t| mem.eql(u8, file.text(t), "type") else false,
            .is_any = p.anytype_ellipsis3 != null and tree.tokenTag(p.anytype_ellipsis3.?) == .keyword_anytype,
            .token = p.name_token,
        });
        return list.items;
    }

    /// The function's scope for one call: its generic parameters bound to the arguments.
    pub fn callScope(self: *Types, f: *Func, caller: *Scope, args: []const Node.Index) Error!*Scope {
        const inner = try self.a.create(Scope);
        inner.* = .{ .parent = f.scope, .file = f.file, .func = f };
        var i: usize = 0;
        for (try self.params(f.file, f.node), 0..) |p, n| {
            const arg: ?Node.Index = if (f.bound and n == 0) null else if (i < args.len) blk: {
                i += 1;
                break :blk args[i - 1];
            } else null;
            var local: Local = .{ .is_param = true, .is_comptime = p.is_comptime };
            if (p.is_type) {
                local.ty = if (arg) |x| try self.of(caller, x) else .unknown;
            } else if (p.is_any) {
                local.ty = if (arg) |x| try self.of(caller, x) else .unknown;
            } else if (p.node) |t| {
                local.ty = try self.eval(inner, t);
                if (p.is_comptime) {
                    if (arg) |x| {
                        local.value = .{ .scope = caller, .node = x };
                    }
                }
            }
            if (p.name.len != 0) try inner.names.put(self.a, p.name, local);
        }
        return inner;
    }

    pub fn give(self: *Types, f: *const Func, index: usize, t: Ty) Error!void {
        if (!t.known() or t == .param) return;
        const slot = try self.given.getOrPut(self.a, place(f, index));
        if (!slot.found_existing) slot.value_ptr.* = t;
    }

    pub fn place(f: *const Func, index: usize) struct { *File, u32 } {
        return .{ f.file, @backingInt(f.node) * 32 + @as(u32, @intCast(index)) };
    }

    /// A name computed at compile time: `"x"`, or `@tagName` of a tag given by the caller.
    fn nameOf(self: *Types, scope: *Scope, node: Node.Index) Error!?[]const u8 {
        const tree = &scope.file.tree;
        switch (tree.nodeTag(node)) {
            .string_literal => {
                const text = scope.file.text(node);
                return text[1 .. text.len - 1];
            },
            .enum_literal => return scope.file.token(tree.nodeMainToken(node)),
            .field_access => return scope.file.token(tree.nodeData(node).node_and_token[1]),
            .identifier => switch (try self.lookup(scope, scope.file.token(tree.nodeMainToken(node)))) {
                .local => |l| return if (l.value) |v| self.nameOf(v.scope, v.node) else null,
                else => return null,
            },
            .builtin_call_two, .builtin_call_two_comma => {
                var buffer: [2]Node.Index = undefined;
                const args = tree.builtinCallParams(&buffer, node).?;
                return if (args.len == 1 and mem.eql(u8, scope.file.token(tree.nodeMainToken(node)), "@tagName"))
                    self.nameOf(scope, args[0])
                else
                    null;
            },
            else => return null,
        }
    }

    pub fn returnOf(self: *Types, f: *Func, caller: *Scope, args: []const Node.Index) Error!Ty {
        const tree = &f.file.tree;
        var buffer: [1]Node.Index = undefined;
        const proto = tree.fullFnProto(&buffer, f.node) orelse return .unknown;
        const node = proto.ast.return_type.unwrap() orelse return .unknown;
        const inner = try self.callScope(f, caller, args);
        if (mem.eql(u8, f.file.text(node), "type")) return self.typeReturned(f, inner);
        const ok = try self.eval(inner, node);
        // `!T` puts the bang before the type and outside its node.
        if (tree.tokenTag(tree.firstToken(node) - 1) == .bang) {
            return .{ .result = .{ .set = &Ty{ .err = null }, .ok = try self.new(ok) } };
        }
        return ok;
    }

    pub fn typeReturned(self: *Types, f: *Func, inner: *Scope) Error!Ty {
        const tree = &f.file.tree;
        if (tree.nodeTag(f.node) != .fn_decl) return .unknown;
        const body = tree.nodeData(f.node).node_and_node[1];
        var key: ArrayList(u8) = .empty;
        try key.print(self.a, "{x}:{d}", .{ @intFromPtr(f.file), @backingInt(f.node) });
        var args: ArrayList(Ty) = .empty;
        for (inner.names.values(), 0..) |l, i| {
            const t: Ty = if (l.ty == .meta) l.ty.meta.* else .unknown;
            try self.give(f, i, t);
            try args.append(self.a, t);
            try key.append(self.a, ',');
            if (l.value) |v| {
                try key.print(self.a, "{x}:{d}", .{ @intFromPtr(v.scope), @backingInt(v.node) });
            } else {
                try self.write(&key, t);
            }
        }
        if (self.insts.get(key.items)) |inst| return self.metaOf(.{ .inst = inst });
        var buffer: [2]Node.Index = undefined;
        const statements = tree.blockStatements(&buffer, body) orelse return .unknown;
        var i = statements.len;
        for (statements) |s| if (tree.fullVarDecl(s)) |v|
            try inner.names.put(self.a, f.file.token(v.ast.mut_token + 1), .{ .ty = try self.varType(inner, v, null) });
        while (i > 0) {
            i -= 1;
            if (tree.nodeTag(statements[i]) != .@"return") continue;
            const value = tree.nodeData(statements[i]).opt_node.unwrap() orelse return .unknown;
            const b = &buffer;
            if (tree.fullContainerDecl(b, value) != null) {
                const inst = try self.instantiate(inner, value, f.name);
                inst.decl.name = f.name;
                inst.origin = f;
                inst.args = args.items;
                try self.insts.put(self.a, key.items, inst);
                return self.metaOf(.{ .inst = inst });
            }
            return self.of(inner, value);
        }
        return .unknown;
    }

    /// A text equal for equal types, for keys.
    fn write(self: *Types, out: *ArrayList(u8), t: Ty) Error!void {
        const a = self.a;
        try out.appendSlice(a, @tagName(t));
        switch (t) {
            .int => |i| try out.print(a, "{}{d}", .{ i.signed, i.bits }),
            .float => |f| try out.print(a, "{d}", .{f}),
            .param => |p| try out.appendSlice(a, p.name),
            .optional, .meta => |c| try self.write(out, c.*),
            .result => |r| try self.write(out, r.ok.*),
            .ptr => |p| {
                try out.print(a, "{t}{}", .{ p.size, p.is_const });
                try self.write(out, p.child.*);
            },
            .array => |x| {
                if (x.len) |l| {
                    try out.print(a, "{x}:{d}", .{ @intFromPtr(l.scope), @backingInt(l.node) });
                } else {
                    try out.appendSlice(a, x.text);
                }
                try self.write(out, x.child.*);
            },
            .vector => |x| try self.write(out, x.child.*),
            .inst => |i| try out.print(a, "{x}", .{@intFromPtr(i)}),
            .fn_ptr => |r| try out.print(a, "{d}", .{@backingInt(r.node)}),
            else => {},
        }
    }

    pub fn same(self: *Types, l: Ty, r: Ty) Error!bool {
        var x: ArrayList(u8) = .empty;
        var y: ArrayList(u8) = .empty;
        try self.write(&x, l);
        try self.write(&y, r);
        return mem.eql(u8, x.items, y.items);
    }

    /// The value of a constant integer expression, when it is plain.
    pub fn int(self: *Types, scope: *Scope, node: Node.Index) Error!?i128 {
        if (self.depth > 60) return null;
        self.depth += 1;
        defer self.depth -= 1;
        const file = scope.file;
        const tree = &file.tree;
        const data = tree.nodeData(node);
        switch (tree.nodeTag(node)) {
            .number_literal => return switch (std.zig.parseNumberLiteral(file.token(tree.nodeMainToken(node)))) {
                .int => |v| v,
                else => null,
            },
            .char_literal => return switch (std.zig.parseCharLiteral(file.token(tree.nodeMainToken(node)))) {
                .success => |c| c,
                .failure => null,
            },
            .grouped_expression => return self.int(scope, data.node_and_token[0]),
            .negation => return if (try self.int(scope, data.node)) |v| -v else null,
            .identifier => switch (try self.lookup(scope, file.token(tree.nodeMainToken(node)))) {
                .member => |m| {
                    const v = m.inst.decl.file.tree.fullVarDecl(m.node) orelse return null;
                    if (m.inst.decl.file.tree.tokenTag(v.ast.mut_token) == .keyword_var) return null;
                    return self.int(m.inst.scope, v.ast.init_node.unwrap() orelse return null);
                },
                .local => |l| return if (l.value) |v| self.int(v.scope, v.node) else null,
                .none => return null,
            },
            .field_access => {
                const t = try self.of(scope, data.node_and_token[0]);
                if (t != .meta or t.meta.* != .inst) return null;
                const m = t.meta.inst.decl.members.get(file.token(data.node_and_token[1])) orelse return null;
                const v = t.meta.inst.decl.file.tree.fullVarDecl(m) orelse return null;
                return self.int(t.meta.inst.scope, v.ast.init_node.unwrap() orelse return null);
            },
            .builtin_call_two, .builtin_call_two_comma => {
                var buffer: [2]Node.Index = undefined;
                const args = tree.builtinCallParams(&buffer, node).?;
                const name = file.token(tree.nodeMainToken(node));
                if (args.len != 2) return null;
                if (mem.eql(u8, name, "@as")) return self.int(scope, args[1]);
                const Op = enum { @"@divTrunc", @"@divFloor", @"@rem", @"@mod", @"@min", @"@max" };
                const op = std.meta.stringToEnum(Op, name) orelse return null;
                const l = (try self.int(scope, args[0])) orelse return null;
                const r = (try self.int(scope, args[1])) orelse return null;
                return switch (op) {
                    .@"@min" => @min(l, r),
                    .@"@max" => @max(l, r),
                    else => if (r <= 0) null else switch (op) {
                        .@"@divTrunc" => @divTrunc(l, r),
                        .@"@divFloor" => @divFloor(l, r),
                        .@"@rem" => @rem(l, r),
                        else => @mod(l, r),
                    },
                };
            },
            .call_one => {
                const callee = try self.of(scope, data.node_and_opt_node[0]);
                const arg = data.node_and_opt_node[1].unwrap() orelse return null;
                if (callee != .func or callee.func.file.ours) return null;
                const t = try self.eval(scope, arg);
                if (t != .int or t.int.width() > 126) return null;
                const bits: u7 = @intCast(t.int.width() - @intFromBool(t.int.signed));
                if (mem.eql(u8, callee.func.name, "maxInt")) return (@as(i128, 1) << bits) - 1;
                if (mem.eql(u8, callee.func.name, "minInt")) return if (t.int.signed) -(@as(i128, 1) << bits) else 0;
                return null;
            },
            .add, .sub, .mul, .div, .shl, .shr, .mod, .bit_or, .bit_and => |tag| {
                const l = (try self.int(scope, data.node_and_node[0])) orelse return null;
                const r = (try self.int(scope, data.node_and_node[1])) orelse return null;
                return switch (tag) {
                    .add => math.add(i128, l, r) catch null,
                    .sub => math.sub(i128, l, r) catch null,
                    .mul => math.mul(i128, l, r) catch null,
                    .div => if (r == 0) null else @divTrunc(l, r),
                    .mod => if (r <= 0) null else @mod(l, r),
                    .shl => if (r < 0 or r > 126) null else math.shlExact(i128, l, @intCast(r)) catch null,
                    .shr => if (r < 0 or r > 126) null else l >> @intCast(r),
                    .bit_or => l | r,
                    .bit_and => l & r,
                    else => unreachable,
                };
            },
            else => return null,
        }
    }
};
