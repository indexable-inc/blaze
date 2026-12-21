//! Build the primitive impl index once, when the vendored sources change.
//! Keep Rust tokens (including bodies) opaque until a consumer needs them.
const std = @import("std");
const lexer = @import("front/lexer.zig");
const engine = @import("front/macro/mod.zig").MacroEngine;
const Source = struct {
    bytes: []const u8,
    lex: lexer.LexResult,

    fn init(a: std.mem.Allocator, bytes: []const u8) !Source {
        return .{ .bytes = bytes, .lex = try lexer.lex(a, bytes) };
    }

    fn tags(s: Source) []const lexer.TokenTag {
        return s.lex.tokens.items(.tag);
    }

    fn text(s: Source, i: usize) []const u8 {
        return s.lex.slice(s.bytes, i);
    }

    fn span(s: Source, first: usize, last: usize) []const u8 {
        const starts = s.lex.tokens.items(.start);
        return s.bytes[starts[first] .. starts[last] + s.lex.tokens.items(.len)[last]];
    }

    fn close(s: Source, open: usize) !usize {
        var depth: usize = 0;
        for (s.tags()[open..], open..) |tag, i| switch (tag) {
            .l_brace => depth += 1,
            .r_brace => {
                depth -= 1;
                if (depth == 0) return i;
            },
            else => {},
        };
        return error.UnclosedBody;
    }
};

pub fn main(init: std.process.Init) !void {
    const a = init.arena.allocator();
    const args = try init.minimal.args.toSlice(a);
    var sources: [4]Source = undefined;
    for (&sources, args[1..5]) |*s, file| s.* = try Source.init(a, try std.Io.Dir.cwd().readFileAlloc(init.io, file, a, .limited(8 << 20)));
    var out = std.Io.Writer.Allocating.init(a);
    const w = &out.writer;
    var index = Index.init(a);
    const module = sources[0];
    for (sources[1..3]) |definition| {
        var input = std.Io.Writer.Allocating.init(a);
        const writer = &input.writer;
        const name = definition.text(2);
        const start = std.mem.indexOf(u8, definition.bytes, ") => {") orelse return error.InvalidPattern;
        try writer.writeAll(definition.bytes[0 .. start + 6]);
        for (definition.tags(), 0..) |tag, i| {
            if (tag != .kw_fn or i < 3) continue;
            const first = publicFunctionStart(definition, i) orelse continue;
            const open = std.mem.indexOfScalarPos(lexer.TokenTag, definition.tags(), i, .l_brace) orelse return error.MissingBody;
            const end = try definition.close(open);
            const body = definition.span(first, end);

            try writer.print("\n{s}\n", .{body});
        }
        try writer.writeAll("}; }\n");
        for (module.tags(), 0..) |tag, i| {
            if (tag != .kw_impl or !std.mem.eql(u8, module.text(i + 3), name)) continue;
            const end = try module.close(i + 5);
            const invocation = module.span(i, end);
            if (std.mem.endsWith(u8, module.text(i + 1), "size") and std.mem.indexOf(u8, invocation, "BITS = 64,") == null) continue;
            try writer.print("{s} }}\n", .{invocation});
        }
        const expanded = try engine.expandSource(a, input.written(), &.{ .is_test = false }, .{ .file_path = "num/mod.rs", .module_path = "core::num" }) orelse return error.MissingExpansion;
        const s = try Source.init(a, expanded);
        try emitMethods(&index, s);
    }
    try emitMethods(&index, module);
    try w.writeAll("pub const ModuleFunction = struct { parent: []const u8, module: []const u8, member: Member, source: []const u8 };\npub const module_functions = [_]ModuleFunction{\n");
    for (args[5 .. args.len - 1]) |file| {
        const bytes = try std.Io.Dir.cwd().readFileAlloc(init.io, file, a, .limited(8 << 20));
        const src = try Source.init(a, bytes);
        try emitMethods(&index, src);
        try emitModuleFunctions(&index, w, src, std.fs.path.stem(file));
    }
    try w.writeAll("};\n");
    try index.writeGroups(w);
    try w.writeAll("pub const Declaration = struct { name: []const u8, source: []const u8, functions: []const []const u8 };\npub const declarations = [_]Declaration{\n");
    const intr = sources[3];
    for (intr.tags(), 0..) |tag, i| {
        if (tag != .kw_fn or i < 2) continue;
        const first = publicFunctionStart(intr, i) orelse continue;
        var j = first;
        while (j > 0 and intr.tags()[j - 1] == .r_bracket) {
            j -= 1;
            while (j > 0 and intr.tags()[j] != .l_bracket) j -= 1;
            if (j == 0) break;
            j -= 1;
        }
        const intrinsic = std.mem.indexOf(u8, intr.span(j, i), "#[rustc_intrinsic]") != null;
        var end = i;
        var depth: usize = 0;
        while (end < intr.tags().len) : (end += 1) {
            switch (intr.tags()[end]) {
                .l_paren, .l_bracket => depth += 1,
                .r_paren, .r_bracket => depth -= 1,
                .semi, .l_brace => if (depth == 0) break,
                else => {},
            }
        }
        if (end == intr.tags().len) return error.InvalidDeclaration;
        const name = intr.text(i + 1);
        const last = if (intrinsic) end else if (intr.tags()[end] == .l_brace) try intr.close(end) else continue;
        const text = if (intrinsic)
            try std.fmt.allocPrint(a, "#[rustc_intrinsic] {s};", .{intr.span(first, end - 1)})
        else
            intr.span(first, last);
        try w.print(".{{.name=\"{s}\",.source=\"{f}\",", .{ name, std.zig.fmtString(text) });
        var deps = Dependencies{};
        if (!intrinsic) try deps.collect(a, intr, end, last, true);
        try deps.writeFunctions(w);
        try w.writeAll("},\n");
    }
    try w.writeAll("};\n");
    try std.Io.Dir.cwd().writeFile(init.io, .{ .sub_path = args[args.len - 1], .data = out.written() });
}

fn publicFunctionStart(s: Source, i: usize) ?usize {
    var first = i;
    if (first > 0 and s.tags()[first - 1] == .kw_unsafe) first -= 1;
    if (first > 0 and s.tags()[first - 1] == .kw_const) first -= 1;
    return if (first > 0 and s.tags()[first - 1] == .kw_pub) first - 1 else null;
}

fn emitMethods(index: *Index, s: Source) !void {
    var count: usize = 0;
    for (s.tags(), 0..) |tag, i| {
        if (tag != .kw_impl) continue;
        var owner = i + 1;
        if (s.tags()[owner] == .lt) {
            const close = std.mem.indexOfScalarPos(lexer.TokenTag, s.tags(), owner, .gt) orelse return error.InvalidImpl;
            owner = close + 1;
        }
        var brace = owner + 1;
        if (s.tags()[owner] == .l_bracket) {
            brace = (std.mem.indexOfScalarPos(lexer.TokenTag, s.tags(), owner, .r_bracket) orelse return error.InvalidImpl) + 1;
        } else if (s.tags()[owner] != .ident) continue;
        if (s.tags()[brace] == .lt) {
            const close = std.mem.indexOfScalarPos(lexer.TokenTag, s.tags(), brace, .gt) orelse return error.InvalidImpl;
            brace = close + 1;
        }
        if (s.tags()[brace] != .l_brace) continue;
        const end = try s.close(brace);
        var j = brace + 1;
        while (j < end) : (j += 1) {
            if (s.tags()[j] == .kw_const and s.tags()[j + 1] == .ident and s.tags()[j + 2] == .colon) {
                const member = std.meta.stringToEnum(Member, s.text(j + 1)) orelse continue;
                const last = std.mem.indexOfScalarPos(lexer.TokenTag, s.tags(), j, .semi) orelse return error.InvalidDeclaration;
                const group = &index.groups[@backingInt(member)];
                const first = if (s.tags()[j - 1] == .kw_pub) j - 1 else j;
                try group.source.writer.print("impl {s} {{ {s} }}\n", .{ s.span(i + 1, brace - 1), s.span(first, last) });
                try group.deps.collect(index.alloc, s, j, last, false);
                j = last;
                continue;
            }
            if (s.tags()[j] != .kw_fn) continue;
            const open = std.mem.indexOfScalarPos(lexer.TokenTag, s.tags(), j, .l_brace) orelse return error.MissingBody;
            const last = try s.close(open);
            const first = publicFunctionStart(s, j) orelse {
                j = last;
                continue;
            };
            if (std.meta.stringToEnum(Member, s.text(j + 1))) |member| {
                const group = &index.groups[@backingInt(member)];
                try group.source.writer.print("impl {s} {{ {s} }}\n", .{ s.span(i + 1, brace - 1), s.span(first, last) });
                try group.deps.collect(index.alloc, s, open, last, false);
            }
            count += 1;
            j = last;
        }
    }
    if (count == 0) return error.EmptyImpl;
}

// Temporary boundary of the migration. Keep unconverted methods out of
// the compiler binary until their handwritten lowering has been removed.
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
    unwrap_or,
    is_some,
    is_none,
    ok,
    err,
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
    sqrt,
    floor,
    ceil,
    round,
    trunc,
    min,
    max,
    is_nan,
    is_infinite,
    is_finite,
    classify,
    is_normal,
    is_subnormal,
    MANTISSA_MASK,
    EXPONENT_MASK,
    next_up,
    next_down,
    recip,
    TINY_BITS,
    NEG_TINY_BITS,
    SIGN_MASK,
    is_sign_positive,
    is_sign_negative,
    to_bits,
    from_bits,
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

const Dependencies = struct {
    methods: std.EnumSet(Member) = .empty,
    functions: std.array_hash_map.String(void) = .empty,

    // Record edges from the already lexed body. This overapproximates
    // candidates; receiver and trait resolution happen in the consumer.
    fn collect(self: *Dependencies, a: std.mem.Allocator, s: Source, first: usize, last: usize, local: bool) !void {
        const tags = s.tags();
        for (first + 1..last) |i| {
            if (tags[i] != .ident) continue;
            const prev = tags[i - 1];
            if (prev != .dot and prev != .colon_colon and !local) continue;
            if (prev != .colon_colon and tags[i + 1] != .l_paren and tags[i + 1] != .colon_colon) continue;
            const name = s.text(i);
            if (prev == .colon_colon and std.mem.eql(u8, s.text(i - 2), "intrinsics")) {
                try self.functions.put(a, name, {});
            } else if (local and prev == .l_brace) {
                try self.functions.put(a, name, {});
            } else if (!local) {
                if (std.meta.stringToEnum(Member, name)) |member| self.methods.insert(member);
            }
        }
    }

    fn writeFunctions(self: *const Dependencies, w: *std.Io.Writer) !void {
        try w.writeAll(".functions=&.{");
        for (self.functions.keys()) |name| try w.print("\"{s}\",", .{name});
        try w.writeAll("}");
    }
};

const Index = struct {
    const Group = struct {
        source: std.Io.Writer.Allocating,
        deps: Dependencies = .{},
    };
    alloc: std.mem.Allocator,
    groups: [@typeInfo(Member).@"enum".field_names.len]Group,

    fn init(a: std.mem.Allocator) Index {
        var index = Index{ .alloc = a, .groups = undefined };
        for (&index.groups) |*g| g.* = .{ .source = .init(a) };
        return index;
    }

    fn writeGroups(index: *Index, w: *std.Io.Writer) !void {
        try w.writeAll("pub const Member = enum {");
        inline for (@typeInfo(Member).@"enum".field_names) |field| try w.print("{s},", .{field});
        try w.writeAll("};\npub const Group = struct { source: []const u8, methods: []const Member, functions: []const []const u8 };\npub const groups = [_]Group{\n");
        for (&index.groups, 0..) |*group, i| {
            if (group.source.written().len == 0) {
                std.debug.print("missing library declaration for {s}\n", .{@tagName(@as(Member, @fromBackingInt(@intCast(i))))});
                return error.MissingMethod;
            }
            try w.print(".{{.source=\"{f}\",.methods=&.{{", .{std.zig.fmtString(group.source.written())});
            var methods = group.deps.methods.iterator();
            while (methods.next()) |dep| try w.print(".{s},", .{@tagName(dep)});
            try w.writeAll("},");
            try group.deps.writeFunctions(w);
            try w.writeAll("},\n");
        }
        try w.writeAll("};\n");
    }
};

// Keep free functions in their original module. A path in a wrapper can
// refer to a different declaration with the same final segment.
fn emitModuleFunctions(index: *Index, w: *std.Io.Writer, s: Source, parent: []const u8) !void {
    const tags = s.tags();
    for (tags, 0..) |tag, i| {
        if (tag != .kw_mod or i == 0 or tags[i - 1] != .kw_pub or tags[i + 2] != .l_brace) continue;
        const end = try s.close(i + 2);
        var j = i + 3;
        while (j < end) : (j += 1) {
            if (tags[j] == .l_brace) {
                j = try s.close(j);
                continue;
            }
            if (tags[j] != .kw_fn) continue;
            const first = publicFunctionStart(s, j) orelse continue;
            const member = std.meta.stringToEnum(Member, s.text(j + 1)) orelse continue;
            const open = std.mem.indexOfScalarPos(lexer.TokenTag, tags, j, .l_brace) orelse return error.MissingBody;
            const last = try s.close(open);
            try index.groups[@backingInt(member)].deps.collect(index.alloc, s, open, last, false);
            try w.print(".{{.parent=\"{s}\",.module=\"{s}\",.member=.{s},.source=\"{f}\"}},\n", .{ parent, s.text(i + 1), @tagName(member), std.zig.fmtString(s.span(first, last)) });
            j = last;
        }
    }
}
