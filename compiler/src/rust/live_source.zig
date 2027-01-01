//! Each item scope is a tail block. An older closure still resolves names in
//! its own scope, and a new definition cannot capture an earlier statement.
const std = @import("std");
const parse = @import("syntax/parse.zig").parse;
const lex = @import("syntax/source.zig").lex;
const lexInto = @import("syntax/source.zig").lexInto;
const Symbols = @import("symbols.zig").Symbols;
const Symbol = @import("ids.zig").Symbol;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const mem = std.mem;
const limit = 64 << 20;

pub const edition = @import("edition.zig").cell;
pub const main_file = "src/main.bl";

/// The project.bl of a program that the compiler writes. The packages beside its code need no line.
pub const project = "// The compiler wrote this project for one cell or call.\n";

/// Parse a whole template even if its branch is disabled on the test host.
pub fn expectTemplate(a: A, path: S, text: S) !void {
    return expectParsed(a, edition, path, text);
}

pub fn expectParsed(a: A, in: @import("ids.zig").Edition, path: S, text: S) !void {
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    const tokens = try lexInto(a, a, symbols, .{ .path = path, .bytes = text, .edition = in });
    const tree = try @import("syntax/parse.zig").parseFull(a, &tokens);
    for (tree.tree.faults()) |fault| std.debug.print("{s}: {s}\n", .{ path, fault.message });
    // Whole files store their root at index zero. Only fragments return a node.
    try std.testing.expect(tree.tree.faults().len == 0);
    try std.testing.expect(tree.tree.tag(.none) == .root);
    try std.testing.expectEqual(tokens.tags.len - 1, tree.end);
}

pub const Start = struct {
    const live =
        "\nfn __blaze_body(__blaze_slots: *const *mut u8, __blaze_report: *mut __BlazeReport, mut __blaze_complete: bool) -> Result<(), blaze_rows::Error> {\n";
    const raw = "\nfn __blaze_body(__blaze_slots: *const *mut u8, __blaze_report: *mut __BlazeReport) -> u32 {\n";

    pub fn eval(comptime capacity: ?usize) S {
        const storage = if (capacity) |n|
            std.fmt.comptimePrint("let mut __blaze_answer_storage = [0u8; {d}]; ", .{n})
        else
            "";
        return "use blaze_rows::prelude::*; fn main() -> Result<(), blaze_rows::Error> { " ++
            storage ++
            "Show::show({\n";
    }

    pub const call =
        \\mod arguments;
        \\use arguments::Text as _;
        \\mod view;
        \\use target::*;
        \\fn main() -> std::process::ExitCode {
        \\    arguments::exit(invoke())
        \\}
        \\fn invoke() -> Result<u8, arguments::Error> {
        \\
    ;
};

pub const Source = struct {
    text: S,
    result: ?S,
    starts: []const u32,
    ranges: []const Range,

    copies: []const Copy = &.{},
    const Copy = struct { start: u32, len: u32, original: Point };
    pub const Point = struct { cell: u32, offset: u32 };

    pub fn origin(src: Source, byte: u32) ?Point {
        for (src.copies) |copy| {
            if (byte >= copy.start and byte - copy.start < copy.len)
                return .{ .cell = copy.original.cell, .offset = copy.original.offset + (byte - copy.start) };
        }
        var i = src.starts.len;
        while (i != 0) {
            i -= 1;
            if (byte < src.starts[i]) continue;
            const r = src.ranges[i];
            const cell: u32 = @intCast(i + 1);
            if (src.offset(i, byte)) |at| return .{ .cell = cell, .offset = at };
            // Both the binding and the display call stand for the tail expression.
            if (r.inserted != 0 and byte < r.show_end) return .{ .cell = cell, .offset = r.split };
            return null;
        }
        return null;
    }

    const Range = struct { len: u32, split: u32, inserted: u32, show_end: u32 = 0 };

    /// Generated punctuation and copies of functions have no user offset.
    pub fn offset(source: Source, cell_index: usize, generated_byte: u32) ?u32 {
        const r = source.ranges[cell_index];
        const at = std.math.sub(u32, generated_byte, source.starts[cell_index]) catch return null;
        if (at < r.split) return at;
        if (at < r.split + r.inserted or at >= r.len + r.inserted) return null;
        return at - r.inserted;
    }
};

pub fn generate(a: A, cells: []const S, prelude: S) !Source {
    return generateWithTransient(a, cells, prelude, &.{});
}

const tree_api = @import("syntax/tree.zig");
const Tokens = @import("syntax/tokens.zig").Tokens;
const Key = struct {
    kind: enum { value, nominal, implementation },
    name: Symbol,
    header: Symbol = .empty,
};
const Item = struct { key: Key, text: S, cell: usize };

fn declaration(
    a: A,
    symbols: *Symbols,
    tree: *const tree_api.Tree,
    tokens: *const Tokens,
    n: tree_api.Index,
    text: S,
    index: usize,
) !?Item {
    inline for ([_]tree_api.Tag{ .item_fn, .item_const, .item_struct, .item_enum, .item_union, .item_impl }) |tag| {
        if (tree.tag(n) == tag) {
            const node = tree.as(tag, n);
            var first = @backingInt(tree.token(n));
            if (node.attrs.len != 0) first = @min(first, @backingInt(tree.token(tree.list(node.attrs)[0])));
            const item = try parse(a, tokens, .item, first);
            if (item.node == .none or item.remainder != null) return error.InvalidCellSyntax;
            const key: Key = if (tag == .item_impl)
                try implementation(a, symbols, tree, tokens, n, item.end) orelse return null
            else
                .{
                    .name = tokens.text.at(@backingInt(node.name)),
                    .kind = if (tag == .item_fn or tag == .item_const) .value else .nominal,
                };
            const starts = tokens.starts.?;
            return .{ .key = key, .text = text[starts.at(first)..@min(text.len, starts.at(item.end))], .cell = index };
        }
    }
    return null;
}

// A second impl for the same type would overlap even inside a nested block.
// For a local nominal type, put a fresh definition and its impls in that
// block together. The old type remains in scope in the older statements.
fn implementation(
    a: A,
    symbols: *Symbols,
    tree: *const tree_api.Tree,
    tokens: *const Tokens,
    n: tree_api.Index,
    end: u32,
) !?Key {
    const f = tree.as(.item_impl, n);
    if (tree.tag(f.self) != .ty_path) return null;
    const path = tree.as(.path, tree.as(.ty_path, f.self).path);
    if (path.global == .yes or path.qself != .none or path.segments.len != 1) return null;
    const name = tokens.text.at(@backingInt(tree.token(tree.list(path.segments)[0])));
    var key: ArrayList(u8) = .empty;
    // Read backwards past the body so a const argument can have braces.
    var depth: usize = 0;
    var open = end;
    while (open > 0) {
        open -= 1;
        if (tokens.tags[open] == .r_brace) depth += 1;
        if (tokens.tags[open] == .l_brace) {
            if (depth == 0) return error.InvalidCellSyntax;
            depth -= 1;
            if (depth == 0) break;
        }
    }
    const start = @backingInt(tree.token(n));
    if (open <= start) return error.InvalidCellSyntax;
    for (start..open) |i| {
        try key.print(a, "{d}/{d} ", .{ @backingInt(tokens.tags[i]), @backingInt(tokens.text.at(i)) });
    }
    // Separate inherent blocks can add different methods.
    if (f.trait == .none) {
        for (tree.list(f.items)) |m| {
            if (tree.tag(m) == .item_fn) {
                try key.print(a, "fn{d} ", .{@backingInt(tokens.text.at(@backingInt(tree.as(.item_fn, m).name)))});
            }
        }
    }
    return .{ .name = name, .kind = .implementation, .header = try symbols.intern(key.items) };
}

const Cell = struct {
    scope: bool = false,
    semi: bool = false,
    tail: ?u32 = null,
    items: ArrayList(Item) = .empty,

    fn read(a: A, symbols: *Symbols, text: S, index: usize) !Cell {
        if (mem.startsWith(u8, text, "#!") or mem.startsWith(u8, text, "\xef\xbb\xbf")) {
            return error.UnsupportedCellHeader;
        }
        var tokens = try lex(a, symbols, text, edition);
        for (tokens.tags, 0..) |tag, i| {
            if (tag != .ident and tag != .raw_ident) continue;
            const name = symbols.get(tokens.text.at(i));
            if (mem.startsWith(u8, name, "__blaze_") or mem.eql(u8, name, "__BlazeReport")) {
                return error.ReservedCellName;
            }
        }
        var cell: Cell = .{};
        var parsed = try parse(a, &tokens, .stmts, 0);
        if (parsed.node == .none or parsed.tree.faults().len != 0) {
            // Accept a final let without a semicolon. The newline ends any line comment.
            tokens = try lex(a, symbols, try mem.concat(a, u8, &.{ text, "\n;" }), edition);
            parsed = try parse(a, &tokens, .stmts, 0);
            cell.semi = true;
        }
        if (parsed.node == .none or parsed.tree.faults().len != 0) return error.InvalidCellSyntax;
        const tree = &parsed.tree;
        const block = tree.as(.block, parsed.node);
        if (block.attrs.len != 0) return error.UnsupportedCellHeader;
        const statements = tree.list(block.stmts);
        if (statements.len == 0) return cell;
        const last = statements[statements.len - 1];
        if (cell.semi and tree.tag(last) != .stmt_let) return error.InvalidCellSyntax;
        const starts = tokens.starts.?;
        if ((tree.tag(last) == .stmt_expr and tree.as(.stmt_expr, last).semi == .no) or
            (tree.tag(last) == .stmt_macro and tree.as(.stmt_macro, last).semi == .no))
            cell.tail = starts.at(@backingInt(tree.token(last)));
        for (statements) |n| {
            if (!mem.startsWith(u8, @tagName(tree.tag(n)), "item_")) continue;
            cell.scope = true;
            if (try declaration(a, symbols, tree, &tokens, n, text, index)) |item| try cell.items.append(a, item);
        }
        return cell;
    }
};

pub fn syntaxMessage(a: A, input: S) !S {
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    const tokens = try lex(a, symbols, input, edition);
    const parsed = try parse(a, &tokens, .stmts, 0);
    const faults = parsed.tree.faults();
    if (faults.len != 0) return faults[0].message;
    return "Write complete statements and optionally a final expression.";
}

/// The caller owns the arena. A transient result is borrowed for sampling inside
/// the match, before the scrutinee's temporaries go away.
pub fn generateWithTransient(a: A, cells: []const S, prelude: S, transient: []const bool) !Source {
    return body(a, cells, prelude, transient, false, &.{}, null);
}

pub fn generateCli(a: A, cells: []const S, prelude: S, transient: []const bool) !Source {
    return body(a, cells, prelude, transient, true, &.{}, null);
}

pub fn body(
    a: A,
    cells: []const S,
    prelude: S,
    transient: []const bool,
    cli: bool,
    numbers: []const u32,
    probe: ?u32,
) !Source {
    if (cells.len == 0 or (transient.len != 0 and transient.len != cells.len)) return error.InvalidCellSyntax;
    if (cells.len > limit / @sizeOf(Source.Range) or prelude.len > limit) return error.SessionTooLarge;
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    const starts = try a.alloc(u32, cells.len);
    const ranges = try a.alloc(Source.Range, cells.len);
    var copies: ArrayList(Source.Copy) = .empty;
    var active: ArrayList(Item) = .empty;
    var indices: std.AutoHashMapUnmanaged(Key, usize) = .empty;
    var out: ArrayList(u8) = .empty;
    try out.appendSlice(a, prelude);
    try out.appendSlice(a, if (cli) Start.live else Start.raw);
    var depth: usize = 1;
    var result: ?S = null;
    for (cells, 0..) |text, i| {
        if (out.items.len > limit or text.len > limit - out.items.len) return error.SessionTooLarge;
        const cell = try Cell.read(a, symbols, text, i);
        if (cell.scope and i != 0) {
            try out.appendSlice(a, "{\n");
            depth += 1;
        }
        // Rebind callers, including transitive callers, in the replacement scope.
        // Function pointers and closures from before it keep the previous bodies.
        var replaced = false;
        var fresh: std.AutoHashMapUnmanaged(Symbol, void) = .empty;
        for (cell.items.items) |f| {
            const pos = try indices.getOrPut(a, f.key);
            if (pos.found_existing) {
                active.items[pos.value_ptr.*] = f;
                replaced = true;
                if (f.key.kind != .value) try fresh.put(a, f.key.name, {});
            } else {
                pos.value_ptr.* = active.items.len;
                try active.append(a, f);
            }
        }
        if (replaced) {
            for (active.items) |f| {
                if (f.cell == i) continue;
                if (f.key.kind != .value and !fresh.contains(f.key.name)) continue;
                if (out.items.len >= limit or f.text.len >= limit - out.items.len) return error.SessionTooLarge;
                try copies.append(a, .{
                    .start = @intCast(out.items.len),
                    .len = @intCast(f.text.len),
                    .original = .{
                        .cell = @intCast(f.cell + 1),
                        .offset = @intCast(@intFromPtr(f.text.ptr) - @intFromPtr(cells[f.cell].ptr)),
                    },
                });
                try out.appendSlice(a, f.text);
                try out.append(a, '\n');
            }
        }
        if (out.items.len > limit or text.len > limit - out.items.len) return error.SessionTooLarge;
        const newest = i + 1 == cells.len;
        if (newest) try out.appendSlice(a, "__blaze_begin();\n");
        starts[i] = @intCast(out.items.len);
        const split = cell.tail orelse @as(u32, @intCast(text.len));
        try out.appendSlice(a, text[0..split]);
        ranges[i] = .{ .len = @intCast(text.len), .split = split, .inserted = 0 };
        if (cell.tail != null) {
            const name = try std.fmt.allocPrint(a, "r{d}", .{if (numbers.len == 0) i + 1 else numbers[i]});
            if (newest) result = name;
            const temporary = transient.len != 0 and transient[i];
            // An ordinary let can extend the lifetime of a temporary in &expr. Naming an answer implicitly must not
            // keep that temporary alive, or move a binding that the cell only names.
            if (temporary) {
                try out.appendSlice(a, "__blaze_show(__blaze_report, &(");
            } else {
                try out.print(a, "let {s} = ::std::convert::identity(", .{name});
            }
            ranges[i].inserted = @intCast(out.items.len - starts[i] - split);
            try out.appendSlice(a, text[split..]);
            if (temporary) {
                try out.appendSlice(a, "\n))");
            } else {
                try out.print(a, "\n); __blaze_show(__blaze_report, &{s})", .{name});
            }
            try out.append(a, ';');
            ranges[i].show_end = @intCast(out.items.len);
        }
        try out.appendSlice(a, if (cell.semi) "\n;\n" else "\n");
    }
    if (probe) |n| try out.print(a, "__blaze_show(__blaze_report, &r{d});\n", .{n});
    try out.appendSlice(a, if (cli) "__blaze_end(mut __blaze_complete)\n" else "__blaze_end();\n0\n");
    if (out.items.len > limit or depth > limit - out.items.len) return error.SessionTooLarge;
    try out.appendNTimes(a, '}', depth);
    return .{ .text = out.items, .result = result, .starts = starts, .ranges = ranges, .copies = copies.items };
}

test "rust.live source maps a tail after a statement and keeps the old callers" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const caller = "fn g() -> i32 { f() }";
    const last = "let x = g(); x + 1 // show this";
    const source = try generate(arena.allocator(), &.{
        "fn f() -> i32 { 1 }",
        caller,
        "let before = || g()",
        "fn f() -> i32 { 2 }",
        last,
    }, "");
    try t.expectEqualStrings("r5", source.result.?);
    try t.expectEqual(@as(usize, 2), mem.count(u8, source.text, caller));
    try t.expectEqual(@as(usize, 1), mem.count(u8, source.text, "__blaze_begin();"));
    const copy = mem.lastIndexOf(u8, source.text, caller).?;
    try t.expectEqualDeep(Source.Point{ .cell = 2, .offset = 3 }, source.origin(@intCast(copy + 3)).?);
    const byte = mem.find(u8, source.text, "x + 1").?;
    try t.expectEqual(@as(?u32, "let x = g(); ".len), source.offset(4, @intCast(byte)));
    try t.expect(source.offset(4, @intCast(byte - 1)) == null);
}

test "rust.live source confines input to one cell" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try t.expectError(error.InvalidCellSyntax, generate(a, &.{"} fn escaped() {"}, ""));
    try t.expectError(error.ReservedCellName, generate(a, &.{"r#__blaze_end()"}, ""));
    const source = try generateWithTransient(a, &.{"vec![1].first()"}, "", &.{true});
    try t.expect(mem.find(u8, source.text, "&(vec![1].first()") != null);
}

test "rust.live result names survive gaps and undo" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const src = try body(arena.allocator(), &.{ "41", "r2 + 1" }, "", &.{}, true, &.{ 2, 5 }, null);
    try t.expectEqualStrings("r5", src.result.?);
    try t.expect(mem.find(u8, src.text, "let r2 = ") != null);
}
