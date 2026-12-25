//! Where a long line breaks. `zig fmt` keeps the breaks that it finds, so a line of 400 columns is fine with it. This
//! pass chooses the breaks and lets Zig's own renderer print them: whatever comes out is also what `zig fmt` prints.
//!
//! A long line is broken at the widest construct on it, and then again until it fits. The body of a statement goes in
//! braces on its own line; a list has one item a line; `and`, `or`, `orelse` and `++` end their lines.
const std = @import("std");
const edits = @import("tidy_edits.zig");
const Allocator = std.mem.Allocator;
const DynamicBitSetUnmanaged = std.DynamicBitSetUnmanaged;
const mem = std.mem;
const Edits = edits.Edits;
const File = edits.File;
const Node = edits.Node;
const Token = edits.Token;
const S = []const u8;

pub const columns = 120;
/// Far more than the nesting of any line. Reaching it means that a break does not hold.
const rounds_max = 200;

/// Best first. Within one, the widest construct wins.
const Rank = enum { statement, list, operator, assignment };

const Break = struct {
    rank: Rank,
    /// Columns of the line that the construct covers.
    covers: usize,
    node: Node,
};

const Page = struct {
    f: File,
    /// Of each token.
    lines: []u32,
    /// Where each line starts.
    starts: []usize,
    /// The last token that begins on a line.
    ends: []?Token,
    /// The left operand of the same operator, so that a chain is broken once, from its top.
    inner: DynamicBitSetUnmanaged,

    fn read(a: Allocator, source: [:0]const u8) !Page {
        const f: File = try .parse(a, source);
        var starts: std.ArrayList(usize) = .empty;
        try starts.append(a, 0);
        for (source, 0..) |c, i| if (c == '\n') try starts.append(a, i + 1);
        const lines = try a.alloc(u32, f.tree.tokens.len);
        const ends = try a.alloc(?Token, starts.items.len);
        @memset(ends, null);
        var line: u32 = 0;
        for (lines, 0..) |*slot, i| {
            const token: Token = @intCast(i);
            while (line + 1 < starts.items.len and starts.items[line + 1] <= f.startOf(token)) line += 1;
            slot.* = line;
            if (f.tagOf(token) != .eof) ends[line] = token;
        }
        var inner: DynamicBitSetUnmanaged = try .initEmpty(a, f.count());
        for (0..f.count()) |i| {
            const node = File.at(i);
            if (rankOf(f, node) == null) continue;
            const left, _ = f.tree.nodeData(node).node_and_node;
            if (f.tree.nodeTag(left) == f.tree.nodeTag(node)) inner.set(@backingInt(left));
        }
        return .{ .f = f, .lines = lines, .starts = starts.items, .ends = ends, .inner = inner };
    }

    /// Columns up to a byte of a line.
    fn column(p: Page, line: usize, at: usize) usize {
        const text = p.f.source[p.starts[line]..at];
        return std.unicode.utf8CountCodepoints(text) catch text.len;
    }

    fn endColumn(p: Page, token: Token) usize {
        return p.column(p.lines[token], p.f.endOf(token));
    }

    fn fits(p: Page, token: Token) bool {
        return p.endColumn(token) <= columns;
    }

    fn joined(p: Page, token: Token) bool {
        return p.lines[token] == p.lines[token + 1];
    }

    fn isLong(p: Page, line: usize) bool {
        const token = p.ends[line] orelse return false;
        return p.f.tagOf(token) != .multiline_string_literal_line and !p.fits(token);
    }

    /// How much of the line the construct takes.
    fn covers(p: Page, line: usize, node: Node) usize {
        const first = p.f.firstOf(node);
        const last = p.f.lastOf(node);
        const from = if (p.lines[first] == line) p.column(line, p.f.startOf(first)) else 0;
        const to = p.endColumn(if (p.lines[last] == line) last else p.ends[line].?);
        return to -| from;
    }
};

/// How an operator breaks: null for none that may end a line.
fn rankOf(f: File, node: Node) ?Rank {
    return switch (f.tree.nodeTag(node)) {
        .bool_and, .bool_or, .array_cat, .@"orelse", .@"catch", .merge_error_sets, .bit_or => .list,
        .equal_equal, .bang_equal, .less_than, .greater_than, .less_or_equal, .greater_or_equal => .operator,
        .add, .add_wrap, .add_sat, .sub, .sub_wrap, .sub_sat, .mul, .mul_wrap, .div => .operator,
        else => null,
    };
}

const List = struct { open: Token, close: Token, items: []const Node };

/// A list that a comma after its last item puts on several lines.
fn listOf(f: File, node: Node, buffer: *[2]Node) ?List {
    const tree = f.tree;
    var one: [1]Node = undefined;
    if (tree.fullCall(&one, node)) |call| {
        buffer[0] = one[0];
        const params = if (call.ast.params.len == 1) buffer[0..1] else call.ast.params;
        return .{ .open = call.ast.lparen, .close = f.lastOf(node), .items = params };
    }
    if (tree.fullStructInit(buffer, node)) |init|
        return .{ .open = init.ast.lbrace, .close = f.lastOf(node), .items = init.ast.fields };
    if (tree.fullArrayInit(buffer, node)) |init|
        return .{ .open = init.ast.lbrace, .close = f.lastOf(node), .items = init.ast.elements };
    if (tree.builtinCallParams(buffer, node)) |params|
        return .{ .open = tree.nodeMainToken(node) + 1, .close = f.lastOf(node), .items = params };
    return null;
}

fn isArray(f: File, node: Node) bool {
    var buffer: [2]Node = undefined;
    return f.tree.fullArrayInit(&buffer, node) != null;
}

/// The operand below what only wraps it.
fn unwrapped(f: File, node: Node) Node {
    var at = node;
    // Ends: each step goes to a child.
    while (true) at = switch (f.tree.nodeTag(at)) {
        .@"try", .address_of, .@"comptime", .bool_not, .negation => f.tree.nodeData(at).node,
        .field_access, .grouped_expression, .unwrap_optional => f.tree.nodeData(at).node_and_token[0],
        .deref => f.tree.nodeData(at).node,
        else => return at,
    };
}

/// The token after which the break inside an item comes, when the item can be broken instead of the list around it.
fn insideOf(p: Page, item: Node) ?Token {
    const f = p.f;
    const node = unwrapped(f, item);
    var buffer: [2]Node = undefined;
    if (listOf(f, node, &buffer)) |list| {
        if (list.items.len == 0) return null;
        // `zig fmt` keeps an array of one on the line of its braces, and a lone word gains nothing from its own line.
        if (list.items.len == 1 and f.tagOf(list.close - 1) != .comma) {
            if (insideOf(p, list.items[0])) |inside| return inside;
            if (!isStruct(f, node)) return null;
        }
        return list.open;
    }
    if (rankOf(f, node) == .list) return f.tree.nodeMainToken(node);
    if (f.tree.fullContainerDecl(&buffer, node)) |decl| return decl.ast.main_token + 1;
    if (f.tree.fullSwitch(node) != null or f.isBlock(node)) return f.firstOf(node);
    return null;
}

fn isStruct(f: File, node: Node) bool {
    var buffer: [2]Node = undefined;
    return f.tree.fullStructInit(&buffer, node) != null;
}

/// Whether the break belongs in the last item: `call(a, .{` keeps its line and the fields go below.
fn hugs(p: Page, node: Node, list: List) bool {
    const f = p.f;
    if (list.items.len == 0) return false;
    const tail = list.items[list.items.len - 1];
    if (list.items.len == 1) {
        const inside = insideOf(p, tail) orelse return false;
        return p.lines[inside] == p.lines[list.open] and p.fits(inside);
    }
    if (isArray(f, node) or isStruct(f, node)) return false;
    var buffer: [2]Node = undefined;
    const braces = isStruct(f, tail) or isArray(f, tail) or f.isBlock(tail) or
        f.tree.fullContainerDecl(&buffer, tail) != null;
    if (!braces) return false;
    const inside = insideOf(p, tail) orelse return false;
    return p.lines[inside] == p.lines[list.open] and p.fits(inside);
}

/// The params of a function, by their parentheses.
fn paramsOf(f: File, node: Node) ?[2]Token {
    switch (f.tree.nodeTag(node)) {
        .fn_proto, .fn_proto_multi, .fn_proto_one, .fn_proto_simple => {},
        else => return null,
    }
    var buffer: [1]Node = undefined;
    const open = f.tree.fullFnProto(&buffer, node).?.lparen;
    var close = open + 1;
    var depth: usize = 1;
    while (true) : (close += 1) switch (f.tagOf(close)) {
        .l_paren => depth += 1,
        .r_paren => {
            depth -= 1;
            if (depth == 0) return .{ open, close };
        },
        .eof => unreachable, // The file parses, so the parenthesis closes.
        else => {},
    };
}

/// The token before the body of an `if` or a loop, when the body could go on a line of its own.
fn bodyAfter(p: Page, body: Node) ?Token {
    if (p.f.isBlock(body)) return null;
    const before = p.f.firstOf(body) - 1;
    return if (p.joined(before) and p.f.tagOf(before + 1) != .multiline_string_literal_line) before else null;
}

fn opens(p: Page, rhs: Node) bool {
    return switch (p.f.tagOf(p.f.firstOf(rhs))) {
        .l_brace, .keyword_switch, .multiline_string_literal_line => true,
        .identifier => p.f.isBlock(rhs),
        else => false,
    };
}

/// The line on which a node can be broken, and how well.
fn consider(p: Page, node: Node) ?struct { line: u32, rank: Rank } {
    const f = p.f;
    const tree = f.tree;
    if (f.branches(node)) |branch| {
        const before = bodyAfter(p, branch.then) orelse return null;
        const statement = f.statements.isSet(@backingInt(node));
        if (!statement and !p.fits(before)) return null;
        return .{ .line = p.lines[before], .rank = if (statement) .statement else .list };
    }
    if (rankOf(f, node)) |rank| {
        if (p.inner.isSet(@backingInt(node))) return null;
        const left, const right = tree.nodeData(node).node_and_node;
        const tag = tree.nodeTag(node);
        if ((tag == .@"catch" or tag == .@"orelse") and opens(p, right)) return null;
        _ = left;
        // The first operator of the chain has to fit, or a break after it helps nobody.
        var top = node;
        var head: ?Token = null;
        while (tree.nodeTag(top) == tag) {
            const lhs, const rhs = tree.nodeData(top).node_and_node;
            const operator = f.firstOf(rhs) - 1;
            if (p.joined(operator)) head = operator;
            top = lhs;
        }
        const operator = head orelse return null;
        if (!p.fits(operator) or f.tagOf(operator) == .l_paren) return null;
        return .{ .line = p.lines[operator], .rank = rank };
    }
    var buffer: [2]Node = undefined;
    if (listOf(f, node, &buffer)) |list| {
        if (list.items.len == 0) return null;
        if (list.items.len == 1 and isArray(f, node)) return null;
        if (f.tagOf(list.close - 1) == .comma) return null;
        if (hugs(p, node, list)) return null;
        const alone = list.items.len == 1 and !isStruct(f, node);
        return .{ .line = p.lines[list.open], .rank = if (alone) .assignment else .list };
    }
    if (paramsOf(f, node)) |pair| {
        const tail = f.tagOf(pair[1] - 1);
        if (tail == .l_paren or tail == .comma or tail == .ellipsis3) return null;
        return .{ .line = p.lines[pair[0]], .rank = .list };
    }
    if (tree.fullContainerDecl(&buffer, node)) |decl| {
        const close = f.lastOf(node);
        if (node == .root or decl.ast.members.len == 0 or p.lines[f.firstOf(node)] != p.lines[close]) return null;
        return if (f.tagOf(close - 1) == .comma) null else .{ .line = p.lines[close], .rank = .list };
    }
    if (tree.nodeTag(node) == .error_set_decl) {
        const close = f.lastOf(node);
        const tail = f.tagOf(close - 1);
        return if (tail == .comma or tail == .l_brace) null else .{ .line = p.lines[close], .rank = .list };
    }
    if (tree.fullSwitchCase(node)) |case| {
        const arrow = case.ast.arrow_token;
        if (case.ast.values.len < 2 or f.tagOf(arrow - 1) == .comma) return null;
        // Where the items fit, a break in the body is better.
        return .{ .line = p.lines[arrow], .rank = if (p.fits(arrow)) .assignment else .list };
    }
    if (equalsOf(f, node)) |equals| {
        if (!p.joined(equals) or !p.fits(equals) or f.tagOf(equals + 1) == .multiline_string_literal_line) return null;
        return .{ .line = p.lines[equals], .rank = .assignment };
    }
    return null;
}

fn equalsOf(f: File, node: Node) ?Token {
    if (f.tree.fullVarDecl(node)) |decl| return f.firstOf(decl.ast.init_node.unwrap() orelse return null) - 1;
    return if (f.tree.nodeTag(node) == .assign) f.tree.nodeMainToken(node) else null;
}

/// Whether a statement ends without a semicolon. A body that is not a block needs one, even if it ends in a brace.
fn endsInBlock(f: File, node: Node) bool {
    if (f.branches(node)) |branch| return if (branch.other) |other| endsInBlock(f, other) else f.isBlock(branch.then);
    return f.isBlock(node) or f.tree.fullSwitch(node) != null;
}

/// A loop or `if` whose body is another one with a block would end in `};`. It gets braces of its own instead.
pub fn nests(e: *Edits, f: File) !void {
    for (0..f.tree.nodes.len) |i| {
        const node: Node = File.at(i);
        if (!f.statements.isSet(i)) continue;
        const branch = f.branches(node) orelse continue;
        if (f.branches(branch.then) == null or !holdsBlock(f, branch.then) or branch.other != null) continue;
        // The one around it comes first.
        if (f.owners.get(node)) |owner| {
            if (f.branches(owner).?.then == node) continue;
        }
        if (f.tagOf(f.lastOf(node) + 1) == .semicolon) try brace(e, f, node);
    }
}

/// Whether the innermost body is a block or a switch.
fn holdsBlock(f: File, node: Node) bool {
    const branch = f.branches(node) orelse return endsInBlock(f, node);
    return holdsBlock(f, branch.other orelse branch.then);
}

/// Puts each body of the statement in braces. One that is itself a body without braces shares its semicolon with the
/// statement around it, so that one comes first and the next round does the rest.
fn brace(e: *Edits, f: File, statement: Node) !void {
    var node = statement;
    var up = statement;
    while (f.owners.get(up)) |owner| : (up = owner) {
        if (f.branches(owner).?.then == up and !f.isBlock(up)) node = owner;
    }
    // Ends: each step goes to the `else` of the one before.
    while (true) {
        const branch = f.branches(node).?;
        for ([_]?Node{ branch.then, branch.other }) |maybe| {
            const body = maybe orelse continue;
            if (f.isBlock(body)) continue;
            const final = body != branch.then or branch.other == null;
            if (body != branch.then and f.branches(body) != null) continue;
            const last = f.lastOf(body);
            try e.insert(f.endOf(f.firstOf(body) - 1), " {");
            if (!final) {
                try e.insert(f.endOf(last), if (endsInBlock(f, body)) "\n}" else ";\n}");
            } else if (endsInBlock(f, body)) {
                if (f.tagOf(last + 1) != .semicolon) return error.ExpectedSemicolon;
                try e.replace(f.startOf(last + 1), f.endOf(last + 1), "\n}");
            } else {
                if (f.tagOf(last + 1) != .semicolon) return error.ExpectedSemicolon;
                try e.insert(f.endOf(last + 1), "\n}");
            }
        }
        const other = branch.other orelse return;
        if (f.isBlock(other) or f.branches(other) == null) return;
        node = other;
    }
}

const item_max = 40;

/// Short items stand in rows, as many as fit, and long ones each on a line. False if a comment stands between them.
fn rows(e: *Edits, p: Page, list: List) !bool {
    const f = p.f;
    var widest: usize = 0;
    for (list.items, 0..) |item, i| {
        const text = f.textOf(item);
        widest = @max(widest, if (mem.findScalar(u8, text, '\n') == null) text.len else item_max + 1);
        const after = f.lastOf(item) + 1;
        if (i + 1 != list.items.len and !(f.bare(after - 1) and f.bare(after))) return false;
    }
    const line = p.starts[p.lines[list.open]];
    const indent = mem.findNone(u8, f.source[line..], " ").?;
    const row = if (widest > item_max) 1 else @max(1, (columns -| indent -| 4) / (widest + 2));
    for (list.items[0 .. list.items.len - 1], 1..) |item, i| {
        const after = f.lastOf(item) + 1;
        try e.replace(f.endOf(after), f.startOf(after + 1), if (i % row == 0) "\n" else " ");
    }
    return true;
}

/// A table with a row that is too wide is laid out again as a whole. Its lines are then done for this round.
fn tables(e: *Edits, p: Page, done: *DynamicBitSetUnmanaged) !void {
    const f = p.f;
    for (0..f.count()) |i| {
        const node = File.at(i);
        if (!isArray(f, node)) continue;
        var buffer: [2]Node = undefined;
        const list = listOf(f, node, &buffer).?;
        if (list.items.len < 2 or f.tagOf(list.close - 1) != .comma) continue;
        if (!p.joined(f.lastOf(list.items[0]) + 1)) continue;
        const wide = for (p.lines[list.open]..p.lines[list.close]) |line| {
            if (p.isLong(line)) break true;
        } else false;
        if (!wide or done.isSet(p.lines[list.open]) or !try rows(e, p, list)) continue;
        done.setRangeValue(.{ .start = p.lines[list.open], .end = p.lines[list.close] + 1 }, true);
    }
}

fn apply(e: *Edits, p: Page, node: Node) !void {
    const f = p.f;
    const tree = f.tree;
    if (f.branches(node)) |whole| {
        if (f.statements.isSet(@backingInt(node))) return brace(e, f, node);
        var branch = whole;
        // Ends: each step goes to the `else` of the one before.
        while (true) {
            if (bodyAfter(p, branch.then)) |before| try e.insert(f.endOf(before), "\n");
            branch = f.branches(branch.other orelse return) orelse return;
        }
    }
    if (rankOf(f, node) != null) {
        const tag = tree.nodeTag(node);
        var at = node;
        while (tree.nodeTag(at) == tag) {
            const left, const right = tree.nodeData(at).node_and_node;
            const operator = f.firstOf(right) - 1;
            if (p.joined(operator)) try e.insert(f.endOf(operator), "\n");
            at = left;
        }
        return;
    }
    var buffer: [2]Node = undefined;
    if (listOf(f, node, &buffer)) |list| {
        if (isArray(f, node)) _ = try rows(e, p, list);
        return if (f.tagOf(list.close - 1) == .comma) {} else comma(e, f, list.close);
    }
    if (paramsOf(f, node)) |pair| return comma(e, f, pair[1]);
    if (tree.fullSwitchCase(node)) |case| return comma(e, f, case.ast.arrow_token);
    if (equalsOf(f, node)) |equals| return e.insert(f.endOf(equals), "\n");
    return comma(e, f, f.lastOf(node));
}

fn comma(e: *Edits, f: File, close: Token) !void {
    const tail = close - 1;
    std.debug.assert(f.tagOf(tail) != .comma);
    try e.insert(f.endOf(tail), if (f.tagOf(tail) == .multiline_string_literal_line) "\n," else ",");
}

/// A comment behind a line that it makes too long goes above the line, or below an opening brace.
fn comments(e: *Edits, p: Page) !void {
    const f = p.f;
    for (p.ends, 0..) |maybe, line| {
        const token = maybe orelse continue;
        if (f.tagOf(token) == .multiline_string_literal_line) continue;
        const from = f.endOf(token);
        const to = mem.findScalarPos(u8, f.source, from, '\n') orelse f.source.len;
        const behind = mem.trim(u8, f.source[from..to], " ");
        if (!mem.startsWith(u8, behind, "//") or p.column(line, to) <= columns) continue;
        if (f.tagOf(token) == .l_brace) {
            try e.insert(from, "\n");
            continue;
        }
        try e.insert(p.starts[line], try std.fmt.allocPrint(e.a, "{s}\n", .{behind}));
        try e.replace(from, to, "");
    }
}

/// The text with every line broken that can be, as `zig fmt` prints it.
pub fn layout(a: Allocator, given: [:0]const u8) ![:0]const u8 {
    var source: [:0]const u8 = try edits.render(a, given);
    for (0..rounds_max) |_| {
        const p: Page = try .read(a, source);
        var e: Edits = .{ .a = a };
        const best = try a.alloc(?Break, p.starts.len);
        @memset(best, null);
        var done: DynamicBitSetUnmanaged = try .initEmpty(a, p.starts.len);
        try tables(&e, p, &done);
        for (0..p.f.count()) |i| {
            const node = File.at(i);
            const found = consider(p, node) orelse continue;
            if (done.isSet(found.line) or !p.isLong(found.line)) continue;
            const new: Break = .{ .rank = found.rank, .covers = p.covers(found.line, node), .node = node };
            const old = best[found.line];
            const better = if (old) |b|
                @backingInt(new.rank) < @backingInt(b.rank) or new.rank == b.rank and new.covers > b.covers
            else
                true;
            if (better) best[found.line] = new;
        }
        var broken: usize = e.list.items.len;
        for (best) |maybe| {
            const found = maybe orelse continue;
            try apply(&e, p, found.node);
            broken += 1;
        }
        if (broken == 0) try comments(&e, p);
        if (e.list.items.len == 0) return source;
        const next = try edits.render(a, try e.apply(source));
        if (mem.eql(u8, next, source)) return source;
        source = next;
    }
    return error.LayoutDoesNotSettle;
}

/// Everything of the text that is not layout: its tokens in order, without the ones that a break adds, and the words of
/// its comments in any order, as one may move above its line.
pub fn meaning(source: [:0]const u8) [2]u64 {
    var tokens = std.hash.Wyhash.init(0);
    var words: u64 = 0;
    var lex = std.zig.Tokenizer.init(source);
    var end: usize = 0;
    while (true) {
        const token = lex.next();
        words +%= comment(source[end..token.loc.start]);
        end = token.loc.end;
        const text = source[token.loc.start..end];
        switch (token.tag) {
            .eof => return .{ tokens.final(), words },
            .comma, .semicolon, .l_brace, .r_brace => {},
            .doc_comment, .container_doc_comment => words +%= comment(text),
            else => {
                tokens.update(text);
                tokens.update("\x00");
            },
        }
    }
}

fn comment(text: S) u64 {
    var sum: u64 = 0;
    var words = mem.tokenizeAny(u8, text, " \n");
    while (words.next()) |word| {
        // The slashes before each line are layout. A word in the middle of one can be the same, and counts for nothing.
        const slashes = for ([_]S{ "//", "///", "//!" }) |mark| {
            if (mem.eql(u8, word, mark)) break true;
        } else false;
        if (!slashes) sum +%= std.hash.Wyhash.hash(1, word);
    }
    return sum;
}
