//! Test-only loss check. Emit referenced leaves into their source slots, including
//! opaque ranges. Punctuation and keyword spelling are retained by the token
//! buffer, so this checks leaf coverage, not the precedence of the tree.
const std = @import("std");
const t = @import("tree.zig");
const Tokens = @import("tokens.zig").Tokens;
const Tag = @import("tokens.zig").Tag;
const Symbol = @import("../ids.zig").Symbol;
const Symbols = @import("../symbols.zig").Symbols;
const known = @import("../symbols.zig").known;
const A = std.mem.Allocator;
const testing = std.testing;

const Printer = struct {
    tree: *const t.Tree,
    source: *const Tokens,
    tags: []Tag,
    text: []Symbol,
    pending: std.ArrayList(t.Index) = .empty,
    a: A,

    fn emit(self: Printer, i: usize) void {
        self.tags[i] = self.source.tags[i];
        self.text[i] = self.source.text.at(i);
    }

    fn visit(self: *Printer, n: t.Index) !void {
        const first = @backingInt(self.tree.token(n));
        switch (self.tree.tag(n)) {
            .invalid => return error.InvalidTree,
            .root => {},
            inline .item_struct, .item_union => |kind| {
                const item = self.tree.as(kind, n);
                self.emit(first);
                if (item.sealed == .yes) self.emit(@backingInt(item.name) - 2);
            },
            inline .item_fn, .item_static => |kind| {
                const item = self.tree.as(kind, n);
                self.emit(first);
                if (kind == .item_fn and item.from.len != 0) {
                    const source = self.tree.list(item.from)[0];
                    self.emit(@backingInt(self.tree.token(source)) - 1);
                }
                if (kind == .item_fn and item.flags.yields) self.emit(@backingInt(self.tree.token(item.ret)) - 1);
                if (kind == .item_fn and item.flags.names_hazard) {
                    for (first..@backingInt(item.name)) |i| if (self.source.tags[i] == .ident) self.emit(i);
                }
                if (item.flags.is_safe or (kind == .item_fn and item.flags.is_final)) {
                    for (first..@backingInt(item.name)) |i| {
                        if (self.source.text.at(i) == known("safe") or self.source.text.at(i) == known("final")) {
                            self.emit(i);
                        }
                    }
                }
            },
            .item_macro, .item_reuse => {
                const end = if (self.tree.tag(n) == .item_macro)
                    self.tree.as(.item_macro, n).name
                else
                    self.tree.token(self.tree.as(.item_reuse, n).path);
                self.emit(@backingInt(end) - 1);
            },
            .block => {
                self.emit(first);
                // The hazards of `unsafe(a | b) {` precede the brace.
                if (self.tree.as(.block, n).kind == .unsafe_ and self.source.tags[first - 1] == .r_paren) {
                    var i = first - 2;
                    while (self.source.tags[i] != .l_paren) : (i -= 1) self.emit(i);
                }
            },
            .expr_text => {
                self.emit(first - 1);
                self.emit(first);
            },
            .expr_is => {
                self.emit(first);
                self.emit(@backingInt(self.tree.token(self.tree.as(.expr_is, n).pat)) - 1);
            },
            .ty_pattern => {
                const x = self.tree.as(.ty_pattern, n);
                if (x.ty != .none) {
                    self.emit(first);
                    if (x.non_null.unwrap()) |tok| {
                        self.emit(@backingInt(tok) - 2);
                    } else {
                        self.emit(@backingInt(self.tree.token(x.pat)) - 1);
                    }
                }
            },
            .pat_deref => {
                self.emit(first);
                self.emit(first + 2);
            },
            .expr_for => {
                self.emit(first);
                // `inline` follows the label and its colon.
                const x = self.tree.as(.expr_for, n);
                if (x.kind == .@"inline") if (x.label.unwrap()) |tok| self.emit(@backingInt(tok) + 2);
            },
            .expr_yeet => {
                self.emit(first);
                self.emit(first + 1);
            },
            else => self.emit(first),
        }
        switch (self.tree.get(n)) {
            inline else => |payload| {
                inline for (comptime std.meta.fieldNames(@TypeOf(payload))) |name| {
                    const field = @field(payload, name);
                    switch (@TypeOf(field)) {
                        t.Index => if (field.unwrap()) |child| try self.pending.append(self.a, child),
                        t.List => try self.pending.appendSlice(self.a, self.tree.list(field)),
                        t.Token => self.emit(@backingInt(field)),
                        t.OptToken => if (field.unwrap()) |token| self.emit(@backingInt(token)),
                        t.Range => for (@backingInt(field.start)..@backingInt(field.end)) |i| self.emit(i),
                        else => {},
                    }
                }
            },
        }
    }

    fn complete(self: Printer) !void {
        for (self.tags, 0..) |tag, i| {
            if (tag != .invalid) continue;
            switch (self.source.tags[i]) {
                .ident,
                .raw_ident,
                .lifetime,
                .doc_inner,
                .doc_outer,
                .invalid,
                .int_lit,
                .float_lit,
                .char_lit,
                .byte_lit,
                .str_lit,
                .raw_str_lit,
                .byte_str_lit,
                .raw_byte_str_lit,
                .c_str_lit,
                .raw_c_str_lit,
                .kw_true,
                .kw_false,
                => return error.MissingLeaf,
                else => {},
            }
            self.emit(i);
        }
    }
};

/// Output owns the two printed columns and borrows the source coordinates.
pub fn print(a: A, tree: *const t.Tree, tokens: *const Tokens) !Tokens {
    const tags = try a.alloc(Tag, tokens.tags.len);
    errdefer a.free(tags);
    @memset(tags, .invalid);
    const text = try a.alloc(Symbol, tokens.text.len());
    errdefer a.free(text);
    var printer: Printer = .{ .tree = tree, .source = tokens, .tags = tags, .text = text, .a = a };
    defer printer.pending.deinit(a);
    try printer.visit(.none);
    while (printer.pending.pop()) |n| try printer.visit(n);
    try printer.complete();
    var result = tokens.*;
    result.tags = tags;
    result.text = .{ .all = text };
    return result;
}

pub fn roundTrip(a: A, symbols: *Symbols, bytes: []const u8, edition: @import("../ids.zig").Edition) !void {
    const input = try @import("source.zig").lex(a, symbols, bytes, edition);
    const parsed = try @import("parse.zig").parseFull(a, &input);
    if (parsed.tree.faults().len > 0) {
        const fault = parsed.tree.faults()[0];
        std.debug.print("token {d}: {s}\n", .{ @backingInt(fault.token), fault.message });
        return error.ParseFailed;
    }
    const result = try print(a, &parsed.tree, &input);
    try testing.expectEqualSlices(Tag, input.tags, result.tags);
    try testing.expectEqualSlices(Symbol, input.text.all, result.text.all);
}

test "rust.syntax print includes opaque tokens and rejects a missing item" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    try roundTrip(a, symbols,
        \\//! doc
        \\pub impl(crate) trait Q { final fn f(&self) {} }
        \\fn rows() { data.where(.size > .limit).sort(-.size); }
        \\unsafe(ptr | bounds) fn h() { unsafe(ffi) { g() } }
        \\#[a(b = 0)] fn f<'a>(x: &'a T) { m!(r#let, [1]); x.0.1; }
    , .rust2021);
    const input = try @import("source.zig").lex(a, symbols, "fn f() {}", .rust2021);
    var empty: t.Tree = .{};
    _ = try empty.add(a, @fromBackingInt(0), .{ .root = .{ .attrs = .{}, .items = .{} } });
    try testing.expectError(error.MissingLeaf, print(a, &empty, &input));
}

test "rust.syntax print retains contextual words in 2027 expressions and signatures" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    try roundTrip(a, symbols,
        \\/// A product
        \\pub sealed type Box<T>(pub value: T)
        \\type Token() type Count(u8)
        \\#[repr(u8)] type Kind { A | B(u8) | C(x: u8) | D = 4 }
        \\type Never {}
        \\fn f(x: T) -> &str from x.field { g(move x, f"{x}", x is Some(_) ?? false) }
        \\fn slot(x: 0..64) -> Slot<1..=64> { make(x) }
        \\fn each(x: List<T>) yields &T { yield x }
        \\fn half(x: u32) -> u32 ! Zero | Big<u8> never alloc, block may panic requires x > 1 requires x < 9 ensures result < before(x) { if x == 3 { fail Zero() } if x == 4 { fail .Big } x }
        \\fn save<T>(run: fn(T) ! Zero) ! _ where T: Copy never alloc { let x: (T ! Zero) = fail; fail(x) }
        \\fn first(xs: [u32]? | Zero, run: impl Fn(u32) -> u32? ! Zero) -> (&u32)? ! Zero { let x: u32?? = None; x? }
        \\fn within(x: 0..100, y: -5..=5, z: u8 is 1..MOST, i: 0..xs.len()) -> 0..9 ! Zero never alloc ensures result < x { x }
        \\fn some(x: u32) -> u32 ! Big { let y = half(x) else { Zero => 0, .Big if x > 1 => { 1 } }?; let Some(z) = y else { return 1 }; two(z) else { _ => 0 } }
        \\type Kept(last: u32 ! Zero) trait Get { fn get(self) -> Never ! Zero never panic; }
    , .blaze2027);
}
