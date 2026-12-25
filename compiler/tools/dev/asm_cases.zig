//! The bytes of the texts that the tests of our assemblers read, from LLVM's assembler in the pinned rustc.
const std = @import("std");
const r = @import("run.zig");
const rustc = @import("rustc.zig");
const elf = @import("elf.zig");
const Dev = r.Dev;
const S = []const u8;
const mem = std.mem;

pub const usage =
    \\dev asm-cases                 writes the bytes of each text in the asm_cases.txt and att_cases.txt of codegen
    \\  The files are the list of cases: a line is `BYTES TEXT`. For a new case add a line `? TEXT`. Every text of
    \\  vendor_texts.txt is a case without that. Names of evex_rows.txt that no case has are named, and it exits 1.
    \\
;

const x86 =
    "+avx512f,+avx512cd,+avx512vl,+avx512dq,+avx512bw,+avx512vbmi,+avx512vbmi2,+avx512vnni,+avx512ifma,+avx512bitalg,+avx512bf16,+avx512fp16,+avx512vpopcntdq,+avx512vp2intersect,+avx2,+fma,+fma4,+aes,+vaes,+sha,+bmi,+bmi2,+adx,+sse4.2,+popcnt,+sse4a,+gfni,+f16c,+vpclmulqdq,+avxvnni,+avxifma,+avxneconvert,+avxvnniint8,+avxvnniint16,+xsaves,+crc32";
const arm =
    "+v9a,+rcpc3,+jsconv,+i8mm,+fcma,+frintts,+dotprod,+rdm,+faminmax,+fp8,+lse128,+aes,+sha2,+sha3,+sm4,+crc,+fp16,+rand,+ssbs,+mte,+dit,+paca,+pacg,+ecv,+sb,+dpb,+sve";

const List = struct { file: S, target: S, features: S, options: S = "raw" };
const lists = [_]List{
    .{ .file = "aarch64/asm_cases.txt", .target = "aarch64-unknown-none", .features = arm },
    .{ .file = "x86_64/asm_cases.txt", .target = "x86_64-unknown-none", .features = x86 },
    .{ .file = "x86_64/att_cases.txt", .target = "x86_64-unknown-none", .features = x86, .options = "raw,att_syntax" },
};

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len != 0) return error.Usage;
    var result: r.Exit = .ok;
    for (lists) |list| {
        const path = try d.path(&.{ d.compiler, "src", "codegen", list.file });
        var texts: std.array_hash_map.String(void) = .empty;
        var it = r.lines(try d.read(path));
        while (it.next()) |line| {
            _, const text = mem.cutScalar(u8, line, ' ') orelse {
                try d.note("asm-cases: {s}: not `BYTES TEXT`: {s}\n", .{ path, line });
                return error.Refused;
            };
            try texts.put(d.a, text, {});
        }
        if (mem.eql(u8, list.file, "x86_64/asm_cases.txt")) {
            try vendor(d, &texts);
            if (!try covered(d, texts.keys())) result = .fail;
        }
        const code = try assembled(d, list, texts.keys());
        var out: std.Io.Writer.Allocating = .init(d.a);
        for (texts.keys(), code) |text, bytes| try out.writer.print("{x} {s}\n", .{ bytes, text });
        try d.write(path, out.written());
        try d.say("{s} {d}\n", .{ list.file, texts.count() });
    }
    return result;
}

fn vendor(d: *Dev, texts: *std.array_hash_map.String(void)) !void {
    var it = r.lines(try d.read(try d.path(&.{ d.compiler, "src", "codegen", "x86_64", "vendor_texts.txt" })));
    while (it.next()) |line| {
        _, var form = mem.cutScalar(u8, line, '|') orelse return error.NoText;
        // `{feature}` before a text says when it has a form with VEX.
        if (form[0] == '{') _, form = mem.cutScalar(u8, form, '}') orelse return error.NoText;
        var text: std.ArrayList(u8) = .empty;
        for (form) |c| switch (c) {
            '#' => try text.append(d.a, '4'),
            '@', '$' => {},
            else => try text.append(d.a, c),
        };
        var each = mem.splitScalar(u8, text.items, ';');
        while (each.next()) |one| try texts.put(d.a, one, {});
    }
}

fn covered(d: *Dev, texts: []const S) !bool {
    var have: std.array_hash_map.String(void) = .empty;
    for (texts) |text| {
        var words = mem.tokenizeScalar(u8, text, ' ');
        while (words.next()) |word| {
            if (word[0] != '{') {
                try have.put(d.a, word, {});
                break;
            }
        }
    }
    var all = true;
    var last: S = "";
    var it = r.lines(try d.read(try d.path(&.{ d.compiler, "src", "codegen", "x86_64", "evex_rows.txt" })));
    while (it.next()) |line| {
        const name, _ = mem.cutScalar(u8, line, ' ') orelse return error.BadRow;
        if (have.contains(name) or r.eql(name, last)) continue;
        last = name;
        all = false;
        try d.say("no case: {s}\n", .{name});
    }
    return all;
}

/// The code of each text.
fn assembled(d: *Dev, list: List, texts: []const S) ![]const S {
    var source: std.Io.Writer.Allocating = .init(d.a);
    const w = &source.writer;
    try w.writeAll(
        \\#![no_core]#![feature(no_core,lang_items,rustc_attrs)]#![crate_type="lib"]#![allow(internal_features)]
        \\#[lang="pointee_sized"]trait P{}#[lang="meta_sized"]trait M:P{}#[lang="sized"]trait S:M{}
        \\#[rustc_builtin_macro]macro_rules! global_asm{()=>{}}
        \\global_asm!(r##"
    );
    for (texts) |text| {
        if (r.has(text, "\"##")) return error.QuoteInText;
        try w.print("{s}\n{s}", .{ text, elf.mark_text });
    }
    try w.print("\"##,options({s}));", .{list.options});
    const dir = try d.scratch();
    defer d.discard(dir);
    const from = try d.path(&.{ dir, "a.rs" });
    const to = try d.path(&.{ dir, "a.o" });
    try d.write(from, source.written());
    try d.run(.{ .argv = &.{
        try rustc.program(d),
        from,
        "-Awarnings",
        "--target",
        list.target,
        "--emit=obj",
        "-o",
        to,
        try d.fmt("-Ctarget-feature={s}", .{list.features}),
    } });
    return elf.marked(d.a, try d.read(to), texts.len);
}
