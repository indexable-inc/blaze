//! Records the instructions of other processors that the pinned compiler refuses. A name that is in neither file says
//! nothing: LLVM has aliases that no table of names shows.
const std = @import("std");
const r = @import("run.zig");
const rustc = @import("rustc.zig");
const Dev = r.Dev;
const S = []const u8;
const mem = std.mem;
const Names = std.StringArrayHashMapUnmanaged(void);

pub const usage =
    \\dev foreign                   writes compiler/src/rust/host/foreign_instructions: names that rustc refuses on another processor
    \\
;

const Cpu = struct {
    name: S,
    /// A name that one table of LLVM has. Each table is sorted, and has a length before each name.
    mark: S,
};
const cpus = [_]Cpu{
    .{ .name = "x86_64", .mark = "\x0avzeroupper" },
    .{ .name = "aarch64", .mark = "\x05zipq1" },
    .{ .name = "arm", .mark = "\x05wlstp" },
};
/// Those that are asked about.
pub const recorded = cpus[0..2];

const head =
    \\#![feature(no_core, lang_items, rustc_attrs, decl_macro)]
    \\#![no_core]
    \\#![allow(internal_features)]
    \\#[lang = "pointee_sized"] pub trait PointeeSized {}
    \\#[lang = "meta_sized"] pub trait MetaSized: PointeeSized {}
    \\#[lang = "sized"] pub trait Sized: MetaSized {}
    \\#[lang = "copy"] pub trait Copy {}
    \\#[rustc_builtin_macro] pub macro asm("assembly template", $(operands,)* $(options($(option),*))?) {}
    \\
;

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len != 0) return error.Usage;
    const lists = try ask(d, try rustc.program(d));
    for (recorded, lists) |cpu, list| {
        try d.write(try place(d, cpu), list);
        try d.say("{s}: {d} names\n", .{ cpu.name, mem.countScalar(u8, list, '\n') });
    }
    return .ok;
}

pub fn place(d: *Dev, cpu: Cpu) !S {
    return d.path(&.{ d.compiler, "src", "rust", "host", "foreign_instructions", try d.fmt("{s}.txt", .{cpu.name}) });
}

/// The files for `recorded`, a name a line.
pub fn ask(d: *Dev, program: S) ![recorded.len]S {
    const root = try d.text(.{ .argv = &.{ program, "--print", "sysroot" } });
    const data = try d.read(try d.path(&.{ root, "lib", "libLLVM.dylib" }));
    var tables: [cpus.len]Names = undefined;
    for (&tables, cpus) |*names, cpu| names.* = try table(d.a, data, cpu.mark);
    var result: [recorded.len]S = undefined;
    for (&result, recorded, 0..) |*list, cpu, own| {
        var others: Names = .empty;
        for (tables, 0..) |names, i| {
            if (i != own) {
                for (names.keys()) |name| {
                    if (!tables[own].contains(name)) try others.put(d.a, name, {});
                }
            }
        }
        list.* = try refused(d, program, cpu.name, others);
    }
    return result;
}

fn table(a: mem.Allocator, data: S, mark: S) !Names {
    const at = mem.find(u8, data, mark) orelse return error.NoTableOfNames;
    if (mem.findPos(u8, data, at + 1, mark) != null) return error.TwoTablesHaveTheName;
    var i = (mem.findScalarLast(u8, data[0..at], 0) orelse return error.NoTableOfNames) + 1;
    var names: Names = .empty;
    var last: S = "";
    while (i < data.len and data[i] != 0) {
        const end = i + 1 + data[i];
        if (end > data.len) return error.NoTableOfNames;
        const name = data[i + 1 .. end];
        if (!mem.lessThan(u8, last, name)) return error.NoTableOfNames;
        try names.put(a, name, {});
        last = name;
        i = end;
    }
    return if (names.count() > 500) names else error.NoTableOfNames;
}

const Text = struct { text: S };
const Span = struct { text: []const Text };
const Child = struct { spans: []const Span };
const Fault = struct { message: S, spans: []const Span, children: []const Child };

fn refused(d: *Dev, program: S, cpu: S, words: Names) !S {
    const top = try d.scratch();
    defer d.discard(top);
    const file = try d.path(&.{ top, "a.rs" });
    var source: std.Io.Writer.Allocating = .init(d.a);
    try source.writer.writeAll(head);
    for (words.keys(), 0..) |word, i| {
        try source.writer.print("#[no_mangle] unsafe fn f{d}() {{ asm!(\"{s}\"); }}\n", .{ i, word });
    }
    try d.write(file, source.written());
    const said = switch (try d.ask(.{ .argv = &.{
        program,
        "--edition=2021",
        "--crate-type=lib",
        "--target",
        try d.fmt("{s}-unknown-linux-gnu", .{cpu}),
        "--error-format=json",
        "--out-dir",
        top,
        file,
    } })) {
        .refused => |text| text,
        .ok => return error.EveryNameAccepted,
    };
    // The error shows the statement that it is about, so a name is counted only for its own error.
    var found: Names = .empty;
    var it = r.lines(said);
    while (it.next()) |line| {
        if (line.len == 0) continue;
        const fault = try std.json.parseFromSliceLeaky(Fault, d.a, line, .{ .ignore_unknown_fields = true });
        if (!r.has(fault.message, "instruction mnemonic")) continue;
        try shown(d, fault.spans, words, &found);
        for (fault.children) |child| try shown(d, child.spans, words, &found);
    }
    const list = r.sorted(try d.a.dupe(S, found.keys()));
    return mem.concat(d.a, u8, &.{ try mem.join(d.a, "\n", list), "\n" });
}

fn shown(d: *Dev, spans: []const Span, words: Names, found: *Names) !void {
    for (spans) |span| {
        for (span.text) |line| {
            const word = mem.trim(u8, line.text, " \t");
            if (words.contains(word)) try found.put(d.a, word, {});
        }
    }
}
