//! `lab PROGRAM OUT [--without PASS,...] [--choices FILE] [--left FILE] [--panics end] [--show NUMBER,FILE] [--loops
//! FILE]`: optimizes a program that `blaze build --opt speed --freeze PROGRAM` wrote, and makes its executable. `--left`
//! writes why each call is still one. `--show NUMBER,FILE` writes one function as each pass left it. `--loops FILE`
//! writes what each loop is, and where its code lies (`ir/opt/loop_text.zig`). Without the passes that change loops it
//! shows them as the source has them. `lab doubt FILE` says of each rule in a file (`ir/opt/tried.zig`) whether it is
//! found wrong. `lab names PROGRAM` prints the functions by number. Nothing before the optimizer is in this program, so
//! building it takes seconds.
const std = @import("std");
const frozen = @import("codegen/frozen.zig");
const native = @import("codegen/native.zig");
const opt = @import("ir/opt.zig");
const choices = opt.choices;
const passes = opt.passes;
const ssa = @import("ir/ssa/mod.zig");
const Trace = @import("ir/explain.zig").Trace;
const symbols = @import("rust/mono/symbols.zig");
const Io = std.Io;
const mem = std.mem;

pub fn main(init: std.process.Init) !u8 {
    const a = std.heap.smp_allocator;
    const args = try init.minimal.args.toSlice(init.arena.allocator());
    if (args.len < 3) return usage();
    if (mem.eql(u8, args[1], "doubt")) {
        var out: Io.Writer.Allocating = .init(a);
        var lines = mem.tokenizeScalar(u8, try Io.Dir.cwd().readFileAlloc(init.io, args[2], a, .unlimited), '\n');
        while (lines.next()) |line| {
            const rule = opt.tried.read(init.arena.allocator(), line) catch {
                try out.writer.print("unreadable\t{s}\n", .{line});
                continue;
            };
            if (opt.tried.wrong(rule, 1_000_000)) |x|
                try out.writer.print("wrong\t{s}\t{d} bits, x y z = {any}, A B C = {any}: {d} against {?d}\n", .{
                    line,
                    x.bits,
                    x.values,
                    x.constants,
                    x.left,
                    x.right,
                })
            else
                try out.writer.print("held\t{s}\n", .{line});
        }
        try Io.File.stdout().writeStreamingAll(init.io, out.written());
        return 0;
    }
    if (mem.eql(u8, args[1], "names")) {
        const program = try load(init.io, a, args[2]);
        var out: Io.Writer.Allocating = .init(a);
        for (program.symbols, program.module.functions.items, 0..) |name, f, i| {
            try out.writer.print("{d}\t{d}\t{s}\n", .{ i, f.insts.len, name });
        }
        try Io.File.stdout().writeStreamingAll(init.io, out.written());
        return 0;
    }
    var left: ?[]const u8 = null;
    var ends = false;
    var loops: ?[]const u8 = null;
    var show: ?struct { function: usize, path: []const u8 } = null;
    var found: std.ArrayList(choices.Left) = .empty;
    var i: usize = 3;
    while (i < args.len) : (i += 2) {
        if (i + 1 == args.len) return usage();
        const value = args[i + 1];
        switch (std.meta.stringToEnum(
            enum { @"--without", @"--choices", @"--left", @"--panics", @"--show", @"--loops" },
            args[i],
        ) orelse return usage()) {
            .@"--without" => passes.left_out = passes.parse(value) orelse return error.UnknownPass,
            .@"--choices" => {
                var bad: []const u8 = "";
                choices.read(a, try Io.Dir.cwd().readFileAlloc(init.io, value, a, .unlimited), &bad) catch |err| {
                    std.debug.print("no choice: {s}\n", .{bad});
                    return err;
                };
            },
            .@"--panics" => ends = mem.eql(u8, value, "end") or return usage(),
            .@"--show" => {
                const comma = mem.findScalar(u8, value, ',') orelse return usage();
                show = .{
                    .function = std.fmt.parseInt(usize, value[0..comma], 10) catch return usage(),
                    .path = value[comma + 1 ..],
                };
            },
            .@"--loops" => loops = value,
            .@"--left" => {
                left = value;
                choices.left = &found;
            },
        }
    }
    const program = try load(init.io, a, args[1]);
    // The columns are the file's: an arena never gives them back.
    if (ends) try opt.dropPads(init.arena.allocator(), &program.module);
    if (show) |one| {
        if (one.function >= program.module.functions.items.len) return usage();
        // Passes that make variants of a function add to the list.
        const traces = try a.alloc(Trace, program.module.functions.items.len * 4);
        @memset(traces, .{ .enabled = false });
        traces[one.function].enabled = true;
        program.module.traces = traces;
        try traces[one.function].record(&program.module.functions.items[one.function], "start");
    }
    if (loops != null) {
        if (show != null) return usage();
        const traces = try a.alloc(Trace, program.module.functions.items.len * 4);
        @memset(traces, .{ .enabled = false, .loops = .{ .callees = try opt.inferEffects(a, &program.module) } });
        program.module.traces = traces;
    }
    var hits: usize = 0;
    var image = try native.build(a, init.io, null, program.target, &program.module, &hits, .{
        .goal = .speed,
        .name = program.name,
    });
    switch (image) {
        inline else => |*machine| machine.names = try symbols.expanded(
            a,
            program.symbols,
            machine.fn_byte_offsets.items.len,
        ),
    }
    if (image == .aarch64_macos) image.aarch64_macos.libraries = program.libraries;
    try image.write(a, init.io, args[2], program.entry, program.name);
    if (show) |one| {
        const trace = &program.module.traces.?[one.function];
        var out: Io.Writer.Allocating = .init(a);
        for (trace.states.items) |*state| {
            try out.writer.print("== {s}\n", .{state.pass});
            try text(&out.writer, &state.f);
        }
        if (trace.lowered) |*f| {
            try out.writer.writeAll("== lowered\n");
            try text(&out.writer, f);
        }
        try Io.Dir.cwd().writeFile(init.io, .{ .sub_path = one.path, .data = out.written() });
    }
    if (loops) |path| {
        var out: Io.Writer.Allocating = .init(a);
        switch (image) {
            .aarch64_macos => |*machine| for (program.module.traces.?[0..machine.fn_byte_offsets.items.len], machine.fn_byte_offsets.items, machine.names) |*trace, at, name| {
                if (trace.loops.?.text.len != 0) {
                    try out.writer.print("F\t{d}\t{s}\n{s}", .{ at, name, trace.loops.?.text });
                }
            },
            else => return usage(),
        }
        try Io.Dir.cwd().writeFile(init.io, .{ .sub_path = path, .data = out.written() });
    }
    if (left) |path| {
        var out: Io.Writer.Allocating = .init(a);
        for (found.items) |c| {
            try out.writer.print("{d}\t{d}\t{t}\t{d}\t{d}\n", .{ c.caller, c.callee, c.why, c.cost, c.limit });
        }
        try Io.Dir.cwd().writeFile(init.io, .{ .sub_path = path, .data = out.written() });
    }
    return 0;
}

fn usage() u8 {
    std.debug.print(
        "usage: lab PROGRAM OUT [--without PASS,...] [--choices FILE] [--left FILE] [--panics end] [--show NUMBER,FILE] [--loops FILE]\n       lab names PROGRAM\n       lab doubt FILE\n",
        .{},
    );
    return 2;
}

fn load(io: Io, a: mem.Allocator, path: []const u8) !*frozen.Program {
    return frozen.read(io, a, path) catch |err| {
        if (err == error.OtherImage) {
            std.debug.print("{s} is from a compiler with other instructions: write it again\n", .{path});
        }
        return err;
    };
}

/// A line for each instruction of a block that runs, with its own number.
fn text(w: *Io.Writer, f: *const ssa.Function) !void {
    for (f.blocks.items, 0..) |info, b| {
        if (b != 0 and info.preds_len == 0) continue;
        try w.print("b{d}: from", .{b});
        for (f.predsOf(@intCast(b))) |from| try w.print(" b{d}", .{from});
        try w.writeByte('\n');
        for (info.inst_start + 1..info.inst_end) |i| {
            const x = f.insts.get(i);
            if (x.op == .nop) continue;
            try w.print("  %{d} = {t} {t}", .{ i, x.op, x.ty });
            switch (x.op) {
                .const_u64 => try w.print(" {d}", .{f.constValueAt(@intCast(i))}),
                .phi => for (f.phiArgsOf(i)) |arg| try w.print(" b{d}:%{d}", .{ arg.block, arg.value }),
                .jump => try w.print(" b{d}", .{x.aux}),
                .branch => try w.print(" %{d} b{d} b{d}", .{ x.lhs, x.rhs, x.aux }),
                else => {
                    var inputs = f.operands(@intCast(i));
                    while (inputs.next()) |input| try w.print(" %{d}", .{input.value});
                    try w.print(" ({d} {d} {d})", .{
                        @as(i32, @bitCast(x.lhs)),
                        @as(i32, @bitCast(x.rhs)),
                        @as(i32, @bitCast(x.aux)),
                    });
                },
            }
            try w.writeByte('\n');
        }
    }
}
