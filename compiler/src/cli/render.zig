const std = @import("std");
const Io = std.Io;
const engine = @import("cell.zig");

pub fn emit(result: engine.Result, json: bool, out: *Io.Writer, err: *Io.Writer) !u8 {
    if (json) {
        try std.json.Stringify.value(.{
            .status = result.status,
            .did = result.did,
            .output = result.output,
            .diagnostics = result.diagnostics_text,
        }, .{}, out);
        try out.writeByte('\n');
    } else {
        try out.writeAll(result.output);
        try err.writeAll(result.diagnostics_text);
    }
    return result.status;
}