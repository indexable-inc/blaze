//! Error unions: `try`, `catch`, error values, `errdefer` and `defer` order.
const ParseError = error{ Empty, BadDigit, TooBig };

fn digit(c: u8) ParseError!u32 {
    if (c < '0' or c > '9') return error.BadDigit;
    return c - '0';
}

fn parse(text: []const u8) ParseError!u32 {
    if (text.len == 0) return error.Empty;
    var n: u32 = 0;
    for (text) |c| {
        n = n * 10 + try digit(c);
        if (n > 9999) return error.TooBig;
    }
    return n;
}

fn check(text: []const u8) !void {
    const n = try parse(text);
    if (n == 13) return error.Unlucky;
}

fn trace(log: *u32, fail: bool) !void {
    defer log.* = log.* * 10 + 1;
    errdefer log.* = log.* * 10 + 2;
    log.* = log.* * 10 + 3;
    if (fail) return error.Failed;
}

pub fn run() i64 {
    var total: i64 = parse("123") catch 0;
    total += parse("x") catch |e| switch (e) {
        error.BadDigit => @as(u32, 1000),
        else => 2000,
    };
    total += parse("") catch 50;
    if (parse("99999")) |n| {
        total += n;
    } else |e| {
        if (e == error.TooBig) total += 7;
    }
    check("13") catch {
        total += 40000;
    };
    check("14") catch unreachable;
    var log: u32 = 0;
    trace(&log, false) catch {};
    trace(&log, true) catch {};
    return total * 1000000 + log;
}
