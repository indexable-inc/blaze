//! Borrowed fields, nested containers, constants inside types, a cursor.
const Token = struct {
    const Kind = enum { number, plus, end };
    kind: Kind,
    text: []const u8,
};

const Lexer = struct {
    source: []const u8,
    at: usize = 0,

    const blank = ' ';

    fn next(self: *Lexer) Token {
        while (self.at < self.source.len and self.source[self.at] == blank) self.at += 1;
        if (self.at == self.source.len) return .{ .kind = .end, .text = "" };
        const start = self.at;
        if (self.source[self.at] == '+') {
            self.at += 1;
            return .{ .kind = .plus, .text = self.source[start..self.at] };
        }
        while (self.at < self.source.len and self.source[self.at] >= '0' and self.source[self.at] <= '9') self.at += 1;
        return .{ .kind = .number, .text = self.source[start..self.at] };
    }
};

fn value(text: []const u8) u32 {
    var n: u32 = 0;
    for (text) |c| n = n * 10 + (c - '0');
    return n;
}

fn eval(source: []const u8) u32 {
    var lexer: Lexer = .{ .source = source };
    var total: u32 = 0;
    while (true) {
        const token = lexer.next();
        switch (token.kind) {
            .number => total += value(token.text),
            .plus => {},
            .end => return total,
        }
    }
}

pub fn run() i64 {
    return eval("12 + 30+ 4 + 100");
}
