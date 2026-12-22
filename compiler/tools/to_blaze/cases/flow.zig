//! Labels, `continue` with a step, `while` with `else`, labelled switches.
fn primes(n: u32) u32 {
    var count: u32 = 0;
    var i: u32 = 2;
    outer: while (i < n) : (i += 1) {
        var k: u32 = 2;
        while (k * k <= i) : (k += 1) {
            if (i % k == 0) continue :outer;
        }
        count += 1;
    }
    return count;
}

fn skip(n: u32) u32 {
    var total: u32 = 0;
    var i: u32 = 0;
    while (i < n) : (i += 1) {
        if (i % 3 == 0) continue;
        if (i > 20) break;
        total += i;
    }
    return total;
}

fn scan(text: []const u8, want: u8) usize {
    var i: usize = 0;
    return while (i < text.len) : (i += 1) {
        if (text[i] == want) break i;
    } else text.len + 100;
}

const State = enum { start, word, space, end };

fn words(text: []const u8) u32 {
    var i: usize = 0;
    var n: u32 = 0;
    state: switch (State.start) {
        .start => continue :state if (text.len == 0) .end else .space,
        .space => {
            while (i < text.len and text[i] == ' ') i += 1;
            if (i == text.len) continue :state .end;
            n += 1;
            continue :state .word;
        },
        .word => {
            while (i < text.len and text[i] != ' ') i += 1;
            continue :state .space;
        },
        .end => {},
    }
    return n;
}

pub fn run() i64 {
    const found: i64 = @intCast(scan("find me", 'm') * 100000 + scan("abc", 'z'));
    return found + primes(100) + skip(50) * 100 + words("  a few  short words ") * 7;
}
