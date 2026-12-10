use core::mem::offset_of;

macro_rules! Tok_ {
    [#] => { 101i64 };
    [$] => { 202i64 };
    [semi] => { $crate::MAGIC_SEMI };
}
use Tok_ as Tok;

const MAGIC_SEMI: i64 = 303;

struct Packet {
    tag: u8,
    pad: u32,
    payload: u64,
}

fn sum_pair((a, b): (i64, i64)) -> i64 {
    a + b
}

fn classify_bytes(bs: &[u8]) -> i64 {
    match bs {
        [b'\r', b'\n', ..] => 2,
        [b'\n', ..] => 1,
        [a, b] => (*a as i64) + (*b as i64),
        _ => 0,
    }
}

fn label_test(limit: i64) -> i64 {
    let mut total: i64 = 0;
    'outer: loop {
        let mut inner: i64 = 0;
        while inner < 10 {
            inner += 1;
            total += 1;
            if total == limit {
                break 'outer;
            }
        }
    }
    let val = 'blk: {
        if total > 5 {
            break 'blk total * 2;
        }
        0
    };
    val
}

fn split_crlf(text: &str) -> impl Iterator<Item = &str> {
    let mut rest = Some(text);
    core::iter::from_fn(move || {
        let now = rest?;
        match now.find("\r\n") {
            Some(cr) => {
                rest = Some(&now[cr + 2..]);
                Some(&now[..cr])
            }
            None => {
                rest = None;
                Some(now)
            }
        }
    })
}

fn match_if_let_guard(c: u8, opt: Option<i64>) -> i64 {
    match c {
        b'\\' if let Some(v) = opt => v + 10,
        b'\\' => -1,
        _ => 0,
    }
}

fn main() {
    let off = offset_of!(Packet, payload);
    let ok_off = off >= 8;

    let mut deferred;
    if ok_off {
        deferred = sum_pair((19, 23));
    } else {
        deferred = 0;
    }

    let c_crlf = classify_bytes(b"\r\nx");
    let c_lf = classify_bytes(b"\nx");
    let c_two = classify_bytes(b"AB");

    let lbl = label_test(13);

    let cr_pos = b"ab\rcd".iter().position(|&b| b == b'\r').unwrap_or(99);
    let has_cr = b"ab\rcd".contains(&b'\r');
    let opt_eq = b"\r\n".first() == Some(&b'\r');

    let mut it = split_crlf("hi\r\nby");
    let p1 = it.next().unwrap_or("");
    let p2 = it.next().unwrap_or("");
    let p3_none = it.next().is_none();

    let stripped = "abc\r".strip_suffix('\r').unwrap_or("");
    let g1 = match_if_let_guard(b'\\', Some(7));
    let g2 = match_if_let_guard(b'\\', None);

    let tok_sum = Tok![#] + Tok![$] + Tok![semi];

    println!("off={} def={} slice={}/{}/{}", ok_off, deferred, c_crlf, c_lf, c_two);
    println!("lbl={} cr={}/{}/{}", lbl, cr_pos, has_cr, opt_eq);
    println!("str={}/{}/{}/{}", p1.len(), p2.len(), p3_none, stripped.len());
    println!("guard={}/{} tok={}", g1, g2, tok_sum);
}
