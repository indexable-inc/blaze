//! httparse = "=1.10.1"
use httparse::{EMPTY_HEADER, Request, Response, Status, parse_chunk_size};
fn main() {
    let text = b"GET /a/b?c=%20 HTTP/1.1\r\nHost: example.org\r\nAccept: */*\r\nCookie: a=b; ccccccccccccccccccccccccccccccccccccccccccccc=d\r\n\r\nbody";
    for end in [0, 10, 26, 40, text.len()] {
        let mut h = [EMPTY_HEADER; 4]; let mut r = Request::new(&mut h);
        println!("{:?} {:?} {:?} {:?}", r.parse(&text[..end]), r.method, r.path, r.headers.iter().map(|h| (h.name, String::from_utf8_lossy(h.value).into_owned())).collect::<Vec<_>>());
    }
    for t in [&b"HTTP/1.0 404 Not Found\r\n\r\n"[..], b"HTTP/1.1 2x0 OK\r\n\r\n", b"HTTP/3.1 200\r\n\r\n", b"HTTP/1.1 200 OK\r\nA b: c\r\n\r\n", b"HTTP/1.1 200\r\nA:1\r\nB:2\r\n\r\n"] {
        let mut h = [EMPTY_HEADER; 1]; let mut r = Response::new(&mut h);
        println!("{:?} {:?} {:?}", r.parse(t), r.code, r.reason);
    }
    println!("{:?} {:?} {}", parse_chunk_size(b"1aF;x\r\n"), parse_chunk_size(b"zz\r\n"), Status::<u8>::Partial.is_partial());
}
