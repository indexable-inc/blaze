//! http = "=1.6.0"
use http::{header::*, Extensions, HeaderMap, HeaderValue, Method, Request, Response, StatusCode, Uri, Version};
fn main() {
    for s in ["/a?b=c", "http://u@h:80/p", "*", "h:443", "https://[::1]/", "", "http://", "/a b", "http://h:x/"] {
        match s.parse::<Uri>() { Ok(u) => println!("{u} {:?} {:?} {:?} {:?} {:?}", u.scheme_str(), u.host(), u.port_u16(), u.path(), u.query()), Err(e) => println!("{s:?} {e}") }
    }
    let mut h = HeaderMap::new();
    for (i, n) in [ACCEPT, HOST, SET_COOKIE, CONTENT_LENGTH, SET_COOKIE, ETAG, SET_COOKIE].into_iter().enumerate() { h.append(n, HeaderValue::from(i)); }
    for i in 0..40 { h.insert(HeaderName::from_bytes(format!("X-Item-{i}").as_bytes()).unwrap(), HeaderValue::from_str(&"v".repeat(i)).unwrap()); }
    println!("{} {} {:?}", h.len(), h.keys_len(), h.get_all("set-cookie").iter().collect::<Vec<_>>());
    println!("{:?} {:?} {:?}", h.remove("x-item-3"), h.insert("HOST", HeaderValue::from_static("z")), h.get("x-ITEM-5"));
    if let Entry::Occupied(mut e) = h.entry("set-cookie") { println!("{:?}", e.get()); println!("{:?}", e.insert_mult(HeaderValue::from_static("one")).collect::<Vec<_>>()); }
    h.entry("new-one").or_insert(HeaderValue::from_static("fresh"));
    let mut n: Vec<_> = h.iter().map(|(k, v)| format!("{k}={}", v.to_str().unwrap().len())).collect(); n.sort();
    println!("{}", n.join(","));
    for b in [&b"ok"[..], b"a\tb", b"a\nb", b"\xffz", b""] { println!("{:?} {:?}", HeaderValue::from_bytes(b), HeaderName::from_bytes(b).map_err(|e| e.to_string())); }
    for c in [100u16, 200, 404, 418, 511, 599, 999, 99, 1000] { println!("{:?}", StatusCode::from_u16(c).map(|s| (s, s.is_success(), s.canonical_reason())).map_err(|e| e.to_string())); }
    for m in ["GET", "PATCH", "get", "PROPFIND", "ALONGERMETHODNAMETHANINLINE", "a b"] { println!("{:?}", m.parse::<Method>().map(|m| (m.is_safe(), m.is_idempotent(), m)).map_err(|e| e.to_string())); }
    let r = Request::builder().method("POST").uri("/x").version(Version::HTTP_2).header("a", "b").extension(7u8).body("body").unwrap();
    println!("{r:?} {:?}", r.extensions().get::<u8>());
    println!("{:?}", r.map(str::len).into_parts().1);
    println!("{:?} {}", Response::builder().status(204).body(()).unwrap(), Request::builder().uri("bad uri").body(()).unwrap_err());
    let mut e = Extensions::new(); println!("{:?} {:?} {:?} {}", e.insert(1i32), e.insert(2i32), e.remove::<i32>(), e.is_empty());
}
