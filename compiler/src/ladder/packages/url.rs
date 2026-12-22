//! url = "=2.5.9"
//! idna_adapter = "=1.0.0"
use url::{Host, Position, Url};
fn show(u: &Url) {
    println!("{u} | {} {:?} {:?} {:?} {:?} {} {:?} {:?}", u.scheme(), u.username(), u.password(), u.host_str(), u.port_or_known_default(), u.path(), u.query(), u.fragment());
}
fn main() {
    for s in ["https://user:p%20w@Example.COM:443/a/./b/../c?x=1&y=%C3%A9#frag", "http://[2001:DB8::1]:8080/", "http://0x7f.1/", "http://bücher.example/ä ö?q=ü", "mailto:a@b.c", "data:text/plain,Hello", "file:///C:/x/../y", "http://a/%zz\\b\tc", "ws://h?#", "http://1.2.3.256/", "http://", "//x", "http://a:99999/", "http://a b/", "http://[::1", "x:"] {
        match Url::parse(s) { Ok(u) => { show(&u); println!("  {:?} {:?} {:?}", u.host(), u.origin().ascii_serialization(), u.cannot_be_a_base()); } Err(e) => println!("{s:?}: {e} {e:?}") }
    }
    let base = Url::parse("http://h.org/a/b/c?d#e").unwrap();
    for r in ["../x", "/y/../z", "?q", "#f", "", "//other/p", "g:h", "./././k/", "../../../../m"] { println!("{r:?} {}", base.join(r).unwrap()); }
    let mut u = base.clone();
    u.set_port(Some(81)).unwrap(); u.set_path("p q/r"); u.set_query(None); u.set_fragment(Some("ß")); u.set_host(Some("ex.net")).unwrap();
    u.query_pairs_mut().append_pair("a b", "c&d").append_pair("é", "=").append_key_only("k");
    u.path_segments_mut().unwrap().pop().push("s/t").extend(["u", "v"]);
    show(&u);
    println!("{:?} {:?}", u.query_pairs().collect::<Vec<_>>(), u.path_segments().unwrap().collect::<Vec<_>>());
    println!("{} {:?} {:?}", &u[Position::BeforeHost..Position::AfterPath], base.make_relative(&base.join("../q/r").unwrap()), Host::parse("127.1"));
    println!("{:?} {:?}", u.set_scheme("mailto"), u.set_username("me"));
    let mut v = [Url::parse("b:x").unwrap(), Url::parse("a:y").unwrap(), base];
    v.sort();
    println!("{:?}", v.iter().map(|u| u.as_str()).collect::<Vec<_>>());
}
