//! mime = "=0.3.18"
use mime::*;
fn main() {
    for s in ["text/plain; charset=utf-8", "TEXT/HTML", "image/svg+xml", "multipart/form-data; boundary=\"a b\"; q=1", "application/*", "*/*", "text", "a/b;", "a/b; c", "", "text/plain;charset=UTF-8", "/x"] {
        match s.parse::<Mime>() { Ok(m) => println!("{m} {} {} {:?} {:?} {:?} {}", m.type_(), m.subtype(), m.suffix(), m.params().collect::<Vec<_>>(), m.get_param(BOUNDARY), m == TEXT_PLAIN_UTF_8), Err(e) => println!("{s:?} {e}") }
    }
    println!("{} {:?} {} {}", APPLICATION_JSON.essence_str(), STAR_STAR, TEXT_HTML < TEXT_XML, APPLICATION_WWW_FORM_URLENCODED == "application/x-www-form-urlencoded");
}
