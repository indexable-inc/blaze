//! httpdate = "=1.0.4"
use std::time::{Duration, UNIX_EPOCH};
fn main() {
    for s in [0u64, 1, 86399, 951782400, 951868800, 1709164800, 4102444799, 253402300799] {
        let t = UNIX_EPOCH + Duration::from_secs(s); let f = httpdate::fmt_http_date(t);
        println!("{f} {}", httpdate::parse_http_date(&f).unwrap() == t);
    }
    for s in ["Sunday, 06-Nov-94 08:49:37 GMT", "Sun Nov  6 08:49:37 1994", "Sun, 06 Nov 1994 08:49:37 GMT", "Mon, 06 Nov 1994 08:49:37 GMT", "Sun, 31 Feb 1994 08:49:37 GMT", "", "x"] {
        println!("{:?}", httpdate::parse_http_date(s).map(|t| t.duration_since(UNIX_EPOCH).unwrap()).map_err(|e| e.to_string()));
    }
    let a = httpdate::HttpDate::from(UNIX_EPOCH); println!("{a} {:?}", a < "Fri, 02 Jan 1970 00:00:00 GMT".parse().unwrap());
}
