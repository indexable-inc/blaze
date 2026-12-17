//! The parse rules (moved from bstd's `tests/names.rs` with the code, 2026-11-16), and one
//! case per hostile URL form a client must refuse by name.
//!
//! - [`HostPort::parse`] of `host:port` is [`HostPort::new`] of the host and the port: the
//!   same name, or the same refusal; and a name prints as what parses back to it.

use alloc::{
    format,
    string::{String, ToString},
};

use blaze_sim::{Config, Tape};

use crate::{HostPort, HostPortWhy, Url, UrlWhy};

#[track_caller]
fn ok<T, E: core::fmt::Debug>(r: Result<T, E>, msg: &str) -> T {
    match r {
        Ok(value) => value,
        Err(error) => panic!("{msg}: {error:?}"),
    }
}

#[track_caller]
fn refused<T, E>(r: Result<T, E>) -> E {
    let Err(error) = r else { panic!("expected input to be refused") };
    error
}

/// A string of at most `most` bytes, each one of `alphabet`.
fn word(tape: &Tape, alphabet: &[u8], most: u64) -> String {
    (0..tape.int_in(0..=most, "word len"))
        .map(|_| char::from(*tape.one_of(alphabet, "byte")))
        .collect()
}

#[test]
fn parse_of_host_and_port_is_new_of_them() {
    blaze_sim::check(Config::cases(500), |tape| {
        let host = word(tape, b"a0-.:", 10);
        let port = ok(u16::try_from(tape.int_in(0..=u64::from(u16::MAX), "port")), "bounded port");
        let joined = format!("{host}:{port}");
        let new = HostPort::new(&host, port).map_err(|error| error.why);
        let parsed = HostPort::parse(&joined).map_err(|error| error.why);
        assert_eq!(new, parsed, "HostPort::new({host:?}, {port}) and HostPort::parse({joined:?})");
        if let Ok(name) = new {
            assert_eq!(HostPort::parse(&name.to_string()).as_ref(), Ok(&name), "{name} prints as it parses");
        }
    });
}

#[test]
fn refused_host_counts_the_entire_port_suffix() {
    for len in [crate::host::GIVEN_MOST - 1, crate::host::GIVEN_MOST, crate::host::GIVEN_MOST + 1] {
        let host = "a".repeat(len);
        let error = refused(HostPort::new(&host, 65535));
        assert!(error.given.is_refused());
        assert_eq!(error.given.needed(), len + ":65535".len());
    }
}

#[test]
fn host_ports_by_example() {
    let why = |raw: &str| HostPort::parse(raw).err().map(|error| error.why);
    assert_eq!(why("api.stripe.com:443"), None);
    assert_eq!(why("a..b:443"), Some(HostPortWhy::BadLabel));
    assert_eq!(why("-a.b:443"), Some(HostPortWhy::BadLabel));
    assert_eq!(why("a_b:443"), Some(HostPortWhy::BadByte));
    assert_eq!(why("a.b"), Some(HostPortWhy::NoPort));
    assert_eq!(why("a.b:0"), Some(HostPortWhy::BadPort));
    assert_eq!(why("a.b:65536"), Some(HostPortWhy::BadPort));
    assert_eq!(why("[::1]"), Some(HostPortWhy::NoPort));
    assert_eq!(why("[::1:443"), Some(HostPortWhy::NoPort));
    assert_eq!(why("[::g]:443"), Some(HostPortWhy::BadBrackets));
    let v6 = ok(HostPort::parse("[::1]:443"), "an IPv6 host and port");
    assert_eq!((v6.host(), v6.port()), ("[::1]", 443));
    assert_eq!(v6.socket_addr(), Some(ok("[::1]:443".parse(), "a socket address")));
    let v4 = ok(HostPort::parse("127.0.0.1:8080"), "an IPv4 host and port");
    assert_eq!(v4.socket_addr(), Some(ok("127.0.0.1:8080".parse(), "a socket address")));
    assert_eq!(ok(HostPort::parse("localhost:80"), "a host name").socket_addr(), None);
}

#[test]
fn bracketed_hosts_are_ipv6_literals() {
    for host in ["[::]", "[1::]", "[1:2:3:4:5:6:7:8]", "[::ffff:192.0.2.1]", "[1:2:3:4:5:6:192.0.2.1]"] {
        let at = ok(HostPort::new(host, 443), "IPv6 literal");
        assert!(at.socket_addr().is_some(), "{host}");
    }
    for host in [
        "[a]", "[:::]", "[1::2::3]", "[12345::]", "[1:2:3:4:5:6:7]", "[1:2:3:4:5:6:7:8::]",
        "[::ffff:192.0.2.256]", "[::192.0.2.01]", "[::192.0.2]", "[192.0.2.1]", "[::1:]",
    ] {
        assert_eq!(refused(HostPort::new(host, 443)).why, HostPortWhy::BadBrackets, "{host}");
        assert_eq!(refused(Url::parse(&format!("https://{host}/"))).why, UrlWhy::BadAuthority);
    }
}

#[test]
fn numeric_hosts_require_four_decimal_octets() {
    const SHORT: Option<HostPortWhy> = crate::host::refused("127.1:80");
    assert_eq!(SHORT, Some(HostPortWhy::BadLabel));
    for host in ["127.1", "2130706433", "0177.0.0.1", "0X7f.1", "0x7f000001", "0x", "256.1.1.1", "a.123"] {
        assert_eq!(refused(HostPort::new(host, 80)).why, HostPortWhy::BadLabel, "{host}");
        assert_eq!(refused(Url::parse(&format!("http://{host}/"))).why, UrlWhy::BadAuthority);
    }
    for host in ["0.0.0.0", "255.255.255.255", "127.1.example", "a.0xzzz", "api2"] {
        assert!(HostPort::new(host, 80).is_ok(), "{host}");
    }
}

#[test]
fn scheme_and_authority_agree() {
    for (raw, port) in [("ws://host/", 80), ("WSS://host/", 443), ("ftp://host/", 21), ("ws://host:8080/", 8080)] {
        let url = ok(Url::parse(raw), "network URL");
        assert_eq!(url.origin().map(|origin| origin.at().port()), Some(port), "{raw}");
    }
    for raw in ["ws:path", "wss:///path", "ftp:user@host", "JaVaScRiPt://host:80/x", "data://host:80/x"] {
        assert_eq!(refused(Url::parse(raw)).why, UrlWhy::BadAuthority, "{raw}");
    }
    for raw in ["javascript:void(0)", "data:text/plain,example"] {
        assert!(ok(Url::parse(raw), "opaque URL").origin().is_none());
    }
    assert_eq!(refused(Url::parse("https://a@b@c")).why, UrlWhy::UserInfo);
}

#[test]
fn authority_and_target_syntax() {
    for raw in ["https:///p", "http:path", "https://?query", "http://[::1]:"] {
        assert_eq!(refused(Url::parse(raw)).why, UrlWhy::BadAuthority, "{raw}");
    }
    for raw in ["https://h/%", "https://h/?%e", "https://h/#%gg", "mailto:%é", "https://h/\u{a0}", "https://h/\u{85}"] {
        assert_eq!(refused(Url::parse(raw)).why, UrlWhy::Forbidden, "{raw}");
    }
    for (raw, target) in [
        ("HTTP://h#fragment", "/"),
        ("https://h?x=é#字", "/?x=é"),
        ("mailto:é@x?x=%25#frag", "é@x?x=%25"),
        ("https://[::1]?x=%2f#é", "/?x=%2f"),
        ("https://h/é%20字#frag", "/é%20字"),
        ("https://h/a/../%2e./b?@x", "/a/../%2e./b?@x"),
        ("file:///dir/name", "/dir/name"),
    ] {
        let url = ok(Url::parse(raw), "valid URL");
        let copy = url.clone();
        drop(url);
        assert_eq!((copy.as_str(), copy.target()), (raw, target));
        let Some((scheme, _)) = raw.split_once(':') else { panic!("missing scheme delimiter in {raw}") };
        assert_eq!(copy.scheme().as_str(), scheme.to_ascii_lowercase());
    }
}

#[test]
fn rejected_addresses_keep_credentials_out_of_diagnostics() {
    for raw in ["https://acct42:pass73@host/", "https://acct42:pass73@bad host/"] {
        let error = refused(Url::parse(raw));
        assert_eq!(error.url, raw);
        let diagnostics = format!("{error} {error:?} {error:#?}");
        assert!(!diagnostics.contains("acct42"));
        assert!(!diagnostics.contains("pass73"));
        assert!(format!("{error}").contains(error.why.says()));
    }
    let raw = "acct42:pass73@proxy:443";
    let error = refused(HostPort::parse(raw));
    assert_eq!(error.given.as_str(), raw);
    let diagnostics = format!("{error} {error:?} {error:#?}");
    assert!(!diagnostics.contains("acct42"));
    assert!(!diagnostics.contains("pass73"));
    assert!(format!("{error}").contains(error.why.says()));
}

/// Each hostile form, refused with the reason that names it.
#[test]
fn hostile_urls_are_refused_by_name() {
    let why = |raw: &str| Url::parse(raw).err().map(|error| error.why);
    // A user before the host: the secret, or the host a reader thinks it is (`a`), is not.
    assert_eq!(why("http://a@b/"), Some(UrlWhy::UserInfo));
    assert_eq!(why("https://user:pass@static.crates.io/x"), Some(UrlWhy::UserInfo));
    // A backslash, which WHATWG parsers read as `/`: `https://a.com\@b.com/` is b.com to them.
    assert_eq!(why("https://a.com\\@b.com/"), Some(UrlWhy::Forbidden));
    assert_eq!(why("https://static.crates.io/a\\b"), Some(UrlWhy::Forbidden));
    // An embedded NUL, CR, LF, tab or space: a request line split, or a name cut short.
    for raw in ["https://a.com/\0x", "https://a.com/x\r\nHost: b", "https://a.com/x\ny", "https://a.\tcom/", "https://a com/"] {
        assert_eq!(why(raw), Some(UrlWhy::Forbidden), "{raw:?}");
    }
    // A percent-escape in the host (`%2F` is `/`), a non-ASCII name (no IDNA), an empty label.
    for raw in ["https://a%2Fb.com/", "https://a%2fb.com/", "https://bücher.example/", "https://a..b/"] {
        assert_eq!(why(raw), Some(UrlWhy::BadAuthority), "{raw:?}");
    }
    // A port out of range, zero, or not a number.
    for raw in ["https://a.com:65536/", "https://a.com:0/", "https://a.com:99999999999/", "https://a.com:4x3/", "https://a.com:-1/"] {
        assert_eq!(why(raw), Some(UrlWhy::BadAuthority), "{raw:?}");
    }
    // IPv6 in brackets only: taken, with or without a port; bare, or with a zone, refused.
    let v6 = ok(Url::parse("https://[2001:db8::1]:8443/x"), "a bracketed IPv6 address");
    assert_eq!(v6.origin().map(|it| (it.at().host(), it.at().port())), Some(("[2001:db8::1]", 8443)));
    let v6 = ok(Url::parse("https://[::1]/"), "a bracketed IPv6 address, the scheme's port");
    assert_eq!(v6.origin().map(|it| it.at().port()), Some(443));
    assert_eq!(why("https://[fe80::1%25en0]/"), Some(UrlWhy::BadAuthority));
    assert_eq!(why("https://[::1/"), Some(UrlWhy::BadAuthority));
    // And what a fetch asks is taken as written.
    let url = ok(Url::parse("https://static.crates.io/crates/serde/serde-1.0.0.crate"), "a crate's URL");
    assert_eq!((url.scheme().as_str(), url.target()), ("https", "/crates/serde/serde-1.0.0.crate"));
    assert_eq!(url.origin().map(|it| (it.at().host(), it.at().port())), Some(("static.crates.io", 443)));
}

#[test]
fn size_budget_includes_query_fragment_and_error_input() {
    use crate::url::URL_MOST;
    for prefix in ["https://h/", "https://h?", "https://h/#", "data:,"] {
        let mut raw = format!("{prefix}{}", "a".repeat(URL_MOST - prefix.len()));
        assert!(Url::parse(&raw).is_ok());
        raw.push('x');
        let error = refused(Url::parse(&raw));
        assert_eq!(error.why, UrlWhy::TooLong);
        assert!(error.url.is_empty());
    }
    let scheme = "x".repeat(URL_MOST + 1);
    let error = refused(crate::Scheme::new(&scheme));
    assert_eq!(error.why, UrlWhy::TooLong);
    assert!(error.url.is_empty());
    assert_eq!(refused(Url::parse(&scheme)).why, UrlWhy::TooLong);
}

#[test]
fn authority_length_and_ip_boundaries() {
    let label = "x".repeat(63);
    let host = format!("{label}.{label}.{label}.{}", "y".repeat(61));
    assert_eq!(host.len(), crate::HOST_MOST);
    assert!(HostPort::parse(&format!("{host}:65535")).is_ok());
    assert_eq!(refused(HostPort::new(&format!("{host}z"), 1)).why, HostPortWhy::HostTooLong);
    assert_eq!(refused(HostPort::new(&format!("{label}z"), 1)).why, HostPortWhy::BadLabel);
    let oversized = format!("h:{}", "0".repeat(1000));
    assert_eq!(crate::host::refused(&oversized), Some(HostPortWhy::AddressTooLong));
    assert_eq!(refused(HostPort::parse(&oversized)).given.needed(), oversized.len());
    for host in ["[1:2:3:4:5:6::192.0.2.1]", "[::1]x", "127.0.0.1.", "h%40x", "h%3f", "h%23"] {
        assert_eq!(refused(Url::parse(&format!("https://{host}/"))).why, UrlWhy::BadAuthority);
    }
}

#[test]
fn escaped_controls_and_backslashes_are_forbidden_without_decoding_delimiters() {
    for escape in ["%00", "%09", "%0a", "%0D%0A", "%1f", "%7F", "%5c", "%5C", "%+1"] {
        for prefix in ["https://h/", "https://h?", "https://h/#"] {
            assert_eq!(refused(Url::parse(&format!("{prefix}{escape}"))).why, UrlWhy::Forbidden);
        }
    }
    let url = ok(Url::parse("https://h/%3F%23%2f%40?%250a#%25"), "escaped data");
    assert_eq!(url.target(), "/%3F%23%2f%40?%250a");
}

#[test]
fn normalize_only_absolute_path_segments() {
    for (raw, target) in [
        ("https://h/a/../%2e./b?@x", "/b?@x"),
        ("https://h/../a/%2E%2e/../.", "/"),
        ("https://h/a/字/.%2E?x=/../#frag", "/a/?x=/../"),
        ("https://h/a//../b/./", "/a/b/"),
        ("https://h//a/%2E", "//a/"),
        ("https://h/.../%2F../%252e?", "/.../%2F../%252e?"),
        ("file:///a/b/..", "/a/"),
        ("mailto:user/../x", "user/../x"),
    ] {
        let url = ok(Url::parse(raw), "valid URL");
        assert_eq!(url.normalized_target().as_ref(), target, "{raw}");
        assert_eq!(url.as_str(), raw);
    }
}
