//! The crate's promises, each with its oracle and, for the stateful parts, a planted bug:
//!
//! - `hpack_rfc`: every example of RFC 7541 Appendix C, byte for byte, with the dynamic table's
//!   state after each; the Huffman code complete and prefix-free; the static table's entries.
//! - `hpack_props`: for generated field lists, encode then decode is the identity and the two
//!   dynamic tables stay equal (plant: the decoder's eviction off by one).
//! - `frames`: the frame header's layout, the bytes our preface makes, the stream state table.
//! - `conn_props`: a client and a server wired back to back deliver every body byte once and in
//!   order, whatever the windows, frame sizes and the cuts in the bytes, and end with no stream
//!   left; no window leaves 0..=2^31-1 (plant: a WINDOW_UPDATE applied to the wrong stream).
//! - `attacks`: rapid reset, the CONTINUATION flood, the SETTINGS and PING floods, the zero-window
//!   stall, the header list bomb: each ends in its typed error within its cap.

use alloc::{string::String, vec, vec::Vec};

use blaze_own::Alloc;

mod attacks;
mod conn_props;
mod frames;
mod hpack_props;
mod hpack_rfc;

/// The allocator every test passes in.
pub(crate) fn alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// The bytes a hex string names; spaces are ignored.
pub(crate) fn hex(text: &str) -> Vec<u8> {
    let digits: Vec<u8> = text.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
    let mut out = vec![0; digits.len() / 2];
    blaze_hex::decode_into(&digits, &mut out).unwrap_or_else(|why| panic!("`{text}` is not hex: {why:?}"));
    out
}

/// The bytes of `pieces`, one after another.
pub(crate) fn cat(pieces: &[&[u8]]) -> Vec<u8> {
    pieces.concat()
}

/// Copy wire bytes for comparison with the test oracle.
pub(crate) fn bytes(v: &[u8]) -> Vec<u8> {
    v.to_vec()
}

/// A field list as text, for messages.
pub(crate) fn show(fields: &[(Vec<u8>, Vec<u8>)]) -> String {
    let mut out = String::new();
    for (name, value) in fields {
        out.push_str(&String::from_utf8_lossy(name));
        out.push_str(": ");
        out.push_str(&String::from_utf8_lossy(value));
        out.push('\n');
    }
    out
}

#[test]
fn request_targets_and_authority_agree_in_both_directions() {
    use crate::{Field, Fields, RequestHead, head};

    let cases: &[(&[u8], &[u8], &[u8], bool)] = &[
        (b"OPTIONS", b"*", b"example.org", true),
        (b"GET", b"/a%20b?q=1&k=v", b"[::1]:8443", true),
        (b"GET", b"*", b"example.org", false),
        (b"GET", b"", b"example.org", false),
        (b"GET", b"/bad%ff%", b"example.org", false),
        (b"GET", b"/#fragment", b"example.org", false),
        (b"GET", b"/", b"user@example.org", false),
        (b"GET", b"/", b"example%2forg", false),
        (b"GET", b"/", b"a,b", false),
        (b"GET", b"/", b"host:65536", false),
        (b"GET", b"/", b"[::1", false),
        (b"G/ET", b"/", b"example.org", false),
    ];
    for &(method, path, authority, valid) in cases {
        let head = RequestHead { method, path: Some(path), scheme: Some(b"https"), authority: Some(authority), fields: &[] };
        let mut wire = Fields::new_in(alloc());
        wire.push(b":method", method, false).unwrap();
        wire.push(b":scheme", b"https", false).unwrap();
        wire.push(b":path", path, false).unwrap();
        wire.push(b":authority", authority, false).unwrap();
        assert_eq!(head::check_request(&wire).is_ok(), valid);
        assert_eq!(head::check_outgoing_request(&head).is_ok(), valid);
    }

    let host = Field::new(b"host", b"EXAMPLE.org");
    let fields = [host, host];
    let request = RequestHead {
        method: b"GET",
        path: Some(b"/"),
        scheme: Some(b"https"),
        authority: None,
        fields: &[],
    };
    assert!(head::check_outgoing_request(&request).is_err());
    let urn = RequestHead { scheme: Some(b"urn"), path: Some(b"example:thing"), ..request };
    head::check_outgoing_request(&urn).unwrap();
    let mut wire = Fields::new_in(alloc());
    wire.push(b":method", b"GET", false).unwrap();
    wire.push(b":scheme", b"urn", false).unwrap();
    wire.push(b":path", b"example:thing", false).unwrap();
    head::check_request(&wire).unwrap();
    let request = RequestHead { fields: core::slice::from_ref(&host), ..request };
    assert!(head::check_outgoing_request(&request).is_ok());
    let request = RequestHead { authority: Some(b"example.org"), ..request };
    assert!(head::check_outgoing_request(&request).is_ok());
    assert!(head::check_outgoing_request(&RequestHead { fields: &fields, ..request }).is_err());
    assert!(head::check_outgoing_request(&RequestHead { authority: Some(b"other"), ..request }).is_err());

    let hosts: &[(&[u8], &[u8], bool)] = &[
        (b"example.org", b"EXAMPLE.org:0443", true),
        (b"example.org", b"example.org:80", false),
        (b"[::1]", b"[0:0:0:0:0:0:0:1]", true),
        (b"[::1]", b"[::2]", false),
    ];
    for &(authority, host, valid) in hosts {
        let fields = [Field::new(b"host", host)];
        let head = RequestHead { authority: Some(authority), fields: &fields, ..request };
        assert_eq!(head::check_outgoing_request(&head).is_ok(), valid);
        let mut wire = Fields::new_in(alloc());
        wire.push(b":method", b"GET", false).unwrap();
        wire.push(b":scheme", b"https", false).unwrap();
        wire.push(b":path", b"/", false).unwrap();
        wire.push(b":authority", authority, false).unwrap();
        wire.push(b"host", host, false).unwrap();
        assert_eq!(head::check_request(&wire).is_ok(), valid);
    }
}

#[test]
fn framing_fields_obey_the_section_context() {
    use crate::{Field, Fields, HeadWhy, ResponseHead, head};

    assert_eq!(head::check_regular(b"x/y", b"ok"), Err(HeadWhy::NameByte { byte: b'/' }));
    assert_eq!(head::check_regular(b"x", b"a\x7fb"), Err(HeadWhy::ValueByte { byte: 127 }));
    assert_eq!(head::check_regular(b"x", b"a\t\xff"), Ok(()));
    assert_eq!(head::check_regular(b"te", b"Trailers"), Ok(()));
    for field in [
        Field::new(b"te", b"trailers"),
        Field::new(b"content-length", b"0"),
        Field::new(b"host", b"example.org"),
        Field::new(b":status", b"200"),
    ] {
        let mut wire = Fields::new_in(alloc());
        wire.push(field.name, field.value, false).unwrap();
        let rejected = head::check_outgoing_trailers(&[field]).unwrap_err();
        assert_eq!(head::check_trailers(&wire), Err(rejected.why));
    }

    let mut wire = Fields::new_in(alloc());
    wire.push(b":status", b"200", false).unwrap();
    wire.push(b"content-length", b"2", false).unwrap();
    assert_eq!(head::check_response(&wire).unwrap().content_length, Some(2));
    wire.push(b"content-length", b"3", false).unwrap();
    assert_eq!(head::check_response(&wire), Err(HeadWhy::ContentLength));
    let length = Field::new(b"content-length", b"2");
    let conflict = [length, Field::new(b"content-length", b"3")];
    let response = ResponseHead { status: 200, fields: &conflict };
    assert_eq!(head::check_outgoing_response(&response).unwrap_err().index, Some(1));
    for status in [103, 204, 205] {
        let response = ResponseHead { status, fields: &[length] };
        assert_eq!(head::check_outgoing_response(&response).unwrap_err().why, HeadWhy::ContentLength);
    }
    let response = ResponseHead { status: 200, fields: &[Field::new(b"te", b"trailers")] };
    assert_eq!(head::check_outgoing_response(&response).unwrap_err().why, HeadWhy::ConnectionSpecific);
    head::check_outgoing_response(&ResponseHead { status: 304, fields: &[length] }).unwrap();
    let zero = Field::new(b"content-length", b"0");
    head::check_outgoing_response(&ResponseHead { status: 205, fields: &[zero] }).unwrap();
    let list = Field::new(b"content-length", b"2, 2");
    assert_eq!(head::check_outgoing_fields(&[list]).unwrap_err().why, HeadWhy::ContentLength);
}

#[test]
fn representation_and_trailer_fields_belong_in_the_head() {
    use crate::{Field, Fields, HeadWhy, head};

    for field in [
        Field::new(b"content-type", b"text/plain"),
        Field::new(b"content-encoding", b"gzip"),
        Field::new(b"trailer", b"etag"),
        Field::new(b"expect", b"100-continue"),
        Field::new(b"if-match", b"*"),
        Field::new(b"if-none-match", b"*"),
        Field::new(b"if-modified-since", b"Sun, 06 Nov 1994 08:49:37 GMT"),
        Field::new(b"if-unmodified-since", b"Sun, 06 Nov 1994 08:49:37 GMT"),
        Field::new(b"if-range", b"\"v1\""),
    ] {
        head::check_outgoing_fields(&[field]).unwrap();
        assert_eq!(head::check_outgoing_trailers(&[field]).unwrap_err().why, HeadWhy::ForbiddenTrailer);
        let mut trailers = Fields::new_in(alloc());
        trailers.push(field.name, field.value, false).unwrap();
        assert_eq!(head::check_trailers(&trailers), Err(HeadWhy::ForbiddenTrailer));
    }
}

#[test]
fn repeated_singletons_fail_before_delivery_or_encoding() {
    use crate::HeadWhy::{AuthorityHost, ContentLength, ForbiddenTrailer, RepeatedField};
    use crate::{Field, Fields, RequestHead, ResponseHead, head};

    for (field, why, trailer_why) in [
        (Field::new(b"content-length", b"2"), ContentLength, ContentLength),
        (Field::new(b"host", b"example.org"), AuthorityHost, AuthorityHost),
        (Field::new(b"range", b"bytes=0-1"), RepeatedField, ForbiddenTrailer),
        (Field::new(b"content-range", b"bytes 0-1/2"), RepeatedField, ForbiddenTrailer),
        (Field::new(b"etag", b"\"v1\""), RepeatedField, RepeatedField),
        (Field::new(b"location", b"/next"), RepeatedField, ForbiddenTrailer),
        (Field::new(b"content-type", b"text/plain"), RepeatedField, ForbiddenTrailer),
        (Field::new(b"content-location", b"/here"), RepeatedField, ForbiddenTrailer),
        (Field::new(b"authorization", b"Basic YTpi"), RepeatedField, ForbiddenTrailer),
        (Field::new(b"proxy-authorization", b"Basic YTpi"), RepeatedField, ForbiddenTrailer),
    ] {
        let fields = [field, Field::new(b"x", b"ok"), field];
        let request = RequestHead {
            method: b"GET",
            scheme: Some(b"https"),
            authority: Some(b"example.org"),
            path: Some(b"/"),
            fields: &fields,
        };
        let fault = head::check_outgoing_request(&request).unwrap_err();
        assert_eq!(fault.index, Some(2));
        assert_eq!(fault.why, why);
        assert_eq!(head::check_outgoing_trailers(&fields).unwrap_err().why, trailer_why);
        assert_eq!(head::check_outgoing_response(&ResponseHead { status: 200, fields: &fields }), Err(fault));
        let mut req = Fields::new_in(alloc());
        req.push(b":method", b"GET", false).unwrap();
        req.push(b":scheme", b"https", false).unwrap();
        req.push(b":authority", b"example.org", false).unwrap();
        req.push(b":path", b"/", false).unwrap();
        let mut res = Fields::new_in(alloc());
        res.push(b":status", b"200", false).unwrap();
        let mut trailers = Fields::new_in(alloc());
        for item in fields {
            req.push(item.name, item.value, false).unwrap();
            res.push(item.name, item.value, false).unwrap();
            trailers.push(item.name, item.value, false).unwrap();
        }
        assert_eq!(head::check_request(&req), Err(why));
        assert_eq!(head::check_response(&res), Err(why));
        assert_eq!(head::check_trailers(&trailers), Err(trailer_why));
    }
}

#[test]
fn te_allows_only_trailers_across_request_field_lines() {
    use crate::{Field, Fields, HeadWhy, RequestHead, head};

    let fields = [Field::new(b"te", b"trailers"), Field::new(b"te", b"Trailers")];
    let request = RequestHead {
        method: b"GET",
        scheme: Some(b"https"),
        authority: Some(b"example.org"),
        path: Some(b"/"),
        fields: &fields,
    };
    head::check_outgoing_request(&request).unwrap();
    let invalid = [Field::new(b"te", b"trailers"), Field::new(b"te", b"gzip")];
    let fault = head::check_outgoing_request(&RequestHead { fields: &invalid, ..request }).unwrap_err();
    assert_eq!(fault.index, Some(1));
    assert_eq!(fault.why, HeadWhy::TeNotTrailers);
    let mut wire = Fields::new_in(alloc());
    wire.push(b":method", b"GET", false).unwrap();
    wire.push(b":scheme", b"https", false).unwrap();
    wire.push(b":authority", b"example.org", false).unwrap();
    wire.push(b":path", b"/", false).unwrap();
    wire.push(b"te", b"trailers", false).unwrap();
    head::check_request(&wire).unwrap();
    wire.push(b"te", b"Trailers", false).unwrap();
    head::check_request(&wire).unwrap();
    wire.push(b"te", b"gzip", false).unwrap();
    assert_eq!(head::check_request(&wire), Err(fault.why));
    assert_eq!(head::check_regular(b"te", b"trailers,\tTrailers"), Ok(()));
    assert_eq!(head::check_regular(b"te", b"trailers, gzip"), Err(HeadWhy::TeNotTrailers));
    assert_eq!(head::check_regular(b"te", b","), Err(HeadWhy::TeNotTrailers));
}

#[test]
fn pseudo_fields_are_unique_before_regular_fields_and_absent_in_trailers() {
    use crate::{Field, Fields, HeadWhy, head::{self, Pseudo}};

    let request = [
        (Field::new(b":method", b"GET"), Pseudo::Method),
        (Field::new(b":scheme", b"https"), Pseudo::Scheme),
        (Field::new(b":authority", b"example.org"), Pseudo::Authority),
        (Field::new(b":path", b"/"), Pseudo::Path),
    ];
    let response = [(Field::new(b":status", b"200"), Pseudo::Status)];
    for (field, which) in request.into_iter().chain(response) {
        let mut wire = Fields::new_in(alloc());
        wire.push(b"x", b"ok", false).unwrap();
        wire.push(field.name, field.value, false).unwrap();
        assert_eq!(head::check_trailers(&wire), Err(HeadWhy::PseudoInTrailers));
        let prefix = if which == Pseudo::Status { response.as_slice() } else { request.as_slice() };
        for late in [false, true] {
            wire.clear();
            for (header, _) in prefix {
                wire.push(header.name, header.value, false).unwrap();
            }
            if late {
                wire.push(b"x", b"ok", false).unwrap();
            }
            wire.push(field.name, field.value, false).unwrap();
            let result = if which == Pseudo::Status { head::check_response(&wire) } else { head::check_request(&wire) };
            let why = if late { HeadWhy::PseudoAfterRegular } else { HeadWhy::PseudoTwice { which } };
            assert_eq!(result, Err(why));
        }
    }
}

#[test]
fn regular_field_boundaries_match_in_both_directions() {
    use crate::{Field, Fields, HeadWhy, ResponseHead, head};

    for (field, why) in [
        (Field::new(b"keep-alive", b"timeout=5"), HeadWhy::ConnectionSpecific),
        (Field::new(b"proxy-connection", b"close"), HeadWhy::ConnectionSpecific),
        (Field::new(b"upgrade", b"h2c"), HeadWhy::ConnectionSpecific),
        (Field::new(b"http2-settings", b"x"), HeadWhy::ConnectionSpecific),
        (Field::new(b"x", b" a"), HeadWhy::ValueEdgeSpace),
        (Field::new(b"x", b"a "), HeadWhy::ValueEdgeSpace),
        (Field::new(b"x", b"\ta"), HeadWhy::ValueEdgeSpace),
        (Field::new(b"x", b"a\t"), HeadWhy::ValueEdgeSpace),
        (Field::new(b"x", b"a\0b"), HeadWhy::ValueByte { byte: 0 }),
        (Field::new(b"x", b"a\rb"), HeadWhy::ValueByte { byte: b'\r' }),
        (Field::new(b"x", b"a\nb"), HeadWhy::ValueByte { byte: b'\n' }),
        (Field::new(b"x", b"a\x1fb"), HeadWhy::ValueByte { byte: 31 }),
        (Field::new(b"content-length", b"+1"), HeadWhy::ContentLength),
        (Field::new(b"content-length", b"-0"), HeadWhy::ContentLength),
        (Field::new(b"content-length", b"18446744073709551616"), HeadWhy::ContentLength),
    ] {
        let mut wire = Fields::new_in(alloc());
        wire.push(b":status", b"200", false).unwrap();
        wire.push(field.name, field.value, false).unwrap();
        assert_eq!(head::check_response(&wire), Err(why));
        let response = ResponseHead { status: 200, fields: core::slice::from_ref(&field) };
        assert_eq!(head::check_outgoing_response(&response).unwrap_err().why, why);
    }
    let length = Field::new(b"content-length", b"18446744073709551615");
    let response = ResponseHead { status: 200, fields: &[length] };
    assert_eq!(head::check_outgoing_response(&response), Ok(Some(u64::MAX)));
}
