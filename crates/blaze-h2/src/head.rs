//! Fields and heads: what a request or a response carries in its HEADERS, and the checks RFC 9113
//! section 8 puts on them, the same for what we send (a typed refusal before a byte goes out) and
//! what we receive (a malformed message: a stream error of type PROTOCOL_ERROR, section 8.1.1).
//!
//! Section 8.2.1: "A field name MUST NOT contain characters in the ranges 0x00-0x20, 0x41-0x5a,
//! or 0x7f-0xff (all ranges inclusive). ... With the exception of pseudo-header fields ..., which
//! have a name that starts with a single colon, field names MUST NOT include a colon (ASCII COLON,
//! 0x3a). A field value MUST NOT contain the zero value (ASCII NUL, 0x00), line feed (ASCII LF,
//! 0x0a), or carriage return (ASCII CR, 0x0d) at any position. A field value MUST NOT start or
//! end with an ASCII whitespace character (ASCII SP or HTAB, 0x20 or 0x09)."
//!
//! Section 8.2.2: "An endpoint MUST NOT generate an HTTP/2 message containing connection-specific
//! header fields ... (e.g., Keep-Alive, Proxy-Connection, Transfer-Encoding, and Upgrade) ...
//! The only exception to this is the TE header field, which MAY be present in an HTTP/2 request;
//! when it is, it MUST NOT contain any value other than "trailers"." `connection` itself is the
//! first such field.
//!
//! Section 8.3: "Pseudo-header fields are only valid in the context in which they are defined.
//! ... All pseudo-header fields MUST appear in a field block before all regular field lines. ...
//! The same pseudo-header field name MUST NOT appear more than once in a field block. ... Trailers
//! MUST NOT include pseudo-header fields." Section 8.3.1: a request has exactly one `:method`,
//! `:scheme` and `:path` (not empty for `http` and `https`), unless it is a CONNECT (section 8.5:
//! `:method` and `:authority` only). Section 8.3.2: a response has `:status` alone. `:protocol`
//! (RFC 8441) is refused by name: we never send SETTINGS_ENABLE_CONNECT_PROTOCOL.

#![blaze::sans_io]

use core::fmt;

use blaze_own::{Alloc, AllocFailure};

use crate::Buffer;

/// One field as the caller gives it or reads it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Field<'f> {
    pub name: &'f [u8],
    pub value: &'f [u8],
    /// Never indexed by HPACK (RFC 7541 section 7.1.3): a secret such as `authorization`.
    pub sensitive: bool,
}

impl<'f> Field<'f> {
    /// A field HPACK may index.
    pub const fn new(name: &'f [u8], value: &'f [u8]) -> Field<'f> {
        Field { name, value, sensitive: false }
    }

    /// A field HPACK never indexes.
    pub const fn sensitive(name: &'f [u8], value: &'f [u8]) -> Field<'f> {
        Field { name, value, sensitive: true }
    }
}

#[derive(Clone, Copy, Debug)]
struct Span {
    name_end: u32,
    value_end: u32,
    sensitive: bool,
}

/// A decoded field list, its bytes in the caller's allocator.
pub struct Fields<'a> {
    bytes: Buffer<'a, u8>,
    spans: Buffer<'a, Span>,
}

impl<'a> Fields<'a> {
    /// An empty list.
    pub fn new_in(alloc: Alloc<'a>) -> Fields<'a> {
        Fields { bytes: Buffer::new_in(alloc), spans: Buffer::new_in(alloc) }
    }

    /// Appends a field.
    pub fn push(&mut self, name: &[u8], value: &[u8], sensitive: bool) -> Result<(), AllocFailure> {
        let len = self.bytes.as_slice().len();
        let additional = name.len().saturating_add(value.len());
        let overflow = || AllocFailure::CapacityOverflow { what: "HTTP/2 field bytes", len, additional };
        let boundary = len.checked_add(name.len()).ok_or_else(overflow)?;
        let end = boundary.checked_add(value.len()).ok_or_else(overflow)?;
        let name_end = crate::wire_len("HTTP/2 field name end", boundary)?;
        let value_end = crate::wire_len("HTTP/2 field value end", end)?;
        with alloc = self.bytes.alloc() {
            self.bytes.vec_mut().try_reserve(additional)?;
            self.spans.vec_mut().try_reserve(1)?;
            self.bytes.vec_mut().try_extend_from_slice(name)?;
            self.bytes.vec_mut().try_extend_from_slice(value)?;
            self.spans.vec_mut().try_push(Span { name_end, value_end, sensitive }).map_err(|refused| refused.why)
        }
    }

    /// Empties the list, keeping its buffers.
    pub fn clear(&mut self) {
        self.bytes.vec_mut().clear();
        self.spans.vec_mut().clear();
    }

    /// How many fields.
    pub fn len(&self) -> usize {
        self.spans.as_slice().len()
    }

    /// RFC 9113 field section size, without walking the decoded list again.
    pub(crate) fn list_size(&self) -> u64 {
        let bytes = self.spans.as_slice().last().map_or(0, |span| u64::from(span.value_end));
        let count = u64::try_from(self.len()).unwrap_or(u64::MAX);
        bytes.saturating_add(count.saturating_mul(32))
    }

    /// Whether it holds no field.
    pub fn is_empty(&self) -> bool {
        self.spans.as_slice().is_empty()
    }

    /// The field at `i`, in the order it came.
    pub fn get(&self, i: usize) -> Option<Field<'_>> {
        let span = *self.spans.as_slice().get(i)?;
        let start = match i.checked_sub(1) {
            None => 0,
            Some(previous) => self.spans.as_slice().get(previous)?.value_end,
        };
        let bytes = self.bytes.as_slice();
        let Ok(start) = usize::try_from(start) else { return None };
        let Ok(name_end) = usize::try_from(span.name_end) else { return None };
        let Ok(value_end) = usize::try_from(span.value_end) else { return None };
        Some(Field { name: bytes.get(start..name_end)?, value: bytes.get(name_end..value_end)?, sensitive: span.sensitive })
    }

    /// The fields in the order they came.
    pub fn iter(&self) -> impl Iterator<Item = Field<'_>> + '_ {
        (0..self.len()).filter_map(move |i| self.get(i))
    }

    /// The first value of the field `name` (lower-case), if any.
    pub fn value(&self, name: &[u8]) -> Option<&[u8]> {
        self.iter().find(|f| f.name == name).map(|f| f.value)
    }

    /// A response's `:status`, once checked.
    pub fn status(&self) -> Option<u16> {
        parse_status(self.value(b":status")?)
    }
}

/// A pseudo-header field.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pseudo {
    Method,
    Scheme,
    Authority,
    Path,
    Status,
}

/// What is wrong with a head (RFC 9113 sections 8.1, 8.2, 8.3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HeadWhy {
    /// An empty field name.
    NameEmpty,
    /// An upper-case letter in a field name (section 8.2.1: names are lower-case).
    NameUpperCase,
    /// A byte no field name may hold (control, space, colon past the first byte, 0x7f and up).
    NameByte { byte: u8 },
    /// An ASCII control other than internal HTAB in a field value.
    ValueByte { byte: u8 },
    /// A field value that starts or ends with SP or HTAB.
    ValueEdgeSpace,
    /// A connection-specific field (`connection`, `proxy-connection`, `keep-alive`,
    /// `transfer-encoding`, `upgrade`), refused by name (section 8.2.2).
    ConnectionSpecific,
    /// `te` with a value other than `trailers`.
    TeNotTrailers,
    /// A repeated singleton field, including an `etag` repeated in trailers.
    RepeatedField,
    /// A field forbidden in trailers by RFC 9110 section 6.5.1.
    ForbiddenTrailer,
    /// An undefined pseudo-header or an invalid scheme or request target.
    PseudoUnknown,
    /// A pseudo-header after a regular field.
    PseudoAfterRegular,
    /// The same pseudo-header twice.
    PseudoTwice { which: Pseudo },
    /// A pseudo-header the message needs is missing.
    PseudoMissing { which: Pseudo },
    /// A pseudo-header in trailers.
    PseudoInTrailers,
    /// A CONNECT with `:scheme` or `:path`.
    ConnectWithPath,
    /// An empty `:path` on an `http` or `https` request.
    PathEmpty,
    /// A `:method` that is no token.
    Method,
    /// A `:status` outside 100..=599, or 101 (section 8.6: HTTP/2 has no protocol
    /// switch).
    Status,
    /// `:authority` and `host` that differ (section 8.3.1).
    AuthorityHost,
    AuthorityEncoding(core::str::Utf8Error),
    InvalidIpv6,
    PortOverflow { port: u64 },
    /// An invalid, repeated or forbidden `content-length`.
    ContentLength,
    /// A HEADERS after the final response's that does not end the stream (trailers end it,
    /// section 8.1).
    TrailersNotEnd,
    /// An informational response (1xx) that ends the stream (section 8.1).
    InformationalEnd,
}

impl fmt::Display for HeadWhy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            HeadWhy::NameEmpty => f.write_str("an empty field name (RFC 9113 section 8.2.1)"),
            HeadWhy::NameUpperCase => f.write_str("an upper-case field name (RFC 9113 section 8.2.1)"),
            HeadWhy::NameByte { byte } => write!(f, "byte {byte:#04x} in a field name (RFC 9113 section 8.2.1)"),
            HeadWhy::ValueByte { byte } => write!(f, "byte {byte:#04x} in a field value (RFC 9113 section 8.2.1)"),
            HeadWhy::ValueEdgeSpace => f.write_str("a field value with space at an end (RFC 9113 section 8.2.1)"),
            HeadWhy::ConnectionSpecific => f.write_str("a connection-specific field (RFC 9113 section 8.2.2)"),
            HeadWhy::TeNotTrailers => f.write_str("`te` other than `trailers` (RFC 9113 section 8.2.2)"),
            HeadWhy::RepeatedField => f.write_str("a repeated singleton field"),
            HeadWhy::ForbiddenTrailer => f.write_str("a field forbidden in trailers"),
            HeadWhy::PseudoUnknown => f.write_str("an invalid pseudo-header or request target (RFC 9113 section 8.3)"),
            HeadWhy::PseudoAfterRegular => f.write_str("a pseudo-header after a regular field (RFC 9113 section 8.3)"),
            HeadWhy::PseudoTwice { which } => write!(f, "{which:?} twice (RFC 9113 section 8.3)"),
            HeadWhy::PseudoMissing { which } => write!(f, "no {which:?} (RFC 9113 section 8.3)"),
            HeadWhy::PseudoInTrailers => f.write_str("a pseudo-header in trailers (RFC 9113 section 8.1)"),
            HeadWhy::ConnectWithPath => f.write_str("a CONNECT with :scheme or :path (RFC 9113 section 8.5)"),
            HeadWhy::PathEmpty => f.write_str("an empty :path (RFC 9113 section 8.3.1)"),
            HeadWhy::Method => f.write_str("a :method that is no token (RFC 9113 section 8.3.1)"),
            HeadWhy::Status => f.write_str("an invalid HTTP/2 :status (RFC 9113 sections 8.3.2, 8.6)"),
            HeadWhy::AuthorityHost => f.write_str("invalid or inconsistent :authority or host (RFC 9113 section 8.3.1)"),
            HeadWhy::AuthorityEncoding(error) => write!(f, "invalid IPv6 literal encoding: {error}"),
            HeadWhy::InvalidIpv6 => f.write_str("invalid IPv6 address syntax in authority"),
            HeadWhy::PortOverflow { port } => write!(f, "authority port {port} exceeds 65535"),
            HeadWhy::ContentLength => f.write_str("an invalid, repeated or forbidden content-length (RFC 9113 section 8.1.1)"),
            HeadWhy::TrailersNotEnd => f.write_str("trailers that do not end the stream (RFC 9113 section 8.1)"),
            HeadWhy::InformationalEnd => f.write_str("a 1xx response that ends the stream (RFC 9113 section 8.1)"),
        }
    }
}

/// A head refused before it was sent: the field (its index among the caller's fields, or none
/// for a pseudo-header the head's own members give) and why.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HeadFault {
    pub index: Option<u16>,
    pub why: HeadWhy,
}

impl fmt::Display for HeadFault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.index {
            Some(index) => write!(f, "field {index}: {}", self.why),
            None => write!(f, "{}", self.why),
        }
    }
}

/// A request's head as the caller gives it. The pseudo-headers are members, so their order and
/// number are right by construction; `fields` are the regular fields.
#[derive(Clone, Copy, Debug)]
pub struct RequestHead<'h> {
    pub method: &'h [u8],
    /// None only for CONNECT.
    pub scheme: Option<&'h [u8]>,
    pub authority: Option<&'h [u8]>,
    /// None only for CONNECT.
    pub path: Option<&'h [u8]>,
    pub fields: &'h [Field<'h>],
}

/// A response's head as the caller gives it.
#[derive(Clone, Copy, Debug)]
pub struct ResponseHead<'h> {
    pub status: u16,
    pub fields: &'h [Field<'h>],
}

#[blaze::pure]
fn eq_ignore_ascii_case_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if !a[i].eq_ignore_ascii_case(&b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[blaze::pure]
fn strip_prefix_bytes(bytes: &[u8], prefix: u8) -> Option<&[u8]> {
    let [first, rest @ ..] = bytes else { return None };
    (*first == prefix).then_some(rest)
}

#[blaze::pure]
fn contains_byte(bytes: &[u8], byte: u8) -> bool {
    bytes.iter().any(|&candidate| candidate == byte)
}

/// Whether `byte` is a token character (RFC 9110 section 5.6.2).
fn is_tchar(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || contains_byte(b"!#$%&'*+-.^_`|~", byte)
}

/// The checks of section 8.2.1 on a regular field's name, and section 8.2.2's refusals.
pub fn check_regular(name: &[u8], value: &[u8]) -> Result<(), HeadWhy> {
    if name.is_empty() {
        return Err(HeadWhy::NameEmpty);
    }
    for &byte in name {
        if byte.is_ascii_uppercase() {
            return Err(HeadWhy::NameUpperCase);
        }
        if !is_tchar(byte) {
            return Err(HeadWhy::NameByte { byte });
        }
    }
    check_value(value)?;
    match name {
        b"connection" | b"proxy-connection" | b"keep-alive" | b"transfer-encoding" | b"upgrade" | b"http2-settings" => {
            Err(HeadWhy::ConnectionSpecific)
        }
        // TE is a list (RFC 9110 section 10.1.4). Each member on each
        // request field line must be trailers (RFC 9113 section 8.2.2).
        b"te" => {
            let mut members = value.split(|&b| b == b',')
                .map(<[u8]>::trim_ascii)
                .filter(|item| !item.is_empty())
                .peekable();
            if members.peek().is_none() || !members.all(|item| item.eq_ignore_ascii_case(b"trailers")) {
                return Err(HeadWhy::TeNotTrailers);
            }
            Ok(())
        }
        _regular_name => Ok(()),
    }
}

/// The checks of section 8.2.1 on a field's value.
pub fn check_value(value: &[u8]) -> Result<(), HeadWhy> {
    let invalid = value.iter().find(|&&b| b.is_ascii_control() && b != b'\t');
    if let Some(&byte) = invalid {
        return Err(HeadWhy::ValueByte { byte });
    }
    let edge = |b: Option<&u8>| matches!(b, Some(b' ' | b'\t'));
    if edge(value.first()) || edge(value.last()) {
        return Err(HeadWhy::ValueEdgeSpace);
    }
    Ok(())
}

#[blaze::pure]
fn valid_status(status: u16) -> bool {
    (100..=599).contains(&status) && status != 101
}

/// HTTP status code, excluding protocol switch.
pub fn parse_status(value: &[u8]) -> Option<u16> {
    let [a, b, c] = *value else { return None };
    if !(a.is_ascii_digit() && b.is_ascii_digit() && c.is_ascii_digit()) || a == b'0' {
        return None;
    }
    let status = u16::from(a - b'0') * 100 + u16::from(b - b'0') * 10 + u16::from(c - b'0');
    valid_status(status).then_some(status)
}

/// A `content-length` value: decimal digits only.
fn parse_length(value: &[u8]) -> Option<u64> {
    if value.is_empty() || !value.iter().all(u8::is_ascii_digit) {
        return None;
    }
    let mut n: u64 = 0;
    for &d in value {
        n = n.checked_mul(10)?.checked_add(u64::from(d - b'0'))?;
    }
    Some(n)
}

/// Request methods that change response framing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Method {
    Head,
    Connect,
    Other,
}

impl Method {
    pub(crate) fn framing(method: &[u8]) -> Self {
        match method {
            b"HEAD" => Self::Head,
            b"CONNECT" => Self::Connect,
            _other_method => Self::Other,
        }
    }
}

/// What a received head says that the stream needs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Checked {
    /// The `content-length`, when given.
    pub content_length: Option<u64>,
    /// For a response, its status; for a request, 0.
    pub status: u16,
    /// Request framing, or `Other` for a response.
    pub method: Method,
}

#[derive(Clone, Copy)]
enum Host<'a> {
    Name(&'a [u8]),
    V6(core::net::Ipv6Addr),
}

#[derive(Clone, Copy)]
struct Authority<'a> {
    host: Host<'a>,
    port: Option<u16>,
}

impl Authority<'_> {
    #[blaze::pure]
    fn agrees(self, other: Authority<'_>, default_port: Option<u16>) -> bool {
        if self.port.or(default_port) != other.port.or(default_port) {
            return false;
        }
        match (self.host, other.host) {
            (Host::Name(a), Host::Name(b)) => eq_ignore_ascii_case_bytes(a, b),
            (Host::V6(a), Host::V6(b)) => a == b,
            (Host::Name(_), Host::V6(_)) | (Host::V6(_), Host::Name(_)) => false,
        }
    }
}

#[blaze::pure]
fn check_authority(authority: &[u8], connect: bool) -> Result<Authority<'_>, HeadWhy> {
    check_value(authority)?;
    let invalid = HeadWhy::AuthorityHost;
    let (host, suffix) = if let Some(rest) = strip_prefix_bytes(authority, b'[') {
        let end = rest.iter().position(|&b| b == b']').ok_or(invalid)?;
        let literal = core::str::from_utf8(rest.get(..end).ok_or(invalid)?).map_err(HeadWhy::AuthorityEncoding)?;
        let Ok(addr) = literal.parse::<core::net::Ipv6Addr>() else { return Err(HeadWhy::InvalidIpv6) };
        let suffix = strip_prefix_bytes(rest.get(end..).ok_or(invalid)?, b']').ok_or(invalid)?;
        (Host::V6(addr), suffix)
    } else {
        let end = authority.iter().position(|&b| b == b':').unwrap_or(authority.len());
        let name = authority.get(..end).ok_or(invalid)?;
        if name.is_empty() || !name.iter().all(|&b| b.is_ascii_alphanumeric() || contains_byte(b"-._~", b)) {
            return Err(invalid);
        }
        (Host::Name(name), authority.get(end..).ok_or(invalid)?)
    };
    if suffix.is_empty() && !connect {
        return Ok(Authority { host, port: None });
    }
    let port = strip_prefix_bytes(suffix, b':').ok_or(invalid)?;
    let port = parse_length(port).ok_or(invalid)?;
    let Ok(number) = u16::try_from(port) else { return Err(HeadWhy::PortOverflow { port }) };
    if connect && number == 0 {
        return Err(invalid);
    }
    Ok(Authority { host, port: Some(number) })
}

/// RFC 3986 path and query characters, including complete percent triplets.
#[blaze::pure]
fn valid_path(bytes: &[u8]) -> bool {
    let mut iter = bytes.iter();
    while let Some(&byte) = iter.next() {
        if byte == b'%' {
            if !iter.next().is_some_and(u8::is_ascii_hexdigit) || !iter.next().is_some_and(u8::is_ascii_hexdigit) {
                return false;
            }
        } else if !byte.is_ascii_alphanumeric() && !contains_byte(b"-._~!$&'()*+,;=:@/?", byte) {
            return false;
        }
    }
    true
}

#[blaze::pure]
fn check_target<'a>(
    method: &[u8],
    scheme: Option<&[u8]>,
    authority: Option<&'a [u8]>,
    path: Option<&[u8]>,
) -> Result<Section<'a>, HeadWhy> {
    if method.is_empty() || !method.iter().all(|&b| is_tchar(b)) {
        return Err(HeadWhy::Method);
    }
    if method == b"CONNECT" {
        if scheme.is_some() || path.is_some() {
            return Err(HeadWhy::ConnectWithPath);
        }
        let authority = authority.ok_or(HeadWhy::PseudoMissing { which: Pseudo::Authority })?;
        let authority = check_authority(authority, true)?;
        return Ok(Section::Request { authority: Some(authority), default_port: None });
    }
    let scheme = scheme.ok_or(HeadWhy::PseudoMissing { which: Pseudo::Scheme })?;
    check_value(scheme)?;
    if !scheme.first().is_some_and(u8::is_ascii_alphabetic)
        || !scheme.iter().all(|&b| b.is_ascii_alphanumeric() || contains_byte(b"+-.", b))
    {
        return Err(HeadWhy::PseudoUnknown);
    }
    let path = path.ok_or(HeadWhy::PseudoMissing { which: Pseudo::Path })?;
    check_value(path)?;
    // RFC 9113 section 8.3.1 permits other schemes, including URIs without
    // an authority and with a rootless path (for example urn:example:thing).
    let default_port = if eq_ignore_ascii_case_bytes(scheme, b"http") {
        Some(80)
    } else if eq_ignore_ascii_case_bytes(scheme, b"https") {
        Some(443)
    } else {
        None
    };
    let http = default_port.is_some();
    let authority = match authority {
        Some(value) if !http && value.is_empty() => Some(Authority { host: Host::Name(value), port: None }),
        Some(value) => Some(check_authority(value, false)?),
        None => None,
    };
    let section = Section::Request { authority, default_port };
    if http && path.is_empty() {
        return Err(HeadWhy::PathEmpty);
    }
    if path == b"*" {
        return if method == b"OPTIONS" { Ok(section) } else { Err(HeadWhy::PseudoUnknown) };
    }
    if !http && authority.is_none() && matches!(path, [b'/', b'/', ..]) {
        return Err(HeadWhy::PseudoUnknown);
    }
    let needs_slash = http || (authority.is_some() && !path.is_empty() && path.first() != Some(&b'?'));
    if (needs_slash && path.first() != Some(&b'/')) || !valid_path(path) {
        return Err(HeadWhy::PseudoUnknown);
    }
    Ok(section)
}

enum Section<'a> {
    Request { authority: Option<Authority<'a>>, default_port: Option<u16> },
    Response(u16),
    Trailers,
    Regular,
}

#[blaze::pure]
fn outgoing_fault(index: Option<usize>, why: HeadWhy) -> HeadFault {
    HeadFault { index: index.map(|i| u16::try_from(i).unwrap_or(u16::MAX)), why }
}

fn check_regulars<'a, E>(
    fields: impl Iterator<Item = Field<'a>>,
    section: Section<'_>,
    report: impl Fn(Option<usize>, HeadWhy) -> E,
) -> Result<Option<u64>, E> {
    let mut length = None;
    let mut host = None;
    const SINGLETONS: [&[u8]; 8] = [
        b"range", b"content-range", b"etag", b"location", b"content-type",
        b"content-location", b"authorization", b"proxy-authorization",
    ];
    let mut seen = [false; SINGLETONS.len()];
    for (i, field) in fields.enumerate() {
        let fault = |why| report(Some(i), why);
        if field.name.first() == Some(&b':') {
            return Err(fault(match section {
                Section::Trailers => HeadWhy::PseudoInTrailers,
                Section::Regular => HeadWhy::PseudoUnknown,
                Section::Request { .. } | Section::Response(_) => HeadWhy::PseudoAfterRegular,
            }));
        }
        check_regular(field.name, field.value).map_err(fault)?;
        let mut singletons = SINGLETONS.iter().zip(seen.iter_mut());
        if let Some(present) = singletons.find_map(|(&name, flag)| (name == field.name).then_some(flag)) {
            if matches!(section, Section::Trailers) && field.name != b"etag" {
                return Err(fault(HeadWhy::ForbiddenTrailer));
            }
            if *present {
                return Err(fault(HeadWhy::RepeatedField));
            }
            *present = true;
        }
        match field.name {
            b"content-encoding" | b"trailer" | b"expect" | b"if-match" | b"if-none-match"
            | b"if-modified-since" | b"if-unmodified-since" | b"if-range"
                if matches!(section, Section::Trailers) =>
            {
                return Err(fault(HeadWhy::ForbiddenTrailer));
            }
            b"te" if matches!(section, Section::Response(_) | Section::Trailers) => {
                return Err(fault(HeadWhy::ConnectionSpecific));
            }
            b"host" => {
                if matches!(section, Section::Trailers) || host.replace(field.value).is_some() {
                    return Err(fault(HeadWhy::AuthorityHost));
                }
                let parsed = check_authority(field.value, false).map_err(fault)?;
                if let Section::Request { authority: Some(authority), default_port } = section {
                    if !authority.agrees(parsed, default_port) {
                        return Err(fault(HeadWhy::AuthorityHost));
                    }
                }
            }
            b"content-length" => {
                if matches!(section, Section::Trailers | Section::Response(100..=199 | 204)) {
                    return Err(fault(HeadWhy::ContentLength));
                }
                let n = parse_length(field.value).ok_or_else(|| fault(HeadWhy::ContentLength))?;
                if length.is_some() || (matches!(section, Section::Response(205)) && n != 0) {
                    return Err(fault(HeadWhy::ContentLength));
                }
                length = Some(n);
            }
            _other_field => {}
        }
    }
    if matches!(section, Section::Request { authority: None, default_port: Some(_) }) && host.is_none() {
        return Err(report(None, HeadWhy::PseudoMissing { which: Pseudo::Authority }));
    }
    Ok(length)
}

/// Checks a received request's head (section 8.3.1).
pub fn check_request(fields: &Fields<'_>) -> Result<Checked, HeadWhy> {
    let (mut method, mut scheme, mut authority, mut path) = (None, None, None, None);
    let mut fields = fields.iter().peekable();
    while let Some(field) = fields.next_if(|field| field.name.first() == Some(&b':')) {
        let (slot, which) = match field.name {
            b":method" => (&mut method, Pseudo::Method),
            b":scheme" => (&mut scheme, Pseudo::Scheme),
            b":authority" => (&mut authority, Pseudo::Authority),
            b":path" => (&mut path, Pseudo::Path),
            _unknown_pseudo => return Err(HeadWhy::PseudoUnknown),
        };
        if slot.replace(field.value).is_some() {
            return Err(HeadWhy::PseudoTwice { which });
        }
    }
    let method = method.ok_or(HeadWhy::PseudoMissing { which: Pseudo::Method })?;
    let section = check_target(method, scheme, authority, path)?;
    let content_length = check_regulars(fields, section, |_, why| why)?;
    Ok(Checked { content_length, status: 0, method: Method::framing(method) })
}

/// Checks a received response's head (section 8.3.2).
pub fn check_response(fields: &Fields<'_>) -> Result<Checked, HeadWhy> {
    let mut status = None;
    let mut fields = fields.iter().peekable();
    while let Some(field) = fields.next_if(|field| field.name.first() == Some(&b':')) {
        if field.name != b":status" {
            return Err(HeadWhy::PseudoUnknown);
        }
        if status.replace(field.value).is_some() {
            return Err(HeadWhy::PseudoTwice { which: Pseudo::Status });
        }
    }
    let status = status.ok_or(HeadWhy::PseudoMissing { which: Pseudo::Status })?;
    let status = parse_status(status).ok_or(HeadWhy::Status)?;
    let content_length = check_regulars(fields, Section::Response(status), |_, why| why)?;
    Ok(Checked { content_length, status, method: Method::Other })
}

/// Checks received trailers (section 8.1: no pseudo-header).
pub fn check_trailers(fields: &Fields<'_>) -> Result<(), HeadWhy> {
    check_regulars(fields.iter(), Section::Trailers, |_, why| why).map(|_| ())
}

/// Checks an outgoing request and returns its declared content length.
pub fn check_outgoing_request(head: &RequestHead<'_>) -> Result<Option<u64>, HeadFault> {
    let section = check_target(head.method, head.scheme, head.authority, head.path)
        .map_err(|why| HeadFault { index: None, why })?;
    check_regulars(head.fields.iter().copied(), section, outgoing_fault)
}

/// Checks an outgoing response and returns its declared content length.
pub fn check_outgoing_response(head: &ResponseHead<'_>) -> Result<Option<u64>, HeadFault> {
    if !valid_status(head.status) {
        return Err(HeadFault { index: None, why: HeadWhy::Status });
    }
    check_regulars(head.fields.iter().copied(), Section::Response(head.status), outgoing_fault)
}

pub(crate) fn check_outgoing_trailers(fields: &[Field<'_>]) -> Result<(), HeadFault> {
    check_regulars(fields.iter().copied(), Section::Trailers, outgoing_fault).map(|_| ())
}

/// Checks regular fields independently of message context.
pub fn check_outgoing_fields(fields: &[Field<'_>]) -> Result<(), HeadFault> {
    check_regulars(fields.iter().copied(), Section::Regular, outgoing_fault).map(|_| ())
}

/// The three ASCII digits of `status` (100 to 999).
pub fn status_digits(status: u16) -> [u8; 3] {
    let digit = |n: u16| u8::try_from(n % 10).unwrap_or(0) + b'0';
    [digit(status / 100), digit(status / 10), digit(status)]
}
