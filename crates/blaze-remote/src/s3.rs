//! S3 requests: AWS Signature Version 4 (HMAC-SHA256 by `ring`, region `auto` as R2 takes it,
//! path-style `https://<endpoint>/<bucket>/<name>`), and the small XML of multipart uploads.
//! Pure functions: the time is given, and every string is made in the allocator the caller
//! names.
//!
//! Signed headers are `host`, `x-amz-content-sha256`, `x-amz-date`, and any `if-match` or
//! `if-none-match`. AWS's published vectors use an example secret, which is never written into
//! this tree; instead the test `sigv4_signs_as_the_algorithm_defines` recomputes a signature
//! from the algorithm's definition on an independent HMAC-SHA256 (blaze-sha256, held to RFC
//! 4231), under a secret derived from a constant label. That R2 accepts it is not measured until
//! the owner's bucket exists.
//!
//! Its SHA-256 and HMAC move off `ring` onto crates/blaze-sha2 (the fetch lane's), then `sign`'s
//! `ring` is Ed25519 signing alone.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_own::{Alloc, AllocFailure, DropWith, FixedString, LinearGuard, String, cap, format_into, replace_linear};

use crate::settings::Credentials;

pub(crate) const XML_MOST: usize = 1 << 20;
const FIELD_MOST: usize = 8192;

/// A request to send: its address and headers (the host one included).
pub struct Signed<'a> {
    url: String<Alloc<'a>>,
    headers: cap::Vec<(String<Alloc<'a>>, String<Alloc<'a>>)>,
}

impl<'a> Signed<'a> {
    pub fn url(&self) -> &str {
        self.url.as_str()
    }

    pub fn headers(&self) -> &[(String<Alloc<'a>>, String<Alloc<'a>>)] {
        self.headers.as_slice()
    }
}

impl Drop for Signed<'_> {
    fn drop(&mut self) {
        // The URL and header table are always built together in the signing allocator.
        replace_linear(&mut self.headers, cap::Vec::new()).drop_with(*self.url.allocator());
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Invalid(&'static str),
    Allocation(AllocFailure),
}

impl From<AllocFailure> for Error {
    fn from(why: AllocFailure) -> Self {
        Self::Allocation(why)
    }
}

impl From<&'static str> for Error {
    fn from(why: &'static str) -> Self {
        Self::Invalid(why)
    }
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Invalid(why) => f.write_str(why),
            Self::Allocation(why) => write!(f, "{why}"),
        }
    }
}

impl core::error::Error for Error {}

fn join<'a>(parts: &[&str], alloc: Alloc<'a>) -> Result<String<Alloc<'a>>, AllocFailure> {
    let mut out = String::new_in(alloc);
    for part in parts {
        out.try_push_str(part)?;
    }
    Ok(out)
}

/// HMAC-SHA256 of `message` under `key`: its 32-byte tag.
fn hmac_sha256(key: &[u8], message: &[u8]) -> [u8; 32] {
    blaze_sha256::hmac(key, message)
}

/// RFC 3986 encoding as SigV4 wants it, appended to `out`: unreserved bytes kept, `/` kept when
/// `path`.
fn encode_into(out: &mut String<Alloc<'_>>, text: &str, path: bool) -> Result<(), AllocFailure> {
    for b in text.bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~') || (path && b == b'/') {
            out.try_push(char::from(b))?;
        } else {
            out.try_push('%')?;
            for digit in blaze_hex::byte_upper(b) {
                out.try_push(char::from(digit))?;
            }
        }
    }
    Ok(())
}

/// RFC 3986 encoding as SigV4 wants it: unreserved bytes kept, `/` kept when `path`.
pub fn encode<'a>(text: &str, path: bool, alloc: Alloc<'a>) -> Result<String<Alloc<'a>>, AllocFailure> {
    let mut out = String::try_with_capacity_in(text.len().min(FIELD_MOST), alloc)?;
    encode_into(&mut out, text, path)?;
    Ok(out)
}

/// The civil date and time of `unix_s`, as `YYYYMMDDTHHMMSSZ` (Howard Hinnant's
/// days-to-civil).
pub fn amz_date(unix_s: u64) -> FixedString<32> {
    let days = unix_s / 86_400;
    let secs = unix_s % 86_400;
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = if m <= 2 { y + 1 } else { y };
    // Even a twenty-digit u64 year and the twelve remaining characters fit.
    let mut out = FixedString::new();
    format_into!(&mut out, "{y:04}{m:02}{d:02}T{:02}{:02}{:02}Z", secs / 3600, secs / 60 % 60, secs % 60);
    out
}

/// The host of an endpoint `https://host[:port]`.
pub fn host_of(endpoint: &str) -> &str {
    endpoint.trim_start_matches("https://").trim_end_matches('/')
}

// A generic S3 key can include interior spaces. Cache operations additionally
// require the namespace and alphabet checked by name::valid_object.
fn check_address(endpoint: &str, name: &str) -> Result<(), &'static str> {
    if endpoint.len() > 512 || crate::settings::parse_origin(endpoint).is_none() {
        return Err("invalid S3 origin");
    }
    if name.len() > 1024 || !crate::name::valid_relative(name) {
        return Err("invalid S3 object key");
    }
    Ok(())
}

/// Signs `method` of `name` in `bucket` at `endpoint`, with `query` (unencoded pairs) and the
/// conditional headers `extra`, over `body`.
pub fn sign<'a>(
    method: &str,
    endpoint: &str,
    bucket: &str,
    name: &str,
    query: &[(&str, &str)],
    extra: &[(&str, &str)],
    body: &[u8],
    credentials: &Credentials,
    unix_s: u64,
    alloc: Alloc<'a>,
) -> Result<Signed<'a>, Error> {
    check_address(endpoint, name)?;
    use crate::name::NameWhy;
    crate::name::part("bucket", bucket).map_err(|error| match error.why {
        NameWhy::Empty => "empty S3 bucket",
        NameWhy::TooLong => "S3 bucket name too long",
        NameWhy::Dot => "leading or trailing dot in S3 bucket",
        NameWhy::Reserved => "reserved S3 bucket name",
        NameWhy::Byte { .. } => "invalid byte in S3 bucket",
        NameWhy::Local => "local namespace used as S3 bucket",
    })?;
    if credentials.access_key_id.is_empty() || credentials.access_key_id.len() > 1024
        || !credentials.access_key_id.bytes().all(|b| b.is_ascii_graphic())
        || credentials.secret.expose().len() > FIELD_MOST
    {
        return Err(Error::Invalid("invalid S3 signing credentials"));
    }
    if query.len() > 128 || extra.len() > 128 || method.is_empty() || method.len() > 32
        || !method.bytes().all(|b| b.is_ascii_uppercase())
        || extra.iter().any(|(key, value)| key.is_empty()
            || !key.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
            || value.bytes().any(|b| b.is_ascii_control()))
        || query.iter().chain(extra.iter()).any(|(key, value)| key.len() > 1024 || value.len() > FIELD_MOST)
    {
        return Err(Error::Invalid("invalid or oversized S3 method, query or headers"));
    }
    let host = host_of(endpoint);
    let date_time = amz_date(unix_s);
    if date_time.len() != 16 {
        return Err(Error::Invalid("S3 signing year exceeds four digits"));
    }
    let date = date_time.as_str().get(..8).ok_or("invalid S3 signing date")?;
    let mut digest = [0; 64];
    let payload = blaze_hex::encode_array_str(&blaze_sha256::digest(body), &mut digest);
    let mut uri = String::new_in(alloc);
    uri.try_push('/')?;
    encode_into(&mut uri, bucket, false)?;
    uri.try_push('/')?;
    encode_into(&mut uri, name, true)?;
    let mut pairs = LinearGuard::new(with alloc = alloc { cap::Vec::try_with_capacity(query.len())? }, |v| v.drop_with(alloc));
    with alloc = alloc {
        for (k, v) in query {
            pairs.try_push((encode(k, false, alloc)?, encode(v, false, alloc)?)).map_err(|err| err.why)?;
        }
    };
    // A total order over (key, value): equal pairs are indistinguishable, so unstable is exact.
    pairs.as_mut_slice().sort_unstable();
    let mut canonical_query = String::new_in(alloc);
    for (i, (k, v)) in pairs.as_slice().iter().enumerate() {
        if i > 0 {
            canonical_query.try_push('&')?;
        }
        canonical_query.try_push_str(k)?;
        canonical_query.try_push('=')?;
        canonical_query.try_push_str(v)?;
    }
    let mut headers = LinearGuard::new(with alloc = alloc { cap::Vec::try_with_capacity(4 + extra.len())? }, |v| v.drop_with(alloc));
    let required = [("host", host), ("x-amz-content-sha256", payload), ("x-amz-date", date_time.as_str())];
    for (k, v) in required.into_iter().chain(extra.iter().copied()) {
        let mut key = String::try_from_str_in(k, alloc)?;
        key.make_ascii_lowercase();
        let value = String::try_from_str_in(v.trim(), alloc)?;
        with alloc = alloc { headers.try_push((key, value)).map_err(|err| err.why)?; }
    }
    headers.as_mut_slice().sort_unstable();
    let mut canonical_headers = String::new_in(alloc);
    let mut signed_headers = String::new_in(alloc);
    for (i, (k, v)) in headers.as_slice().iter().enumerate() {
        canonical_headers.try_push_str(k)?;
        canonical_headers.try_push(':')?;
        canonical_headers.try_push_str(v)?;
        canonical_headers.try_push('\n')?;
        if i > 0 {
            signed_headers.try_push(';')?;
        }
        signed_headers.try_push_str(k)?;
    }
    let canonical = join(&[method, "\n", &uri, "\n", &canonical_query, "\n", &canonical_headers, "\n", &signed_headers, "\n", payload], alloc)?;
    let scope = join(&[date, "/auto/s3/aws4_request"], alloc)?;
    let hash = blaze_hex::encode_array_str(&blaze_sha256::digest(canonical.as_bytes()), &mut digest);
    let to_sign = join(&["AWS4-HMAC-SHA256\n", date_time.as_str(), "\n", &scope, "\n", hash], alloc)?;
    let k_date = hmac_sha256(join(&["AWS4", credentials.secret.expose()], alloc)?.as_bytes(), date.as_bytes());
    let k_region = hmac_sha256(&k_date, b"auto");
    let k_service = hmac_sha256(&k_region, b"s3");
    let k_signing = hmac_sha256(&k_service, b"aws4_request");
    let signature = blaze_hex::encode_array_str(&hmac_sha256(&k_signing, to_sign.as_bytes()), &mut digest);
    let auth = join(&[
        "AWS4-HMAC-SHA256 Credential=", &credentials.access_key_id, "/", &scope,
        ", SignedHeaders=", &signed_headers, ", Signature=", signature,
    ], alloc)?;
    with alloc = alloc {
        headers.try_push((String::try_from_str_in("authorization", alloc)?, auth)).map_err(|err| err.why)?;
    };
    let separator = if canonical_query.is_empty() { "" } else { "?" };
    let url = join(&["https://", host, &uri, separator, &canonical_query], alloc)?;
    Ok(Signed { url, headers: LinearGuard::dismiss(headers) })
}

/// An unsigned address of a public object: `<public_url>/<name>`.
pub fn public<'a>(public_url: &str, name: &str, alloc: Alloc<'a>) -> Result<String<Alloc<'a>>, Error> {
    check_address(public_url, name)?;
    let mut out = String::try_from_str_in(public_url.trim_end_matches('/'), alloc)?;
    out.try_push('/')?;
    encode_into(&mut out, name, true)?;
    Ok(out)
}

/// Skip whole comments, including any apparent tags. S3 may also send whitespace
/// before its decision.
fn skip_comments(mut text: &str) -> Option<&str> {
    while let Some(comment) = text.trim_start().strip_prefix("<!--") {
        let (_, end) = comment.split_once("--")?;
        text = end.strip_prefix('>')?;
    }
    Some(text.trim_start())
}

/// Multipart results are flat. Consume each scalar and its matching end tag
/// before looking for another field, and require the entire document to close.
fn result_field<'a>(xml: &'a [u8], root: &str, field: &str) -> Option<&'a str> {
    if xml.len() > XML_MOST {
        return None;
    }
    let mut text = core::str::from_utf8(xml).ok()?.trim_start();
    if let Some(declaration) = text.strip_prefix("<?xml ") {
        let (attributes, rest) = declaration.split_once("?>")?;
        if attributes.contains('<') {
            return None;
        }
        text = rest;
    }
    text = skip_comments(text)?.strip_prefix('<')?.strip_prefix(root)?;
    // Consume quoted root attributes (normally xmlns) without treating a
    // quoted '>' as the end of the opening tag.
    while text.starts_with(char::is_whitespace) {
        text = text.trim_start();
        if text.starts_with('>') {
            break;
        }
        let (name, rest) = text.split_once('=')?;
        let name = name.trim_end();
        if name.is_empty() || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b":_-.".contains(&b)) {
            return None;
        }
        let rest = rest.trim_start();
        let quote = rest.chars().next()?;
        if quote != '"' && quote != '\'' {
            return None;
        }
        let (value, tail) = rest.strip_prefix(quote)?.split_once(quote)?;
        if value.contains('<') {
            return None;
        }
        text = tail;
    }
    text = text.strip_prefix('>')?;
    let mut found = None;
    loop {
        text = skip_comments(text)?;
        if let Some(end) = text.strip_prefix("</") {
            let tail = end.strip_prefix(root)?.strip_prefix('>')?;
            return if skip_comments(tail)?.is_empty() { found } else { None };
        }
        if let Some(data) = text.strip_prefix("<![CDATA[") {
            text = data.split_once("]]>")?.1;
        } else {
            let (tag, rest) = text.strip_prefix('<')?.split_once('>')?;
            let name = tag.strip_suffix('/').unwrap_or(tag).trim_end();
            if !name.starts_with(|c: char| c.is_ascii_alphabetic())
                || name == "Error"
                || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                return None;
            }
            if tag.ends_with('/') {
                if name == field {
                    return None;
                }
                text = rest;
            } else {
                let (value, end) = rest.split_once('<')?;
                text = end.strip_prefix('/')?.strip_prefix(name)?.strip_prefix('>')?;
                if value.contains("]]>") {
                    return None;
                }
                if name == field {
                    if found.is_some() || value.trim().is_empty() {
                        return None;
                    }
                    found = Some(value);
                }
            }
        }
    }
}

/// The upload id in an `InitiateMultipartUploadResult`.
pub fn upload_id(xml: &[u8]) -> Option<&str> {
    result_field(xml, "InitiateMultipartUploadResult", "UploadId").filter(|id| valid_upload(id))
}

pub(crate) fn valid_upload(id: &str) -> bool {
    (1..=4096).contains(&id.len()) && id.bytes().all(|b| b.is_ascii_graphic() && b != b'&')
}

/// The body of a `CompleteMultipartUpload`, built directly in the client's allocator.
pub fn complete_body<A: core::alloc::Allocator>(parts: &[(u32, String<Alloc<'_>>)], alloc: A) -> Result<String<A>, AllocFailure> {
    let mut out = String::try_from_str_in("<CompleteMultipartUpload>", alloc)?;
    for (n, etag) in parts {
        let mut number = FixedString::<10>::new();
        format_into!(&mut number, "{n}");
        out.try_push_str("<Part><PartNumber>")?;
        out.try_push_str(number.as_str())?;
        out.try_push_str("</PartNumber><ETag>")?;
        for ch in etag.chars() {
            match ch {
                '&' => out.try_push_str("&amp;")?,
                '<' => out.try_push_str("&lt;")?,
                ch => out.try_push(ch)?,
            }
        }
        out.try_push_str("</ETag></Part>")?;
    }
    out.try_push_str("</CompleteMultipartUpload>")?;
    Ok(out)
}

/// Whether a 200 answer's body is an S3 error (CompleteMultipartUpload can answer one).
pub fn is_error(xml: &[u8]) -> bool {
    result_field(xml, "CompleteMultipartUploadResult", "ETag").is_none()
}
