//! HTTP/3's frames (RFC 9114, 7), its SETTINGS, the stream types and signals WebTransport adds
//! (draft-ietf-webtrans-http3), the capsules a session's CONNECT stream carries (RFC 9297), and
//! the error codes of each.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::fmt;

use blaze_own::FixedVec;
use crate::Scratch;

use super::varint;

/// Frame types.
pub(crate) const DATA: u64 = 0x00;
pub(crate) const HEADERS: u64 = 0x01;
pub(crate) const CANCEL_PUSH: u64 = 0x03;
pub(crate) const SETTINGS: u64 = 0x04;
pub(crate) const PUSH_PROMISE: u64 = 0x05;
pub(crate) const GOAWAY: u64 = 0x07;
pub(crate) const MAX_PUSH_ID: u64 = 0x0d;
/// Not a frame: the signal a WebTransport bidirectional stream starts with, followed by its
/// session's ID and then the stream's bytes, with no length.
pub(crate) const WEBTRANSPORT_STREAM: u64 = 0x41;

/// Unidirectional stream types.
pub(crate) const STREAM_CONTROL: u64 = 0x00;
pub(crate) const STREAM_PUSH: u64 = 0x01;
pub(crate) const STREAM_QPACK_ENCODER: u64 = 0x02;
pub(crate) const STREAM_QPACK_DECODER: u64 = 0x03;
pub(crate) const STREAM_WEBTRANSPORT: u64 = 0x54;

/// Settings.
pub(crate) const QPACK_MAX_TABLE_CAPACITY: u64 = 0x01;
pub(crate) const QPACK_BLOCKED_STREAMS: u64 = 0x07;
pub(crate) const ENABLE_CONNECT_PROTOCOL: u64 = 0x08;
pub(crate) const H3_DATAGRAM: u64 = 0x33;
/// draft-02's.
pub(crate) const ENABLE_WEBTRANSPORT: u64 = 0x2b60_3742;
/// draft-07's.
pub(crate) const WEBTRANSPORT_MAX_SESSIONS: u64 = 0xc671_706a;

/// What a blaze endpoint advertises, in this order: what wtransport 0.7.2 sent, which Chrome's
/// draft-02 and draft-07 clients take.
/// Advertise only drafts whose stream and flow control rules we implement.
pub(crate) const OURS: [(u64, u64); 6] = [
    (QPACK_MAX_TABLE_CAPACITY, 0),
    (QPACK_BLOCKED_STREAMS, 0),
    (ENABLE_CONNECT_PROTOCOL, 1),
    (H3_DATAGRAM, 1),
    (ENABLE_WEBTRANSPORT, 1),
    (WEBTRANSPORT_MAX_SESSIONS, 1),
];

/// Capsules.
pub(crate) const CLOSE_WEBTRANSPORT_SESSION: u64 = 0x2843;
pub(crate) const DRAIN_WEBTRANSPORT_SESSION: u64 = 0x78ae;

/// HTTP/3's error codes (RFC 9114, 8.1; RFC 9204, 6; RFC 9297; the WebTransport draft).
pub(crate) mod code {
    pub(crate) const H3_NO_ERROR: u64 = 0x100;
    pub(crate) const H3_INTERNAL_ERROR: u64 = 0x102;
    pub(crate) const H3_STREAM_CREATION_ERROR: u64 = 0x103;
    pub(crate) const H3_CLOSED_CRITICAL_STREAM: u64 = 0x104;
    pub(crate) const H3_FRAME_UNEXPECTED: u64 = 0x105;
    pub(crate) const H3_FRAME_ERROR: u64 = 0x106;
    pub(crate) const H3_EXCESSIVE_LOAD: u64 = 0x107;
    pub(crate) const H3_ID_ERROR: u64 = 0x108;
    pub(crate) const H3_SETTINGS_ERROR: u64 = 0x109;
    pub(crate) const H3_MISSING_SETTINGS: u64 = 0x10a;
    /// The server did not start the request: asking it again is safe (RFC 9114, 4.1.1).
    pub(crate) const H3_REQUEST_REJECTED: u64 = 0x10b;
    /// The asker no longer wants the request or its answer.
    pub(crate) const H3_REQUEST_CANCELLED: u64 = 0x10c;
    pub(crate) const H3_MESSAGE_ERROR: u64 = 0x10e;
    pub(crate) const QPACK_DECOMPRESSION_FAILED: u64 = 0x200;
    pub(crate) const QPACK_ENCODER_STREAM_ERROR: u64 = 0x201;
    pub(crate) const QPACK_DECODER_STREAM_ERROR: u64 = 0x202;
    pub(crate) const H3_DATAGRAM_ERROR: u64 = 0x33;
    pub(crate) const WEBTRANSPORT_BUFFERED_STREAM_REJECTED: u64 = 0x3994_bd84;
    pub(crate) const WEBTRANSPORT_SESSION_GONE: u64 = 0x170d_7b68;
}

/// The first and last HTTP/3 codes WebTransport's 32-bit application codes map to.
const WT_FIRST: u64 = 0x52e4_a40f_a8db;
const WT_LAST: u64 = WT_FIRST + 0xffff_ffff + 0xffff_ffff / 0x1e;

/// A WebTransport application code as HTTP/3 carries it in RESET_STREAM and STOP_SENDING: the
/// draft's mapping, which skips HTTP/3's reserved (GREASE) codes.
pub(crate) fn wt_to_h3(code: u32) -> u64 {
    let n = u64::from(code);
    WT_FIRST.saturating_add(n).saturating_add(n.saturating_div(0x1e))
}

/// The WebTransport application code an HTTP/3 code carries, if it is one.
pub(crate) fn h3_to_wt(code: u64) -> Option<u32> {
    if !(WT_FIRST..=WT_LAST).contains(&code) || code.checked_sub(0x21)? % 0x1f == 0 {
        return None;
    }
    let shifted = code.checked_sub(WT_FIRST)?;
    u32::try_from(shifted.checked_sub(shifted.checked_div(0x1f)?)?).ok()
}

/// The most bytes of a frame the core holds to read it whole. A CONNECT's field section, a
/// SETTINGS frame and a capsule are each far under it; a peer's frame past it is
/// `H3_EXCESSIVE_LOAD`.
pub(crate) const MOST_FRAME: u64 = 64 << 10;

/// One frame at the start of a stream's buffered bytes.
#[derive(Debug)]
pub(crate) struct Frame<'a> {
    pub(crate) ty: u64,
    pub(crate) payload: &'a [u8],
    /// The bytes the frame took, header and payload.
    pub(crate) len: usize,
}

/// A framing failure with a connection close code determined by its cause.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FrameError {
    pub(crate) why: FrameWhy,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<FrameError>() == 24);

impl FrameError {
    pub(crate) fn code(self) -> u64 {
        match self.why {
            FrameWhy::Http2Frame { .. } => code::H3_FRAME_UNEXPECTED,
            FrameWhy::TooLong { .. } | FrameWhy::SettingsTooMany => code::H3_EXCESSIVE_LOAD,
            FrameWhy::SettingsCutInId | FrameWhy::SettingsCutInValue => code::H3_FRAME_ERROR,
            FrameWhy::InvalidFlag { .. }
            | FrameWhy::SettingsHttp2 { .. }
            | FrameWhy::SettingsRepeated { .. } => code::H3_SETTINGS_ERROR,
        }
    }
}

/// What about a frame broke HTTP/3 (RFC 9114, 7).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FrameWhy {
    Http2Frame { ty: u64 },
    InvalidFlag { id: u64, value: u64 },
    /// A frame's length is past [`MOST_FRAME`].
    TooLong { ty: u64, len: u64 },
    /// A SETTINGS frame ends inside an id.
    SettingsCutInId,
    /// A SETTINGS frame ends inside a value.
    SettingsCutInValue,
    /// A SETTINGS frame holds an id reserved as HTTP/2's (RFC 9114, 7.2.4.1).
    SettingsHttp2 { id: u64 },
    /// A SETTINGS frame holds an id twice (RFC 9114, 7.2.4).
    SettingsRepeated { id: u64 },
    /// A SETTINGS frame holds more than [`MOST_SETTINGS`] ids.
    SettingsTooMany,
}

impl fmt::Display for FrameWhy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            FrameWhy::Http2Frame { ty } => write!(f, "frame type {ty:#x} is reserved for HTTP/2"),
            FrameWhy::InvalidFlag { id, value } => {
                write!(f, "SETTINGS flag {id:#x} must be 0 or 1, got {value}")
            }
            FrameWhy::TooLong { ty, len } => write!(
                f,
                "a frame of type {ty:#x} is {len} bytes, past the {MOST_FRAME} this endpoint reads"
            ),
            FrameWhy::SettingsCutInId => f.write_str("a SETTINGS frame ends inside an id"),
            FrameWhy::SettingsCutInValue => f.write_str("a SETTINGS frame ends inside a value"),
            FrameWhy::SettingsHttp2 { id } => {
                write!(f, "SETTINGS holds {id:#x}, reserved as HTTP/2's (RFC 9114, 7.2.4.1)")
            }
            FrameWhy::SettingsRepeated { id } => write!(f, "SETTINGS holds {id:#x} twice"),
            FrameWhy::SettingsTooMany => {
                write!(f, "SETTINGS holds more than the {MOST_SETTINGS} ids this endpoint reads")
            }
        }
    }
}

impl fmt::Display for FrameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} (HTTP/3 error {:#x})", self.why, self.code())
    }
}

impl core::error::Error for FrameError {}

/// HTTP/2 frame types forbidden on HTTP/3 streams (RFC 9114, 7.2).
pub(crate) fn reserved(ty: u64) -> bool {
    matches!(ty, 0x02 | 0x06 | 0x08 | 0x09)
}

/// The frame at the start of `bytes`: `Ok(None)` while it is not all there.
pub(crate) fn next(bytes: &[u8]) -> Result<Option<Frame<'_>>, FrameError> {
    let Some((ty, a)) = varint::get(bytes) else { return Ok(None) };
    if reserved(ty) {
        return Err(FrameError { why: FrameWhy::Http2Frame { ty } });
    }
    read_payload(bytes, ty, a)
}

fn read_payload(bytes: &[u8], ty: u64, a: usize) -> Result<Option<Frame<'_>>, FrameError> {
    let Some((len, b)) = bytes.get(a..).and_then(varint::get) else { return Ok(None) };
    let too_long = FrameError { why: FrameWhy::TooLong { ty, len } };
    if len > MOST_FRAME {
        return Err(too_long);
    }
    let Ok(size) = usize::try_from(len) else { return Err(too_long) };
    let start = a.checked_add(b).ok_or(too_long)?;
    let end = start.checked_add(size).ok_or(too_long)?;
    let Some(payload) = bytes.get(start..end) else { return Ok(None) };
    Ok(Some(Frame { ty, payload, len: end }))
}

/// Appends a frame of `ty` around `payload`.
pub(crate) fn put(out: &mut Scratch<'_, u8>, ty: u64, payload: &[u8]) {
    varint::put(out, ty);
    varint::put(out, u64::try_from(payload.len()).unwrap_or(u64::MAX));
    out.extend_from_slice(payload);
}

/// Appends the SETTINGS frame of [`OURS`], its payload written in place (its length is known
/// before it is written, so nothing is staged).
pub(crate) fn put_settings(out: &mut Scratch<'_, u8>) {
    let len = OURS.iter().fold(0usize, |n, &(id, value)| {
        n.saturating_add(varint::len(id)).saturating_add(varint::len(value))
    });
    varint::put(out, SETTINGS);
    varint::put(out, u64::try_from(len).unwrap_or(u64::MAX));
    for (id, value) in OURS {
        varint::put(out, id);
        varint::put(out, value);
    }
}

/// A peer's SETTINGS, as far as the core reads them: unknown ids are ignored.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Settings {
    pub qpack_max_table_capacity: u64,
    pub qpack_blocked_streams: u64,
    pub enable_connect_protocol: bool,
    pub h3_datagram: bool,
    pub enable_webtransport: bool,
    pub webtransport_max_sessions: u64,
}

impl Settings {
    /// Whether a server with these settings takes WebTransport sessions: extended CONNECT,
    /// HTTP/3 datagrams, and draft-02's or draft-07's WebTransport setting.
    pub fn serves_webtransport(&self) -> Result<(), NotWebTransport> {
        if !self.enable_connect_protocol {
            return Err(NotWebTransport::NoConnectProtocol);
        }
        if !self.h3_datagram {
            return Err(NotWebTransport::NoH3Datagram);
        }
        if !self.enable_webtransport && self.webtransport_max_sessions == 0 {
            return Err(NotWebTransport::NoWebTransport);
        }
        Ok(())
    }
}

/// The setting a server's SETTINGS lack for it to take WebTransport sessions
/// ([`Settings::serves_webtransport`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NotWebTransport {
    /// SETTINGS_ENABLE_CONNECT_PROTOCOL is not 1: no extended CONNECT.
    NoConnectProtocol,
    /// SETTINGS_H3_DATAGRAM is not 1: no HTTP/3 datagrams.
    NoH3Datagram,
    /// Neither draft-02's SETTINGS_ENABLE_WEBTRANSPORT nor draft-07's
    /// SETTINGS_WEBTRANSPORT_MAX_SESSIONS is set.
    NoWebTransport,
}

impl fmt::Display for NotWebTransport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            NotWebTransport::NoConnectProtocol => "SETTINGS_ENABLE_CONNECT_PROTOCOL is not 1",
            NotWebTransport::NoH3Datagram => "SETTINGS_H3_DATAGRAM is not 1",
            NotWebTransport::NoWebTransport => {
                "neither SETTINGS_ENABLE_WEBTRANSPORT nor SETTINGS_WEBTRANSPORT_MAX_SESSIONS is set"
            }
        })
    }
}

impl core::error::Error for NotWebTransport {}

/// The most ids one SETTINGS frame may hold: the table a repeat is found in is this big and no
/// bigger (bounded-progress). A peer's SETTINGS hold the six above, GREASE and a few more; one
/// past this is `H3_EXCESSIVE_LOAD`.
pub(crate) const MOST_SETTINGS: usize = 64;

/// The settings in a SETTINGS frame's payload.
pub(crate) fn parse_settings(payload: &[u8]) -> Result<Settings, FrameError> {
    let mut settings = Settings::default();
    // The ids seen in this frame, to refuse a repeat.
    let mut seen = FixedVec::<u64, MOST_SETTINGS>::new();
    let mut rest = payload;
    while !rest.is_empty() {
        let cut_id = FrameError { why: FrameWhy::SettingsCutInId };
        let cut_value = FrameError { why: FrameWhy::SettingsCutInValue };
        let (id, a) = varint::get(rest).ok_or(cut_id)?;
        rest = rest.get(a..).ok_or(cut_id)?;
        let (value, b) = varint::get(rest).ok_or(cut_value)?;
        rest = rest.get(b..).ok_or(cut_value)?;
        if matches!(id, 0x00 | 0x02..=0x05) {
            return Err(FrameError { why: FrameWhy::SettingsHttp2 { id } });
        }
        if seen.contains(&id) {
            return Err(FrameError { why: FrameWhy::SettingsRepeated { id } });
        }
        if seen.push(id).is_err() {
            return Err(FrameError { why: FrameWhy::SettingsTooMany });
        }
        if matches!(id, ENABLE_CONNECT_PROTOCOL | H3_DATAGRAM | ENABLE_WEBTRANSPORT) && value > 1 {
            return Err(FrameError { why: FrameWhy::InvalidFlag { id, value } });
        }
        match id {
            QPACK_MAX_TABLE_CAPACITY => settings.qpack_max_table_capacity = value,
            QPACK_BLOCKED_STREAMS => settings.qpack_blocked_streams = value,
            ENABLE_CONNECT_PROTOCOL => settings.enable_connect_protocol = value == 1,
            H3_DATAGRAM => settings.h3_datagram = value == 1,
            ENABLE_WEBTRANSPORT => settings.enable_webtransport = value == 1,
            WEBTRANSPORT_MAX_SESSIONS => settings.webtransport_max_sessions = value,
            // Unknown and GREASE ids, and MAX_FIELD_SECTION_SIZE (the core's own bound is
            // MOST_FRAME): ignored, as RFC 9114 7.2.4 says.
            _ => {}
        }
    }
    Ok(settings)
}

/// One capsule at the start of a CONNECT stream's DATA bytes: its type and payload, and the
/// bytes it took; `None` while it is not all there.
pub(crate) fn next_capsule(bytes: &[u8]) -> Result<Option<(u64, &[u8], usize)>, FrameError> {
    let Some((ty, a)) = varint::get(bytes) else { return Ok(None) };
    Ok(read_payload(bytes, ty, a)?.map(|frame| (frame.ty, frame.payload, frame.len)))
}

/// The longest prefix within the byte limit, backing up at most three bytes.
pub(super) fn reason_prefix(reason: &str, limit: usize) -> &str {
    let mut end = reason.len().min(limit);
    while !reason.is_char_boundary(end) {
        end -= 1;
    }
    reason.get(..end).unwrap_or_default()
}

/// The UTF-8 prefix that fits a CLOSE_WEBTRANSPORT_SESSION reason.
pub(crate) fn close_reason(reason: &str) -> &str {
    reason_prefix(reason, 1024)
}

/// Appends the DATA frame of a CLOSE_WEBTRANSPORT_SESSION capsule with `code` and `reason` (at
/// most 1024 bytes, cut at a character boundary), the capsule written in place (its length is
/// known before it is written, so nothing is staged).
pub(crate) fn put_close(out: &mut Scratch<'_, u8>, code: u32, reason: &str) {
    let reason = close_reason(reason);
    let body = 4u64.saturating_add(u64::try_from(reason.len()).unwrap_or(u64::MAX));
    let capsule = body
        .saturating_add(u64::try_from(varint::len(CLOSE_WEBTRANSPORT_SESSION)).unwrap_or(u64::MAX))
        .saturating_add(u64::try_from(varint::len(body)).unwrap_or(u64::MAX));
    varint::put(out, DATA);
    varint::put(out, capsule);
    varint::put(out, CLOSE_WEBTRANSPORT_SESSION);
    varint::put(out, body);
    out.extend_from_slice(&code.to_be_bytes());
    out.extend_from_slice(reason.as_bytes());
}

#[cfg(test)]
mod tests {
    use blaze_own::{String, testing};

    use super::{
        CLOSE_WEBTRANSPORT_SESSION, DATA, ENABLE_CONNECT_PROTOCOL, ENABLE_WEBTRANSPORT, FrameError,
        FrameWhy, H3_DATAGRAM, MOST_FRAME, MOST_SETTINGS, SETTINGS, Scratch, Settings, WT_FIRST,
        WT_LAST, code, h3_to_wt, next, next_capsule, parse_settings, put_close, put_settings,
        varint, wt_to_h3,
    };
    use crate::{must_err, must_ok, must_some};

    #[test]
    fn webtransport_codes_map_both_ways_and_skip_grease() {
        assert_eq!(wt_to_h3(0), WT_FIRST);
        assert_eq!(wt_to_h3(0x1d), WT_FIRST + 0x1d);
        assert_eq!(wt_to_h3(0x1e), WT_FIRST + 0x1f, "one past 0x1d skips a GREASE code");
        assert_eq!(wt_to_h3(u32::MAX), WT_LAST);
        for code in [0, 1, 0x1d, 0x1e, 0x1f, 1000, 0xdead_beef, u32::MAX] {
            let h3 = wt_to_h3(code);
            assert_ne!((h3 - 0x21) % 0x1f, 0, "{code} maps onto a GREASE code");
            assert_eq!(h3_to_wt(h3), Some(code));
        }
        assert_eq!(h3_to_wt(code::H3_NO_ERROR), None);
        assert_eq!(h3_to_wt(WT_FIRST + 0x1e), None, "the GREASE code inside the range");
    }

    #[test]
    fn our_settings_parse_back_and_reserved_or_repeated_ids_are_refused() {
        let mut out = Scratch::new(testing::heap().shared());
        put_settings(&mut out);
        let out = out.as_slice();
        let frame = must_some(must_ok(next(out), "read frame"), "complete frame");
        assert_eq!((frame.ty, frame.len), (SETTINGS, out.len()));
        let settings = must_ok(parse_settings(frame.payload), "parse settings");
        assert_eq!(settings.serves_webtransport(), Ok(()));
        assert_eq!((settings.qpack_max_table_capacity, settings.webtransport_max_sessions), (0, 1));
        assert!(must_ok(next(&out[..out.len() - 1]), "partial frame").is_none(), "a cut frame waits for the rest");

        // A GREASE id (0x21 + 0x1f) is ignored.
        assert_eq!(must_ok(parse_settings(&[0x40, 0x40, 0x05]), "parse settings"), Settings::default());
        assert_eq!(must_err(parse_settings(&[0x02, 0x00]), "invalid settings").code(), code::H3_SETTINGS_ERROR);
        assert_eq!(
            must_err(parse_settings(&[0x33, 0x01, 0x33, 0x01]), "invalid settings").code(),
            code::H3_SETTINGS_ERROR
        );
        assert_eq!(must_err(parse_settings(&[0x33]), "invalid settings").code(), code::H3_FRAME_ERROR);
    }

    #[test]
    fn settings_past_the_table_are_excessive_load() {
        let mut payload = Scratch::new(testing::heap().shared());
        let most = must_ok(u64::try_from(MOST_SETTINGS), "settings limit fits u64");
        for n in 0..most {
            varint::put(&mut payload, 0x100 + n);
            varint::put(&mut payload, 0);
        }
        assert_eq!(parse_settings(payload.as_slice()), Ok(Settings::default()), "a full table still reads");
        varint::put(&mut payload, 0x100 + most);
        varint::put(&mut payload, 0);
        let error = must_err(parse_settings(payload.as_slice()), "overfull settings table");
        assert_eq!(error, FrameError { why: FrameWhy::SettingsTooMany });
        assert_eq!(error.code(), code::H3_EXCESSIVE_LOAD);
    }

    #[test]
    fn a_close_capsule_reads_back() {
        let alloc = testing::heap().shared();
        let mut out = Scratch::new(alloc);
        put_close(&mut out, 1, "bad_token");
        let frame = must_some(must_ok(next(out.as_slice()), "read frame"), "complete frame");
        assert_eq!(frame.ty, DATA);
        let (ty, payload, len) = must_some(must_ok(next_capsule(frame.payload), "read capsule"), "complete capsule");
        assert_eq!((ty, len), (CLOSE_WEBTRANSPORT_SESSION, frame.payload.len()));
        assert_eq!(&payload[..4], &1u32.to_be_bytes());
        assert_eq!(&payload[4..], b"bad_token");
        let mut reason = String::with_capacity_in(1200, alloc);
        for _ in 0..600 {
            reason.push_str("é");
        }
        let mut long = Scratch::new(alloc);
        put_close(&mut long, 0, &reason);
        let frame = must_some(must_ok(next(long.as_slice()), "read frame"), "complete frame");
        let (_, payload, _) = must_some(must_ok(next_capsule(frame.payload), "read capsule"), "complete capsule");
        assert_eq!(
            payload.len(),
            4 + 1024,
            "the reason is cut to 1024 bytes at a character boundary"
        );
    }

    #[test]
    fn flags_are_boolean_and_capsules_have_their_own_type_space() {
        for id in [H3_DATAGRAM, ENABLE_CONNECT_PROTOCOL, ENABLE_WEBTRANSPORT] {
            let mut payload = Scratch::new(testing::heap().shared());
            varint::put(&mut payload, id);
            varint::put(&mut payload, 2);
            assert_eq!(must_err(parse_settings(payload.as_slice()), "invalid settings").code(), code::H3_SETTINGS_ERROR);
        }
        for ty in [2u8, 6, 8, 9] {
            assert_eq!(must_err(next(&[ty, 0]), "invalid frame").code(), code::H3_FRAME_UNEXPECTED);
            assert_eq!(must_some(must_ok(next_capsule(&[ty, 0]), "read capsule"), "complete capsule").0, u64::from(ty));
        }
    }

    #[test]
    fn an_oversized_frame_is_excessive_load() {
        let mut out = Scratch::new(testing::heap().shared());
        varint::put(&mut out, DATA);
        varint::put(&mut out, MOST_FRAME + 1);
        assert_eq!(must_err(next(out.as_slice()), "invalid frame").code(), code::H3_EXCESSIVE_LOAD);
        assert_eq!(must_err(next_capsule(out.as_slice()), "oversized capsule").code(), code::H3_EXCESSIVE_LOAD);
    }
}
