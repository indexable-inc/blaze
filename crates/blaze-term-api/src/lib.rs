//! Pure `#![no_std]`, zero-unsafe, sans-IO terminal symbol and entity registry protocol.
//!
//! Owners and errors returned by the protocol are linear. Consume them with
//! `DropWith::drop_with` using the same allocator that produced them. The registry
//! retains its own allocator and releases its records on drop.
//!
//! Provides:
//! - Content-addressable / PUA-mapped custom symbols (`Svg`, `FontGlyph`, `Png`, `Text`)
//! - Entity metadata bindings (`File` by `(dev, ino)`, `Host`, `Repo`, `Branch`, `Process`, `Custom`)
//! - JSON-RPC request dispatcher (`TermRegistry::apply_json`)
//! - OSC 7770 escape-sequence handler (`TermRegistry::apply_osc_7770`) supporting both JSON and
//!   compact `;`-separated `k=v` syntax
//! - Deterministic canonical snapshot encoding and decoding (`encode_snapshot` / `decode_snapshot`)

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use core::fmt;

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, replace_linear};

/// The writer borrows the capability only for the duration of formatting.
fn formatted(args: fmt::Arguments<'_>) -> String using alloc: Alloc<'_> {
    struct Sink<'s, 'a>(&'s mut String, Alloc<'a>);
    impl fmt::Write for Sink<'_, '_> {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            with alloc = self.1 { self.0.push_str(text) }
            Ok(())
        }
    }
    let mut out = LinearGuard::new(String::new(), |s| s.drop_with(alloc));
    if fmt::write(&mut Sink(&mut out, alloc), args).is_err() {
        return String::from_str("terminal API diagnostic formatting failed");
    }
    LinearGuard::dismiss(out)
}

mod protocol;
mod registry;

#[cfg(test)]
mod tests;

pub use registry::TermRegistry;

/// Protocol version advertised in `ping`, `info`, and persistent snapshots.
pub const PROTOCOL_VERSION: u32 = 1;
/// Inclusive start of the Private Use Area range reserved for registered symbols.
pub const PUA_START: u32 = 0xE100;
/// Inclusive end of the Private Use Area range reserved for registered symbols.
pub const PUA_END: u32 = 0xEFFF;
/// Maximum number of simultaneously registered symbols.
pub const MAX_SYMBOLS: usize = 2048;
/// Maximum number of simultaneously bound entities.
pub const MAX_ENTITIES: usize = 8192;
/// Maximum byte length of any inbound JSON-RPC, OSC 7770, or snapshot payload.
pub const MAX_MESSAGE_BYTES: usize = 4 * 1024 * 1024;
/// OSC sequence numeric identifier (`ESC ] 7770 ; <payload> ESC \`).
pub const OSC_CODE: u32 = 7770;
/// Maximum byte length of a symbol slug name.
pub const MAX_SYMBOL_NAME_BYTES: usize = 96;

// Limit eager allocation only. Larger attribute sets can still grow as needed.
const ATTR_RESERVE_LIMIT: usize = 4096;

/// Category of an entity tracked by the terminal registry.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum EntityKind {
    File,
    Host,
    Repo,
    Branch,
    Process,
    Custom,
}

impl EntityKind {
    /// Canonical lowercase wire name for this kind.
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::File => "file",
            Self::Host => "host",
            Self::Repo => "repo",
            Self::Branch => "branch",
            Self::Process => "process",
            Self::Custom => "custom",
        }
    }

    /// Parse from canonical wire name.
    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "file" => Some(Self::File),
            "host" => Some(Self::Host),
            "repo" => Some(Self::Repo),
            "branch" => Some(Self::Branch),
            "process" => Some(Self::Process),
            "custom" => Some(Self::Custom),
            _ => None,
        }
    }
}

impl fmt::Display for EntityKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Stable identifier of a terminal entity.
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub struct EntityId {
    pub kind: EntityKind,
    pub id: String,
}

impl EntityId {
    /// Construct an entity id from a kind and identifier string.
    pub fn new(kind: EntityKind, id: &str) -> Self using alloc: Alloc<'_> {
        Self { kind, id: String::from_str(id) }
    }

    /// Construct a `File` entity id formatted canonically as `"{dev}:{ino}"`.
    pub fn file(dev: u64, ino: u64) -> Self using alloc: Alloc<'_> {
        let mut buf = [0u8; 48];
        let id = match format_u64_pair(dev, ino, &mut buf) {
            Some(key) => String::from_str(key),
            None => formatted(format_args!("{dev}:{ino}")),
        };
        Self { kind: EntityKind::File, id }
    }

    /// Parse `(dev, ino)` if this is a `File` entity formatted as `"{dev}:{ino}"`.
    pub fn parse_file_dev_ino(&self) -> Option<(u64, u64)> {
        if self.kind != EntityKind::File {
            return None;
        }
        let (dev_s, ino_s) = self.id.as_str().split_once(':')?;
        let dev = parse_strict_u64(dev_s)?;
        let ino = parse_strict_u64(ino_s)?;
        Some((dev, ino))
    }

    /// Parse a compact `"<kind>:<id>"` string (e.g. `"file:16777234:9812345"`, `"host:hydra"`).
    pub fn parse_compact(s: &str) -> Result<Option<Self>, AllocFailure> using alloc: Alloc<'_> {
        let Some((kind_s, rest)) = s.split_once(':') else { return Ok(None) };
        if rest.is_empty() {
            return Ok(None);
        }
        let Some(kind) = EntityKind::from_str(kind_s) else { return Ok(None) };
        Ok(Some(Self { kind, id: String::try_from_str(rest)? }))
    }

    /// Deep-clone this entity id into `alloc`.
    pub fn try_clone_in(&self) -> Result<EntityId, AllocFailure> using alloc: Alloc<'_> {
        Ok(EntityId { kind: self.kind, id: String::try_from_str(self.id.as_str())? })
    }
}

/// Visual representation source for a registered symbol.
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub enum SymbolSource {
    Svg {
        markup: String,
        monochrome: bool,
    },
    FontGlyph {
        font_name: Option<String>,
        font_data_b64: Option<String>,
        codepoint: u32,
        tint: Option<[u8; 4]>,
    },
    Png {
        data_b64: String,
    },
    Text {
        text: String,
    },
}

fn optional_text(text: Option<&str>) -> Result<Option<String>, AllocFailure> using alloc: Alloc<'_> {
    match text {
        Some(s) => Ok(Some(String::try_from_str(s)?)),
        None => Ok(None),
    }
}

impl SymbolSource {
    fn try_font(
        name: Option<&str>,
        data: Option<&str>,
        codepoint: u32,
        tint: Option<[u8; 4]>,
    ) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        let mut result = LinearGuard::new(
            Self::FontGlyph { font_name: None, font_data_b64: None, codepoint, tint },
            |source| source.drop_with(alloc),
        );
        if let Self::FontGlyph { font_name, font_data_b64, .. } = &mut *result {
            replace_linear(font_name, optional_text(name)?).drop_with(alloc);
            replace_linear(font_data_b64, optional_text(data)?).drop_with(alloc);
        }
        Ok(LinearGuard::dismiss(result))
    }

    /// Canonical lowercase wire kind name (`"svg"`, `"font_glyph"`, `"png"`, `"text"`).
    pub const fn kind_str(&self) -> &'static str {
        match self {
            Self::Svg { .. } => "svg",
            Self::FontGlyph { .. } => "font_glyph",
            Self::Png { .. } => "png",
            Self::Text { .. } => "text",
        }
    }

    /// Deep-clone this symbol source into `alloc`.
    pub fn try_clone_in(&self) -> Result<SymbolSource, AllocFailure> using alloc: Alloc<'_> {
        Ok(match self {
            Self::Svg { markup, monochrome } => SymbolSource::Svg {
                markup: String::try_from_str(markup.as_str())?,
                monochrome: *monochrome,
            },
            Self::FontGlyph { font_name, font_data_b64, codepoint, tint } => {
                Self::try_font(font_name.as_deref(), font_data_b64.as_deref(), *codepoint, *tint)?
            }
            Self::Png { data_b64 } => {
                SymbolSource::Png { data_b64: String::try_from_str(data_b64.as_str())? }
            }
            Self::Text { text } => {
                SymbolSource::Text { text: String::try_from_str(text.as_str())? }
            }
        })
    }
}

/// Registered symbol mapped to a Private Use Area codepoint.
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub struct SymbolRecord {
    pub name: String,
    pub codepoint: u32,
    pub width_cells: u8,
    pub source: SymbolSource,
    pub revision: u64,
}

impl SymbolRecord {
    /// Deep-clone this symbol record into `alloc`.
    pub fn try_clone_in(&self) -> Result<SymbolRecord, AllocFailure> using alloc: Alloc<'_> {
        let name = LinearGuard::new(String::try_from_str(self.name.as_str())?, |s| s.drop_with(alloc));
        let source = self.source.try_clone_in()?;
        Ok(SymbolRecord {
            name: LinearGuard::dismiss(name),
            codepoint: self.codepoint,
            width_cells: self.width_cells,
            source,
            revision: self.revision,
        })
    }

    /// Return the assigned PUA codepoint as a `char`.
    pub fn codepoint_char(&self) -> Option<char> {
        char::from_u32(self.codepoint)
    }
}

/// Metadata bound to a specific [`EntityId`].
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub struct EntityMeta {
    pub id: EntityId,
    pub symbol: Option<String>,
    pub display_name: Option<String>,
    pub color: Option<[u8; 4]>,
    pub badge: Option<String>,
    pub hint_path: Option<String>,
    pub attrs: Vec<(String, String)>,
    pub revision: u64,
}

impl EntityMeta {
    /// Create an empty metadata record for `id` with no optional fields set.
    pub fn new(#[blaze::consumes] id: EntityId) -> Self {
        Self {
            id,
            symbol: None,
            display_name: None,
            color: None,
            badge: None,
            hint_path: None,
            attrs: Vec::new(),
            revision: 0,
        }
    }

    /// Deep-clone this entity metadata into `alloc`.
    pub fn try_clone_in(&self) -> Result<EntityMeta, AllocFailure> using alloc: Alloc<'_> {
        let mut copy = LinearGuard::new(Self::new(self.id.try_clone_in()?), |m| m.drop_with(alloc));
        copy.attrs.try_reserve_exact(self.attrs.len())?;
        for (k, v) in self.attrs.iter() {
            let key = LinearGuard::new(String::try_from_str(k.as_str())?, |s| s.drop_with(alloc));
            let value = String::try_from_str(v.as_str())?;
            copy.attrs.push((LinearGuard::dismiss(key), value));
        }
        replace_linear(&mut copy.symbol, optional_text(self.symbol.as_deref())?).drop_with(alloc);
        replace_linear(&mut copy.display_name, optional_text(self.display_name.as_deref())?).drop_with(alloc);
        replace_linear(&mut copy.badge, optional_text(self.badge.as_deref())?).drop_with(alloc);
        replace_linear(&mut copy.hint_path, optional_text(self.hint_path.as_deref())?).drop_with(alloc);
        copy.color = self.color;
        copy.revision = self.revision;
        Ok(LinearGuard::dismiss(copy))
    }
}

/// Host server metadata injected into sans-IO RPC calls (used by `"info"`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServerMeta<'a> {
    pub pid: u32,
    pub socket_path: &'a str,
}

/// Result of handling an inbound OSC 7770 payload.
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub struct OscOutcome {
    pub mutated: bool,
    pub reply_osc: Option<String>,
    pub response_json: String,
}

/// Typed protocol and registry errors.
#[derive(PartialEq, Eq)]
#[blaze::linear]
pub enum ApiError {
    Allocation(AllocFailure),
    TooLarge { len: usize, max: usize },
    InvalidJson(String),
    InvalidField { field: &'static str, reason: String },
    UnknownOp(String),
    CapacityExceeded { kind: &'static str, max: usize },
    CodepointOutOfRange { codepoint: u32 },
    CodepointInUse { codepoint: u32, owner: String },
    NotFound { kind: &'static str, key: String },
    InvalidBase64 { field: &'static str, reason: String },
}

impl ApiError {
    /// Machine-readable snake_case error code returned in JSON error responses.
    pub const fn code(&self) -> &'static str {
        match self {
            Self::Allocation(_) => "allocation_failed",
            Self::TooLarge { .. } => "too_large",
            Self::InvalidJson(_) => "invalid_json",
            Self::InvalidField { .. } => "invalid_field",
            Self::UnknownOp(_) => "unknown_op",
            Self::CapacityExceeded { .. } => "capacity_exceeded",
            Self::CodepointOutOfRange { .. } => "codepoint_out_of_range",
            Self::CodepointInUse { .. } => "codepoint_in_use",
            Self::NotFound { .. } => "not_found",
            Self::InvalidBase64 { .. } => "invalid_base64",
        }
    }
}

impl fmt::Display for ApiError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Allocation(error) => fmt::Display::fmt(error, f),
            Self::TooLarge { len, max } => {
                write!(f, "message is {len} bytes, exceeding maximum of {max} bytes")
            }
            Self::InvalidJson(msg) => write!(f, "invalid JSON: {}", msg.as_str()),
            Self::InvalidField { field, reason } => write!(f, "invalid field `{field}`: {}", reason.as_str()),
            Self::UnknownOp(op) => write!(f, "unknown operation `{}`", op.as_str()),
            Self::CapacityExceeded { kind, max } => {
                write!(f, "{kind} capacity exceeded (maximum {max})")
            }
            Self::CodepointOutOfRange { codepoint } => {
                write!(
                    f,
                    "codepoint U+{codepoint:04X} is outside PUA range U+{PUA_START:04X}..=U+{PUA_END:04X}"
                )
            }
            Self::CodepointInUse { codepoint, owner } => {
                write!(f, "codepoint U+{codepoint:04X} is already assigned to symbol `{}`", owner.as_str())
            }
            Self::NotFound { kind, key } => write!(f, "{kind} `{}` not found", key.as_str()),
            Self::InvalidBase64 { field, reason } => {
                write!(f, "invalid base64 in field `{field}`: {}", reason.as_str())
            }
        }
    }
}

impl core::error::Error for ApiError {}

impl fmt::Debug for ApiError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl fmt::Debug for EntityId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EntityId").field("kind", &self.kind).field("id", &self.id.as_str()).finish()
    }
}

impl fmt::Debug for SymbolSource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct(self.kind_str()).finish_non_exhaustive()
    }
}

impl fmt::Debug for SymbolRecord {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SymbolRecord")
            .field("name", &self.name.as_str())
            .field("codepoint", &self.codepoint)
            .field("width_cells", &self.width_cells)
            .field("source", &self.source)
            .field("revision", &self.revision)
            .finish()
    }
}

impl fmt::Debug for EntityMeta {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EntityMeta")
            .field("id", &self.id)
            .field("symbol", &self.symbol.as_deref())
            .field("display_name", &self.display_name.as_deref())
            .field("revision", &self.revision)
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for OscOutcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OscOutcome")
            .field("mutated", &self.mutated)
            .field("reply_osc", &self.reply_osc.as_deref())
            .field("response_json", &self.response_json.as_str())
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for EntityId {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { id, kind: _ } = self;
        id.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for SymbolSource {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            Self::Svg { markup, .. } => markup.drop_with(alloc),
            Self::FontGlyph { font_name, font_data_b64, .. } => {
                font_name.drop_with(alloc);
                font_data_b64.drop_with(alloc);
            }
            Self::Png { data_b64 } => data_b64.drop_with(alloc),
            Self::Text { text } => text.drop_with(alloc),
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for SymbolRecord {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { name, source, .. } = self;
        name.drop_with(alloc);
        source.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for EntityMeta {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { id, symbol, display_name, badge, hint_path, attrs, .. } = self;
        id.drop_with(alloc);
        symbol.drop_with(alloc);
        display_name.drop_with(alloc);
        badge.drop_with(alloc);
        hint_path.drop_with(alloc);
        attrs.drop_with_alloc_elems(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for OscOutcome {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { reply_osc, response_json, .. } = self;
        reply_osc.drop_with(alloc);
        response_json.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for ApiError {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            Self::Allocation(_) | Self::TooLarge { .. } | Self::CapacityExceeded { .. } | Self::CodepointOutOfRange { .. } => {}
            Self::InvalidJson(text) | Self::UnknownOp(text) => text.drop_with(alloc),
            Self::InvalidField { reason, .. } | Self::InvalidBase64 { reason, .. } => reason.drop_with(alloc),
            Self::CodepointInUse { owner, .. } => owner.drop_with(alloc),
            Self::NotFound { key, .. } => key.drop_with(alloc),
        }
    }
}

/// Parse `"#rrggbb"` (alpha = `0xFF`) or `"#rrggbbaa"` into RGBA bytes.
pub fn parse_hex_color(s: &str) -> Option<[u8; 4]> {
    let hex = s.strip_prefix('#')?;
    let bytes = hex.as_bytes();
    match bytes.len() {
        6 => {
            let [r, g, b] = blaze_hex::decode_array::<3>(bytes).ok()?;
            Some([r, g, b, 0xFF])
        }
        8 => blaze_hex::decode_array::<4>(bytes).ok(),
        _ => None,
    }
}

/// Format RGBA bytes as `"#rrggbb"` (when alpha is `0xFF`) or `"#rrggbbaa"` (otherwise).
pub fn format_hex_color(rgba: [u8; 4]) -> String using alloc: Alloc<'_> {
    let mut out = String::with_capacity(9);
    out.push('#');
    let [r, g, b, alpha] = rgba;
    if alpha == 0xff {
        out.push_str(blaze_hex::encode_array_str(&[r, g, b], &mut [0; 6]));
    } else {
        out.push_str(blaze_hex::encode_array_str(&rgba, &mut [0; 8]));
    }
    out
}

/// Wrap a JSON payload in an OSC 7770 ST-terminated escape sequence: `\x1b]7770;<json>\x1b\\`.
pub fn encode_osc_7770_json(json: &str) -> Result<String, AllocFailure> using alloc: Alloc<'_> {
    let out = String::try_with_capacity(json.len().saturating_add(12).min(MAX_MESSAGE_BYTES))?;
    let mut out = LinearGuard::new(out, |s| s.drop_with(alloc));
    out.try_push_str("\x1b]7770;")?;
    // Keep the body ASCII so even a byte-oriented terminal cannot see a
    // UTF-8 continuation byte as an 8-bit ST. JSON escapes use UTF-16 units.
    for unit in json.encode_utf16() {
        match unit {
            9 | 10 | 13 => out.try_push(' ')?, // JSON whitespace outside strings
            32..=126 => {
                let [ascii, _] = unit.to_le_bytes();
                out.try_push(char::from(ascii))?;
            }
            _ => {
                out.try_push_str("\\u")?;
                for digit in blaze_hex::encode_u16(unit) {
                    out.try_push(char::from(digit))?;
                }
            }
        }
    }
    out.try_push_str("\x1b\\")?;
    Ok(LinearGuard::dismiss(out))
}

pub(crate) fn parse_strict_u64(s: &str) -> Option<u64> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    s.parse::<u64>().ok()
}

pub(crate) fn parse_codepoint_str(s: &str) -> Option<u32> {
    let trimmed = s.trim();
    if let Some(hex) = trimmed
        .strip_prefix("U+")
        .or_else(|| trimmed.strip_prefix("u+"))
        .or_else(|| trimmed.strip_prefix("0x"))
        .or_else(|| trimmed.strip_prefix("0X"))
    {
        if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return None;
        }
        return u32::from_str_radix(hex, 16).ok();
    }
    if trimmed.is_empty() || !trimmed.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    trimmed.parse::<u32>().ok()
}

pub(crate) fn is_valid_symbol_name(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= MAX_SYMBOL_NAME_BYTES
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b':' | b'-'))
}

pub(crate) fn format_u64_pair<'b>(a: u64, b: u64, buf: &'b mut [u8; 48]) -> Option<&'b str> {
    // Two u64s need at most 20 decimal digits each, plus the separator.
    let mut slots = buf.iter_mut().rev();
    for (i, mut n) in [b, a].into_iter().enumerate() {
        if i != 0 {
            *slots.next()? = b':';
        }
        loop {
            *slots.next()? = b'0'.checked_add(u8::try_from(n % 10).ok()?)?;
            n /= 10;
            if n == 0 {
                break;
            }
        }
    }
    let start = slots.len();
    core::str::from_utf8(buf.get(start..)?).ok()
}
