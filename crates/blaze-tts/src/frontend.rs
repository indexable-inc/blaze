//! Deterministic `#![no_std]` Text Normalizer, English G2P, and Prosody Planner.
//!
//! Pipeline:
//! 1. [`normalize_text`]: expands integers (`"2040"` -> `"two thousand forty"`), decimals
//!    (`"26.3"` -> `"twenty six point three"`), attached number+unit tokens (`"24kHz"` ->
//!    `"twenty four kilohertz"`), and common tech/audio abbreviations (`"API"`, `"GPU"`, `"CPU"`,
//!    `"TTS"`, `"ms"`, `"kHz"`, `"Hz"`, `"WAV"`, `"PCM"`, `"VRAM"`, `"SIMD"`, `"LIR"`), while
//!    preserving clause punctuation (`,`, `;`, `:`, `.`, `?`, `!`).
//! 2. [`word_to_phonemes`]: curated `#![no_std]` English lexicon + deterministic rule-based G2P
//!    mapping every word to ARPAbet [`Phoneme`]s with [`Stress`] markers.
//! 3. [`plan_utterance`]: assigns `10 ms` duration frames (`240` samples @ `24,000 Hz`) and
//!    generates natural `F0` intonation contours (declination, stress peaks, statement fall,
//!    question rise, exclamation peak).

use core::alloc::Allocator;

use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedString, UnmanagedVec};

use crate::{
    TtsError,
    num::{f32_clamp, f32_to_u32_floor, u32_to_f32, u32_to_usize, usize_to_f32, usize_to_u32},
};

/// Native TTS output sample rate (`24,000 Hz`).
pub const SAMPLE_RATE_HZ: u32 = 24_000;

/// Frame hop size in milliseconds (`10 ms`).
pub const FRAME_HOP_MS: u32 = 10;

/// Samples per `10 ms` prosody frame at `24,000 Hz` (`240` samples).
pub const FRAME_HOP_SAMPLES: usize = 240;

/// Maximum UTF-8 input length accepted by the frontend (Rule 18 `bounded-progress`).
pub const MAX_INPUT_BYTES: usize = 32_768;

/// Maximum normalized text length in bytes.
pub const MAX_NORMALIZED_BYTES: usize = 131_072;

/// Maximum planned phonemes per utterance.
pub const MAX_PLANNED_PHONEMES: usize = 32_768;

/// Maximum prosody frames per utterance (~10 minutes at 10 ms/frame).
pub const MAX_PROSODY_FRAMES: usize = 60_000;

/// English ARPAbet phoneme inventory covering vowels, diphthongs, nasals, liquids, glides,
/// plosives, fricatives, affricates, and silence.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum Phoneme {
    /// Silence / pause.
    Sil = 0,
    // Monophthong vowels
    /// `/ɑ/` as in "father"
    AA = 1,
    /// `/æ/` as in "cat"
    AE = 2,
    /// `/ʌ/` as in "but" / schwa
    AH = 3,
    /// `/ɔ/` as in "law"
    AO = 4,
    /// `/ɛ/` as in "bed"
    EH = 5,
    /// `/ɝ/` as in "bird"
    ER = 6,
    /// `/ɪ/` as in "bit"
    IH = 7,
    /// `/i/` as in "beet"
    IY = 8,
    /// `/ʊ/` as in "book"
    UH = 9,
    /// `/u/` as in "boot"
    UW = 10,
    // Diphthongs
    /// `/aɪ/` as in "bite"
    AY = 11,
    /// `/aʊ/` as in "bout"
    AW = 12,
    /// `/eɪ/` as in "bait"
    EY = 13,
    /// `/oʊ/` as in "boat"
    OW = 14,
    /// `/ɔɪ/` as in "boy"
    OY = 15,
    // Nasals
    M = 16,
    N = 17,
    NG = 18,
    // Liquids & Glides
    L = 19,
    R = 20,
    W = 21,
    Y = 22,
    HH = 23,
    // Voiced Fricatives & Affricate
    V = 24,
    DH = 25,
    Z = 26,
    ZH = 27,
    JH = 28,
    // Unvoiced Fricatives & Affricate
    F = 29,
    TH = 30,
    S = 31,
    SH = 32,
    CH = 33,
    // Voiced Plosives
    B = 34,
    D = 35,
    G = 36,
    // Unvoiced Plosives
    P = 37,
    T = 38,
    K = 39,
}

impl Phoneme {
    /// Returns `true` for monophthong and diphthong vowels.
    #[inline]
    pub const fn is_vowel(self) -> bool {
        matches!(
            self,
            Self::AA
                | Self::AE
                | Self::AH
                | Self::AO
                | Self::EH
                | Self::ER
                | Self::IH
                | Self::IY
                | Self::UH
                | Self::UW
                | Self::AY
                | Self::AW
                | Self::EY
                | Self::OW
                | Self::OY
        )
    }

    /// Returns `true` for voiced or unvoiced stop/plosive consonants.
    #[inline]
    pub const fn is_plosive(self) -> bool {
        matches!(self, Self::B | Self::D | Self::G | Self::P | Self::T | Self::K)
    }

    /// Returns `true` for voiced phonemes (vowels, nasals, liquids, glides, voiced obstruents).
    #[inline]
    pub const fn is_voiced(self) -> bool {
        !matches!(
            self,
            Self::Sil
                | Self::HH
                | Self::F
                | Self::TH
                | Self::S
                | Self::SH
                | Self::CH
                | Self::P
                | Self::T
                | Self::K
        )
    }

    /// Intrinsic phoneme duration in `10 ms` frames at `1.0x` normal speaking rate.
    #[inline]
    pub const fn base_frames(self) -> u16 {
        match self {
            Self::Sil => 10,
            // Long/diphthong vowels
            Self::AY | Self::AW | Self::EY | Self::OW | Self::OY => 14,
            Self::AA | Self::AE | Self::AO | Self::IY | Self::UW | Self::ER => 11,
            // Short vowels
            Self::AH | Self::EH | Self::IH | Self::UH => 8,
            // Nasals & liquids
            Self::M | Self::N | Self::NG | Self::L | Self::R => 7,
            Self::W | Self::Y | Self::HH => 6,
            // Fricatives & affricates
            Self::S | Self::SH | Self::F | Self::TH | Self::CH | Self::JH => 9,
            Self::V | Self::DH | Self::Z | Self::ZH => 7,
            // Plosives
            Self::P | Self::T | Self::K => 7,
            Self::B | Self::D | Self::G => 6,
        }
    }

    /// Short ARPAbet symbol string.
    #[inline]
    pub const fn symbol(self) -> &'static str {
        match self {
            Self::Sil => "SIL",
            Self::AA => "AA",
            Self::AE => "AE",
            Self::AH => "AH",
            Self::AO => "AO",
            Self::EH => "EH",
            Self::ER => "ER",
            Self::IH => "IH",
            Self::IY => "IY",
            Self::UH => "UH",
            Self::UW => "UW",
            Self::AY => "AY",
            Self::AW => "AW",
            Self::EY => "EY",
            Self::OW => "OW",
            Self::OY => "OY",
            Self::M => "M",
            Self::N => "N",
            Self::NG => "NG",
            Self::L => "L",
            Self::R => "R",
            Self::W => "W",
            Self::Y => "Y",
            Self::HH => "HH",
            Self::V => "V",
            Self::DH => "DH",
            Self::Z => "Z",
            Self::ZH => "ZH",
            Self::JH => "JH",
            Self::F => "F",
            Self::TH => "TH",
            Self::S => "S",
            Self::SH => "SH",
            Self::CH => "CH",
            Self::B => "B",
            Self::D => "D",
            Self::G => "G",
            Self::P => "P",
            Self::T => "T",
            Self::K => "K",
        }
    }
}

/// Lexical stress level attached to a planned phoneme.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum Stress {
    None = 0,
    Primary = 1,
    Secondary = 2,
}

/// Clause-final punctuation contour shaping the `F0` pitch target.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum BoundaryTone {
    /// Continuation pause (`,`, `;`, `:`).
    Continuation = 0,
    /// Declarative statement fall (`.`).
    StatementFall = 1,
    /// Interrogative rise (`?`).
    QuestionRise = 2,
    /// Exclamatory emphasis peak + crisp drop (`!`).
    ExclamationPeak = 3,
}

/// Pause category derived from punctuation.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum PauseKind {
    WordGap = 0,
    Comma = 1,
    Clause = 2,
    Period = 3,
    Question = 4,
    Exclamation = 5,
}

impl PauseKind {
    /// Pause duration in `10 ms` frames.
    #[inline]
    pub const fn frames(self) -> u16 {
        match self {
            Self::WordGap => 3,
            Self::Comma => 14,
            Self::Clause => 18,
            Self::Period => 30,
            Self::Question => 32,
            Self::Exclamation => 28,
        }
    }

    /// Boundary tone associated with this punctuation pause.
    #[inline]
    pub const fn tone(self) -> BoundaryTone {
        match self {
            Self::WordGap | Self::Comma | Self::Clause => BoundaryTone::Continuation,
            Self::Period => BoundaryTone::StatementFall,
            Self::Question => BoundaryTone::QuestionRise,
            Self::Exclamation => BoundaryTone::ExclamationPeak,
        }
    }
}

/// A phoneme scheduled with stress, frame duration, and phrase intonation target.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct PlannedPhoneme {
    pub phoneme: Phoneme,
    pub stress: Stress,
    /// Duration in `10 ms` frames.
    pub duration_frames: u16,
    /// Target fundamental frequency at phoneme midpoint (Hz; `0.0` for unvoiced/silence).
    pub target_f0_hz: f32,
    /// Relative acoustic energy gain (`0.0..=1.25`).
    pub energy: f32,
    /// Phrase boundary tone active for the enclosing clause.
    pub tone: BoundaryTone,
}

/// Per-`10 ms`-frame control vector consumed by both the Klatt synthesizer and the GPU vocoder.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct ProsodyFrame {
    pub phoneme: Phoneme,
    pub next_phoneme: Phoneme,
    /// Progress within the current phoneme (`0.0..=1.0`).
    pub progress: f32,
    /// Smooth coarticulation blend weight toward `next_phoneme` (`0.0..=0.5`).
    pub coart_blend: f32,
    /// Instantaneous pitch frequency in Hz (`0.0` when unvoiced).
    pub f0_hz: f32,
    /// Instantaneous frame energy (`0.0..=1.25`).
    pub energy: f32,
    pub stress: Stress,
    pub tone: BoundaryTone,
}

/// Named options for [`plan_utterance`] (`#[blaze::args]`, Rule 83).
#[blaze::args]
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct ProsodyOpts {
    /// Speaker baseline fundamental frequency in Hz (typical male ~115 Hz, neutral ~130 Hz, female ~205 Hz).
    pub base_f0_hz: f32 = 130.0,
    /// Pitch variation range as a multiplier of `base_f0_hz` (`0.15..=0.55`).
    pub pitch_range: f32 = 0.30,
    /// Speaking rate multiplier (`0.5..=2.0`, where `1.0` is natural speed).
    pub speech_rate: f32 = 1.0,
}

/// Zero-stored-allocator utterance plan produced by [`plan_utterance`].
///
/// Must be explicitly freed with [`UtterancePlan::free`] or [`DropWith::drop_with`].
#[derive(Debug)]
pub struct UtterancePlan<'id> {
    pub normalized_text: UnmanagedString<'id>,
    pub phonemes: UnmanagedVec<'id, PlannedPhoneme>,
    pub frames: UnmanagedVec<'id, ProsodyFrame>,
}

impl<'id> UtterancePlan<'id> {
    /// Normalized plain-text form (e.g. `"blaze two thousand forty runs on gee pee you..."`).
    #[inline]
    pub fn normalized_str(&self) -> &str {
        self.normalized_text.as_str()
    }

    /// Planned phoneme sequence with durations, stress, and pitch targets.
    #[inline]
    pub fn phonemes(&self) -> &[PlannedPhoneme] {
        self.phonemes.as_slice()
    }

    /// Per-`10 ms` prosody frames.
    #[inline]
    pub fn frames(&self) -> &[ProsodyFrame] {
        self.frames.as_slice()
    }

    /// Total utterance duration in milliseconds.
    #[inline]
    pub fn duration_ms(&self) -> u32 {
        usize_to_u32(self.frames.len())
            .unwrap_or(u32::MAX)
            .saturating_mul(FRAME_HOP_MS)
    }

    /// Releases all owned buffers back into `alloc`.
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.normalized_text.free(alloc);
        self.phonemes.free(alloc);
        self.frames.free(alloc);
    }
}

impl<'id, 'a, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for UtterancePlan<'id> {
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

// =================================================================================================
// 1. Text Normalizer (Numbers, Decimals, Abbreviations, Punctuation)
// =================================================================================================

fn push_bounded_str<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    s: &str,
) -> Result<(), TtsError> {
    if out.len().saturating_add(s.len()) > MAX_NORMALIZED_BYTES {
        return Err(TtsError::OutputLimitExceeded {
            what: "normalized_text",
            limit: MAX_NORMALIZED_BYTES,
        });
    }
    out.push_str(alloc, s);
    Ok(())
}

fn push_word_sep<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), TtsError> {
    if let Some(&last) = out.as_str().as_bytes().last()
        && last != b' '
    {
        push_bounded_str(out, alloc, " ")?;
    }
    Ok(())
}

fn push_word<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    word: &str,
) -> Result<(), TtsError> {
    if word.is_empty() {
        return Ok(());
    }
    push_word_sep(out, alloc)?;
    push_bounded_str(out, alloc, word)
}

const ONES: [&str; 20] = [
    "zero",
    "one",
    "two",
    "three",
    "four",
    "five",
    "six",
    "seven",
    "eight",
    "nine",
    "ten",
    "eleven",
    "twelve",
    "thirteen",
    "fourteen",
    "fifteen",
    "sixteen",
    "seventeen",
    "eighteen",
    "nineteen",
];

const TENS: [&str; 10] = [
    "", "", "twenty", "thirty", "forty", "fifty", "sixty", "seventy", "eighty", "ninety",
];

fn expand_under_1000<'id, A: Allocator>(
    n: u32,
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), TtsError> {
    let hundreds = n / 100;
    let rem = n % 100;
    if hundreds > 0 {
        let idx = u32_to_usize(hundreds).unwrap_or(0);
        if let Some(&word) = ONES.get(idx) {
            push_word(out, alloc, word)?;
            push_word(out, alloc, "hundred")?;
        }
    }
    if rem >= 20 {
        let ten = u32_to_usize(rem / 10).unwrap_or(0);
        let one = u32_to_usize(rem % 10).unwrap_or(0);
        if let Some(&tw) = TENS.get(ten) {
            push_word(out, alloc, tw)?;
        }
        if one > 0
            && let Some(&ow) = ONES.get(one)
        {
            push_word(out, alloc, ow)?;
        }
    } else if rem > 0 {
        let idx = u32_to_usize(rem).unwrap_or(0);
        if let Some(&ow) = ONES.get(idx) {
            push_word(out, alloc, ow)?;
        }
    }
    Ok(())
}

fn expand_u32_words<'id, A: Allocator>(
    n: u32,
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), TtsError> {
    if n == 0 {
        return push_word(out, alloc, "zero");
    }
    let millions = n / 1_000_000;
    let thousands = (n / 1_000) % 1_000;
    let rest = n % 1_000;
    if millions > 0 {
        expand_under_1000(millions, out, alloc)?;
        push_word(out, alloc, "million")?;
    }
    if thousands > 0 {
        expand_under_1000(thousands, out, alloc)?;
        push_word(out, alloc, "thousand")?;
    }
    if rest > 0 {
        expand_under_1000(rest, out, alloc)?;
    }
    Ok(())
}

fn parse_u32_ascii(bytes: &[u8]) -> Option<u32> {
    if bytes.is_empty() || bytes.len() > 9 {
        return None;
    }
    let mut acc: u32 = 0;
    for &b in bytes {
        if !b.is_ascii_digit() {
            return None;
        }
        let d = u32::from(b - b'0');
        acc = acc.checked_mul(10)?.checked_add(d)?;
    }
    Some(acc)
}

fn expand_digit_by_digit<'id, A: Allocator>(
    digits: &[u8],
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), TtsError> {
    for &b in digits {
        if b.is_ascii_digit() {
            let idx = usize::from(b - b'0');
            if let Some(&word) = ONES.get(idx) {
                push_word(out, alloc, word)?;
            }
        }
    }
    Ok(())
}

fn expand_numeric_token<'id, A: Allocator>(
    token: &str,
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<bool, TtsError> {
    let bytes = token.as_bytes();
    if bytes.is_empty() {
        return Ok(false);
    }
    let (neg, body) = if bytes[0] == b'-' && bytes.len() > 1 && bytes[1].is_ascii_digit() {
        (true, &bytes[1..])
    } else {
        (false, bytes)
    };
    if !body[0].is_ascii_digit() {
        return Ok(false);
    }
    // Split optional decimal point and optional trailing unit letters (e.g. "24kHz", "10.5ms").
    let mut split = 0usize;
    let mut dot_pos: Option<usize> = None;
    while split < body.len() {
        let b = body[split];
        if b.is_ascii_digit() {
            split += 1;
        } else if b == b'.' && dot_pos.is_none() && split + 1 < body.len() && body[split + 1].is_ascii_digit() {
            dot_pos = Some(split);
            split += 1;
        } else {
            break;
        }
    }
    let num_part = &body[..split];
    let suffix_part = &body[split..];
    // Suffix must be empty or ASCII letters (e.g., "kHz", "ms", "Hz", "MB").
    if !suffix_part.is_empty() && !suffix_part.iter().all(|b| b.is_ascii_alphabetic()) {
        return Ok(false);
    }

    if neg {
        push_word(out, alloc, "minus")?;
    }
    if let Some(dp) = dot_pos {
        let int_part = &num_part[..dp];
        let frac_part = &num_part[dp + 1..];
        if let Some(val) = parse_u32_ascii(int_part) {
            expand_u32_words(val, out, alloc)?;
        } else {
            expand_digit_by_digit(int_part, out, alloc)?;
        }
        push_word(out, alloc, "point")?;
        expand_digit_by_digit(frac_part, out, alloc)?;
    } else if let Some(val) = parse_u32_ascii(num_part) {
        expand_u32_words(val, out, alloc)?;
    } else {
        expand_digit_by_digit(num_part, out, alloc)?;
    }

    if !suffix_part.is_empty() {
        let suffix_str = core::str::from_utf8(suffix_part).unwrap_or("");
        if let Some(expanded) = expand_abbreviation(suffix_str) {
            push_word(out, alloc, expanded)?;
        } else {
            push_lowercase_word(suffix_str, out, alloc)?;
        }
    }
    Ok(true)
}

/// Tech, audio, and compute abbreviations expanded into speakable words.
fn expand_abbreviation(token: &str) -> Option<&'static str> {
    match token {
        "API" => Some("ay pee eye"),
        "GPU" => Some("gee pee you"),
        "GPUs" => Some("gee pee yous"),
        "CPU" => Some("see pee you"),
        "CPUs" => Some("see pee yous"),
        "TTS" => Some("tee tee ess"),
        "ms" | "MS" => Some("milliseconds"),
        "kHz" | "khz" | "KHZ" | "Khz" => Some("kilohertz"),
        "Hz" | "hz" | "HZ" => Some("hertz"),
        "MB" => Some("megabytes"),
        "GB" => Some("gigabytes"),
        "KB" => Some("kilobytes"),
        "RAM" => Some("ram"),
        "VRAM" => Some("vee ram"),
        "SIMD" => Some("sim dee"),
        "LIR" => Some("ell eye ar"),
        "MIR" => Some("em eye ar"),
        "WAV" => Some("wave"),
        "PCM" => Some("pee see em"),
        "OS" => Some("oh ess"),
        "IO" => Some("eye oh"),
        "AI" => Some("ay eye"),
        "ML" => Some("em ell"),
        "UI" => Some("you eye"),
        "WGSL" => Some("wiggle"),
        "MSL" => Some("em ess ell"),
        "FP32" => Some("eff pee thirty two"),
        "INT8" => Some("int eight"),
        "FFT" => Some("eff eff tee"),
        "ISTFT" => Some("eye ess tee eff tee"),
        "RMS" => Some("ar em ess"),
        _ => None,
    }
}

fn push_lowercase_word<'id, A: Allocator>(
    word: &str,
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), TtsError> {
    let mut buf = [0u8; 64];
    let mut len = 0usize;
    for &b in word.as_bytes() {
        if len >= buf.len() {
            break;
        }
        if b.is_ascii_alphabetic() || b == b'\'' {
            buf[len] = b.to_ascii_lowercase();
            len += 1;
        }
    }
    if len == 0 {
        return Ok(());
    }
    let s = core::str::from_utf8(&buf[..len]).unwrap_or("");
    push_word(out, alloc, s)
}

fn is_punct_byte(b: u8) -> bool {
    matches!(b, b',' | b';' | b':' | b'.' | b'?' | b'!')
}

/// Normalizes raw English text into lowercase speakable words + preserved clause punctuation.
///
/// Examples:
/// - `"2040"` -> `"two thousand forty"`
/// - `"26.3"` -> `"twenty six point three"`
/// - `"Blaze 2040 runs on GPU at 24 kHz!"` ->
///   `"blaze two thousand forty runs on gee pee you at twenty four kilohertz!"`
pub fn normalize_text<'id, A: Allocator>(
    input: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, TtsError> {
    if input.len() > MAX_INPUT_BYTES {
        return Err(TtsError::InputTooLarge {
            len: input.len(),
            max: MAX_INPUT_BYTES,
        });
    }
    let mut out = LinearGuard::new(UnmanagedString::new(), |s| s.free(alloc));
    let bytes = input.as_bytes();
    let mut i = 0usize;

    while i < bytes.len() {
        // Skip whitespace.
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= bytes.len() {
            break;
        }

        // Capture a whitespace-delimited raw token.
        let start = i;
        while i < bytes.len() && !bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        let raw = &input[start..i];

        // Strip leading non-word wrappers like quotes/parens.
        let raw_bytes = raw.as_bytes();
        let mut lo = 0usize;
        while lo < raw_bytes.len()
            && !raw_bytes[lo].is_ascii_alphanumeric()
            && raw_bytes[lo] != b'-'
            && !is_punct_byte(raw_bytes[lo])
        {
            lo += 1;
        }

        // Peel trailing clause punctuation.
        let mut hi = raw_bytes.len();
        let mut trailing_punct: Option<u8> = None;
        while hi > lo {
            let b = raw_bytes[hi - 1];
            if is_punct_byte(b) {
                if trailing_punct.is_none() {
                    trailing_punct = Some(b);
                }
                hi -= 1;
            } else if !b.is_ascii_alphanumeric() && b != b'\'' {
                hi -= 1;
            } else {
                break;
            }
        }

        let core_tok = &raw[lo..hi];
        if !core_tok.is_empty() {
            if let Some(expanded) = expand_abbreviation(core_tok) {
                push_word(&mut out, alloc, expanded)?;
            } else if expand_numeric_token(core_tok, &mut out, alloc)? {
                // Already emitted number (and optional attached unit).
            } else if core_tok.contains('-') {
                // Hyphenated compound word -> speak each component.
                for part in core_tok.split('-') {
                    if let Some(exp) = expand_abbreviation(part) {
                        push_word(&mut out, alloc, exp)?;
                    } else if !expand_numeric_token(part, &mut out, alloc)? {
                        push_lowercase_word(part, &mut out, alloc)?;
                    }
                }
            } else {
                push_lowercase_word(core_tok, &mut out, alloc)?;
            }
        }

        if let Some(p) = trailing_punct {
            let p_str = match p {
                b',' => ",",
                b';' => ";",
                b':' => ":",
                b'.' => ".",
                b'?' => "?",
                b'!' => "!",
                _ => "",
            };
            if !p_str.is_empty() {
                push_bounded_str(&mut out, alloc, p_str)?;
            }
        }
    }

    Ok(LinearGuard::dismiss(out))
}

// =================================================================================================
// 2. Grapheme-to-Phoneme (G2P) Lexicon + Rule Engine
// =================================================================================================

#[derive(Clone, Copy)]
struct PhStress(Phoneme, Stress);

const fn p0(p: Phoneme) -> PhStress {
    PhStress(p, Stress::None)
}

const fn p1(p: Phoneme) -> PhStress {
    PhStress(p, Stress::Primary)
}

const fn p2(p: Phoneme) -> PhStress {
    PhStress(p, Stress::Secondary)
}

/// Curated `#![no_std]` English pronunciation lexicon stored as static slices.
const LEXICON: &[(&str, &[PhStress])] = {
    use Phoneme::*;
    &[
        // Common greetings & showcase words
        ("hello", &[p0(HH), p0(AH), p0(L), p1(OW)]),
        ("world", &[p0(W), p1(ER), p0(L), p0(D)]),
        ("blaze", &[p0(B), p0(L), p1(EY), p0(Z)]),
        ("from", &[p0(F), p0(R), p1(AH), p0(M)]),
        ("text", &[p0(T), p1(EH), p0(K), p0(S), p0(T)]),
        ("to", &[p0(T), p1(UW)]),
        ("speech", &[p0(S), p0(P), p1(IY), p0(CH)]),
        ("runs", &[p0(R), p1(AH), p0(N), p0(Z)]),
        ("run", &[p0(R), p1(AH), p0(N)]),
        ("on", &[p1(AA), p0(N)]),
        ("at", &[p1(AE), p0(T)]),
        ("in", &[p1(IH), p0(N)]),
        ("is", &[p1(IH), p0(Z)]),
        ("it", &[p1(IH), p0(T)]),
        ("of", &[p1(AH), p0(V)]),
        ("the", &[p0(DH), p0(AH)]),
        ("a", &[p0(AH)]),
        ("an", &[p1(AE), p0(N)]),
        ("and", &[p1(AE), p0(N), p0(D)]),
        ("or", &[p1(AO), p0(R)]),
        ("for", &[p0(F), p1(AO), p0(R)]),
        ("with", &[p0(W), p1(IH), p0(DH)]),
        ("by", &[p0(B), p1(AY)]),
        ("this", &[p0(DH), p1(IH), p0(S)]),
        ("that", &[p0(DH), p1(AE), p0(T)]),
        ("are", &[p1(AA), p0(R)]),
        ("be", &[p0(B), p1(IY)]),
        ("was", &[p0(W), p1(AA), p0(Z)]),
        ("have", &[p0(HH), p1(AE), p0(V)]),
        ("do", &[p0(D), p1(UW)]),
        ("does", &[p0(D), p1(AH), p0(Z)]),
        ("can", &[p0(K), p1(AE), p0(N)]),
        ("will", &[p0(W), p1(IH), p0(L)]),
        ("not", &[p0(N), p1(AA), p0(T)]),
        ("yes", &[p0(Y), p1(EH), p0(S)]),
        ("no", &[p0(N), p1(OW)]),
        ("what", &[p0(W), p1(AH), p0(T)]),
        ("when", &[p0(W), p1(EH), p0(N)]),
        ("where", &[p0(W), p1(EH), p0(R)]),
        ("why", &[p0(W), p1(AY)]),
        ("how", &[p0(HH), p1(AW)]),
        ("who", &[p0(HH), p1(UW)]),
        // Letter names used by abbreviation expansion
        ("ay", &[p1(EY)]),
        ("bee", &[p0(B), p1(IY)]),
        ("see", &[p0(S), p1(IY)]),
        ("dee", &[p0(D), p1(IY)]),
        ("eff", &[p1(EH), p0(F)]),
        ("gee", &[p0(JH), p1(IY)]),
        ("eye", &[p1(AY)]),
        ("ell", &[p1(EH), p0(L)]),
        ("em", &[p1(EH), p0(M)]),
        ("oh", &[p1(OW)]),
        ("pee", &[p0(P), p1(IY)]),
        ("ar", &[p1(AA), p0(R)]),
        ("ess", &[p1(EH), p0(S)]),
        ("tee", &[p0(T), p1(IY)]),
        ("you", &[p0(Y), p1(UW)]),
        ("yous", &[p0(Y), p1(UW), p0(Z)]),
        ("vee", &[p0(V), p1(IY)]),
        // Numbers
        ("zero", &[p0(Z), p1(IH), p0(R), p0(OW)]),
        ("one", &[p0(W), p1(AH), p0(N)]),
        ("two", &[p0(T), p1(UW)]),
        ("three", &[p0(TH), p0(R), p1(IY)]),
        ("four", &[p0(F), p1(AO), p0(R)]),
        ("five", &[p0(F), p1(AY), p0(V)]),
        ("six", &[p0(S), p1(IH), p0(K), p0(S)]),
        ("seven", &[p0(S), p1(EH), p0(V), p0(AH), p0(N)]),
        ("eight", &[p1(EY), p0(T)]),
        ("nine", &[p0(N), p1(AY), p0(N)]),
        ("ten", &[p0(T), p1(EH), p0(N)]),
        ("eleven", &[p0(IH), p0(L), p1(EH), p0(V), p0(AH), p0(N)]),
        ("twelve", &[p0(T), p0(W), p1(EH), p0(L), p0(V)]),
        ("thirteen", &[p0(TH), p1(ER), p0(T), p2(IY), p0(N)]),
        ("fourteen", &[p0(F), p1(AO), p0(R), p0(T), p2(IY), p0(N)]),
        ("fifteen", &[p0(F), p1(IH), p0(F), p0(T), p2(IY), p0(N)]),
        ("sixteen", &[p0(S), p1(IH), p0(K), p0(S), p0(T), p2(IY), p0(N)]),
        ("seventeen", &[p0(S), p1(EH), p0(V), p0(AH), p0(N), p0(T), p2(IY), p0(N)]),
        ("eighteen", &[p1(EY), p0(T), p2(IY), p0(N)]),
        ("nineteen", &[p0(N), p1(AY), p0(N), p0(T), p2(IY), p0(N)]),
        ("twenty", &[p0(T), p0(W), p1(EH), p0(N), p0(T), p0(IY)]),
        ("thirty", &[p0(TH), p1(ER), p0(T), p0(IY)]),
        ("forty", &[p0(F), p1(AO), p0(R), p0(T), p0(IY)]),
        ("fifty", &[p0(F), p1(IH), p0(F), p0(T), p0(IY)]),
        ("sixty", &[p0(S), p1(IH), p0(K), p0(S), p0(T), p0(IY)]),
        ("seventy", &[p0(S), p1(EH), p0(V), p0(AH), p0(N), p0(T), p0(IY)]),
        ("eighty", &[p1(EY), p0(T), p0(IY)]),
        ("ninety", &[p0(N), p1(AY), p0(N), p0(T), p0(IY)]),
        ("hundred", &[p0(HH), p1(AH), p0(N), p0(D), p0(R), p0(AH), p0(D)]),
        ("thousand", &[p0(TH), p1(AW), p0(Z), p0(AH), p0(N), p0(D)]),
        ("million", &[p0(M), p1(IH), p0(L), p0(Y), p0(AH), p0(N)]),
        ("point", &[p0(P), p1(OY), p0(N), p0(T)]),
        ("minus", &[p0(M), p1(AY), p0(N), p0(AH), p0(S)]),
        // Audio, DSP, & systems vocabulary
        ("kilohertz", &[p0(K), p1(IH), p0(L), p0(OW), p0(HH), p2(ER), p0(T), p0(S)]),
        ("hertz", &[p0(HH), p1(ER), p0(T), p0(S)]),
        ("milliseconds", &[
            p0(M), p1(IH), p0(L), p0(IH), p0(S), p2(EH), p0(K), p0(AH), p0(N), p0(D), p0(Z),
        ]),
        ("megabytes", &[p0(M), p1(EH), p0(G), p0(AH), p0(B), p2(AY), p0(T), p0(S)]),
        ("gigabytes", &[p0(G), p1(IH), p0(G), p0(AH), p0(B), p2(AY), p0(T), p0(S)]),
        ("kilobytes", &[p0(K), p1(IH), p0(L), p0(OW), p0(B), p2(AY), p0(T), p0(S)]),
        ("wave", &[p0(W), p1(EY), p0(V)]),
        ("ram", &[p0(R), p1(AE), p0(M)]),
        ("sim", &[p0(S), p1(IH), p0(M)]),
        ("int", &[p1(IH), p0(N), p0(T)]),
        ("audio", &[p1(AO), p0(D), p0(IY), p0(OW)]),
        ("voice", &[p0(V), p1(OY), p0(S)]),
        ("sound", &[p0(S), p1(AW), p0(N), p0(D)]),
        ("fast", &[p0(F), p1(AE), p0(S), p0(T)]),
        ("pure", &[p0(P), p0(Y), p1(UH), p0(R)]),
        ("rust", &[p0(R), p1(AH), p0(S), p0(T)]),
        ("neural", &[p0(N), p1(UH), p0(R), p0(AH), p0(L)]),
        ("engine", &[p1(EH), p0(N), p0(JH), p0(IH), p0(N)]),
        ("kernel", &[p0(K), p1(ER), p0(N), p0(AH), p0(L)]),
        ("shader", &[p0(SH), p1(EY), p0(D), p0(ER)]),
        ("vocoder", &[p0(V), p0(OW), p0(K), p1(OW), p0(D), p0(ER)]),
        ("compute", &[p0(K), p0(AH), p0(M), p0(P), p0(Y), p1(UW), p0(T)]),
        ("safe", &[p0(S), p1(EY), p0(F)]),
        ("zeroed", &[p0(Z), p1(IH), p0(R), p0(OW), p0(D)]),
        ("test", &[p0(T), p1(EH), p0(S), p0(T)]),
        ("system", &[p0(S), p1(IH), p0(S), p0(T), p0(AH), p0(M)]),
        ("signal", &[p0(S), p1(IH), p0(G), p0(N), p0(AH), p0(L)]),
        ("ready", &[p0(R), p1(EH), p0(D), p0(IY)]),
    ]
};

fn lookup_lexicon(word: &str) -> Option<&'static [PhStress]> {
    for &(entry_word, phones) in LEXICON {
        if entry_word == word {
            return Some(phones);
        }
    }
    None
}

/// Deterministic English grapheme-to-phoneme conversion for a single lowercase word.
pub fn word_to_phonemes<'id, A: Allocator>(
    word: &str,
    out: &mut UnmanagedVec<'id, (Phoneme, Stress)>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), TtsError> {
    if word.is_empty() {
        return Ok(());
    }
    if let Some(entries) = lookup_lexicon(word) {
        for &PhStress(ph, st) in entries {
            if out.len() >= MAX_PLANNED_PHONEMES {
                return Err(TtsError::OutputLimitExceeded {
                    what: "planned_phonemes",
                    limit: MAX_PLANNED_PHONEMES,
                });
            }
            out.push(alloc, (ph, st));
        }
        return Ok(());
    }

    // Rule-based English G2P engine for out-of-vocabulary words.
    use Phoneme::*;
    let bytes = word.as_bytes();
    let start_idx = out.len();
    let mut i = 0usize;
    let len = bytes.len();

    let push_ph = |ph: Phoneme,
                   vec: &mut UnmanagedVec<'id, (Phoneme, Stress)>,
                   a: &BrandedAlloc<'id, A>|
     -> Result<(), TtsError> {
        if vec.len() >= MAX_PLANNED_PHONEMES {
            return Err(TtsError::OutputLimitExceeded {
                what: "planned_phonemes",
                limit: MAX_PLANNED_PHONEMES,
            });
        }
        vec.push(a, (ph, Stress::None));
        Ok(())
    };

    // Detect silent final 'e' on CVCe patterns (e.g., "make", "time", "code", "tune").
    let has_silent_e = len >= 4
        && bytes[len - 1] == b'e'
        && !matches!(bytes[len - 2], b'a' | b'e' | b'i' | b'o' | b'u' | b'y' | b'l');

    while i < len {
        let rest = &bytes[i..];
        // 4-letter suffixes
        if rest == b"tion" {
            push_ph(SH, out, alloc)?;
            push_ph(AH, out, alloc)?;
            push_ph(N, out, alloc)?;
            i += 4;
            continue;
        }
        if rest == b"sion" {
            push_ph(ZH, out, alloc)?;
            push_ph(AH, out, alloc)?;
            push_ph(N, out, alloc)?;
            i += 4;
            continue;
        }
        // 3-letter clusters
        if rest.starts_with(b"igh") {
            push_ph(AY, out, alloc)?;
            i += 3;
            continue;
        }
        if rest.starts_with(b"tch") {
            push_ph(CH, out, alloc)?;
            i += 3;
            continue;
        }
        if rest == b"ing" {
            push_ph(IH, out, alloc)?;
            push_ph(NG, out, alloc)?;
            i += 3;
            continue;
        }
        // 2-letter consonant digraphs
        if rest.starts_with(b"ch") {
            push_ph(CH, out, alloc)?;
            i += 2;
            continue;
        }
        if rest.starts_with(b"sh") {
            push_ph(SH, out, alloc)?;
            i += 2;
            continue;
        }
        if rest.starts_with(b"th") {
            // Function-word initial "th" tends to be voiced, otherwise unvoiced.
            let ph = if i == 0 && len <= 4 { DH } else { TH };
            push_ph(ph, out, alloc)?;
            i += 2;
            continue;
        }
        if rest.starts_with(b"ph") {
            push_ph(F, out, alloc)?;
            i += 2;
            continue;
        }
        if rest.starts_with(b"wh") {
            push_ph(W, out, alloc)?;
            i += 2;
            continue;
        }
        if rest.starts_with(b"ng") {
            push_ph(NG, out, alloc)?;
            i += 2;
            continue;
        }
        if rest.starts_with(b"ck") {
            push_ph(K, out, alloc)?;
            i += 2;
            continue;
        }
        if rest.starts_with(b"qu") {
            push_ph(K, out, alloc)?;
            push_ph(W, out, alloc)?;
            i += 2;
            continue;
        }
        // 2-letter vowel digraphs & r-colored vowels
        if rest.starts_with(b"ee") || rest.starts_with(b"ea") {
            push_ph(IY, out, alloc)?;
            i += 2;
            continue;
        }
        if rest.starts_with(b"oo") {
            push_ph(UW, out, alloc)?;
            i += 2;
            continue;
        }
        if rest.starts_with(b"ou") || rest.starts_with(b"ow") {
            push_ph(AW, out, alloc)?;
            i += 2;
            continue;
        }
        if rest.starts_with(b"ai") || rest.starts_with(b"ay") {
            push_ph(EY, out, alloc)?;
            i += 2;
            continue;
        }
        if rest.starts_with(b"oi") || rest.starts_with(b"oy") {
            push_ph(OY, out, alloc)?;
            i += 2;
            continue;
        }
        if rest.starts_with(b"au") || rest.starts_with(b"aw") {
            push_ph(AO, out, alloc)?;
            i += 2;
            continue;
        }
        if rest.starts_with(b"oa") {
            push_ph(OW, out, alloc)?;
            i += 2;
            continue;
        }
        if rest.starts_with(b"ar") {
            push_ph(AA, out, alloc)?;
            push_ph(R, out, alloc)?;
            i += 2;
            continue;
        }
        if rest.starts_with(b"or") {
            push_ph(AO, out, alloc)?;
            push_ph(R, out, alloc)?;
            i += 2;
            continue;
        }
        if rest.starts_with(b"er") || rest.starts_with(b"ir") || rest.starts_with(b"ur") {
            push_ph(ER, out, alloc)?;
            i += 2;
            continue;
        }

        let b = bytes[i];
        let next = bytes.get(i + 1).copied();
        let is_penultimate_vowel = has_silent_e && i + 3 == len;

        // Skip silent final 'e'.
        if has_silent_e && i + 1 == len && b == b'e' {
            i += 1;
            continue;
        }
        // Collapse doubled consonants (e.g. "tt", "ss", "ll").
        if next == Some(b) && !matches!(b, b'a' | b'e' | b'i' | b'o' | b'u') {
            i += 1;
            continue;
        }

        match b {
            b'a' => push_ph(if is_penultimate_vowel { EY } else { AE }, out, alloc)?,
            b'e' => push_ph(if is_penultimate_vowel { IY } else { EH }, out, alloc)?,
            b'i' => push_ph(if is_penultimate_vowel { AY } else { IH }, out, alloc)?,
            b'o' => push_ph(if is_penultimate_vowel { OW } else { AA }, out, alloc)?,
            b'u' => push_ph(if is_penultimate_vowel { UW } else { AH }, out, alloc)?,
            b'y' => push_ph(if i == 0 { Y } else { IY }, out, alloc)?,
            b'b' => push_ph(B, out, alloc)?,
            b'c' => {
                let soft = matches!(next, Some(b'e' | b'i' | b'y'));
                push_ph(if soft { S } else { K }, out, alloc)?;
            }
            b'd' => push_ph(D, out, alloc)?,
            b'f' => push_ph(F, out, alloc)?,
            b'g' => {
                let soft = matches!(next, Some(b'e' | b'i' | b'y'));
                push_ph(if soft { JH } else { G }, out, alloc)?;
            }
            b'h' => push_ph(HH, out, alloc)?,
            b'j' => push_ph(JH, out, alloc)?,
            b'k' => push_ph(K, out, alloc)?,
            b'l' => push_ph(L, out, alloc)?,
            b'm' => push_ph(M, out, alloc)?,
            b'n' => push_ph(N, out, alloc)?,
            b'p' => push_ph(P, out, alloc)?,
            b'q' => push_ph(K, out, alloc)?,
            b'r' => push_ph(R, out, alloc)?,
            b's' => {
                // Word-final 's' after a voiced phoneme becomes /z/.
                let voiced_prev = out
                    .as_slice()
                    .last()
                    .is_some_and(|&(prev, _)| prev.is_voiced());
                let ph = if i + 1 == len && voiced_prev { Z } else { S };
                push_ph(ph, out, alloc)?;
            }
            b't' => push_ph(T, out, alloc)?,
            b'v' => push_ph(V, out, alloc)?,
            b'w' => push_ph(W, out, alloc)?,
            b'x' => {
                push_ph(K, out, alloc)?;
                push_ph(S, out, alloc)?;
            }
            b'z' => push_ph(Z, out, alloc)?,
            _ => {}
        }
        i += 1;
    }

    // Assign primary stress to the first vowel of an OOV word.
    for (ph, st) in &mut out.as_mut_slice()[start_idx..] {
        if ph.is_vowel() {
            *st = Stress::Primary;
            break;
        }
    }

    Ok(())
}

// =================================================================================================
// 3. Prosody & Frame Planner
// =================================================================================================

fn scale_duration_frames(base: u16, stress: Stress, phrase_final: bool, speech_rate: f32) -> u16 {
    let stress_mul = match stress {
        Stress::None => 1.0,
        Stress::Primary => 1.28,
        Stress::Secondary => 1.12,
    };
    let final_mul = if phrase_final { 1.25 } else { 1.0 };
    let rate = f32_clamp(speech_rate, 0.5, 2.0);
    let raw = f32::from(base) * stress_mul * final_mul / rate;
    let clamped = f32_clamp(raw, 2.0, 80.0);
    let rounded = f32_to_u32_floor(clamped + 0.5, 80);
    u16::try_from(rounded).unwrap_or(2)
}

/// Normalizes `text`, converts to phonemes, and plans `10 ms` prosody frames with natural `F0`
/// contours.
pub fn plan_utterance<'id, A: Allocator>(
    text: &str,
    opts: ProsodyOpts,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UtterancePlan<'id>, TtsError> {
    let base_f0 = f32_clamp(opts.base_f0_hz, 60.0, 400.0);
    let pitch_range = f32_clamp(opts.pitch_range, 0.05, 0.70);
    let speech_rate = f32_clamp(opts.speech_rate, 0.5, 2.0);

    let normalized_text = normalize_text(text, alloc)?;
    let mut raw_phonemes: UnmanagedVec<'id, (Phoneme, Stress)> = UnmanagedVec::new();
    let mut planned: UnmanagedVec<'id, PlannedPhoneme> = UnmanagedVec::new();

    // Parse normalized text into clauses delimited by punctuation.
    let norm = normalized_text.as_str();
    let bytes = norm.as_bytes();
    let mut cursor = 0usize;

    // Leading brief silence for clean attack.
    planned.push(
        alloc,
        PlannedPhoneme {
            phoneme: Phoneme::Sil,
            stress: Stress::None,
            duration_frames: 4,
            target_f0_hz: 0.0,
            energy: 0.0,
            tone: BoundaryTone::Continuation,
        },
    );

    let mut clause_start_idx = planned.len();

    while cursor < bytes.len() {
        while cursor < bytes.len() && bytes[cursor].is_ascii_whitespace() {
            cursor += 1;
        }
        if cursor >= bytes.len() {
            break;
        }
        let tok_start = cursor;
        while cursor < bytes.len() && !bytes[cursor].is_ascii_whitespace() {
            cursor += 1;
        }
        let tok = &norm[tok_start..cursor];
        let tok_bytes = tok.as_bytes();
        let (word_part, pause_opt) = match tok_bytes.last().copied() {
            Some(b',') => (&tok[..tok.len() - 1], Some(PauseKind::Comma)),
            Some(b';') | Some(b':') => (&tok[..tok.len() - 1], Some(PauseKind::Clause)),
            Some(b'.') => (&tok[..tok.len() - 1], Some(PauseKind::Period)),
            Some(b'?') => (&tok[..tok.len() - 1], Some(PauseKind::Question)),
            Some(b'!') => (&tok[..tok.len() - 1], Some(PauseKind::Exclamation)),
            _ => (tok, None),
        };

        if !word_part.is_empty() {
            raw_phonemes.clear();
            if let Err(err) = word_to_phonemes(word_part, &mut raw_phonemes, alloc) {
                raw_phonemes.free(alloc);
                planned.free(alloc);
                normalized_text.free(alloc);
                return Err(err);
            }
            for &(ph, st) in raw_phonemes.as_slice() {
                if planned.len() >= MAX_PLANNED_PHONEMES {
                    raw_phonemes.free(alloc);
                    planned.free(alloc);
                    normalized_text.free(alloc);
                    return Err(TtsError::OutputLimitExceeded {
                        what: "planned_phonemes",
                        limit: MAX_PLANNED_PHONEMES,
                    });
                }
                let dur = scale_duration_frames(ph.base_frames(), st, false, speech_rate);
                let energy = if ph.is_vowel() {
                    match st {
                        Stress::Primary => 1.0,
                        Stress::Secondary => 0.88,
                        Stress::None => 0.76,
                    }
                } else if ph.is_voiced() {
                    0.62
                } else {
                    0.48
                };
                planned.push(
                    alloc,
                    PlannedPhoneme {
                        phoneme: ph,
                        stress: st,
                        duration_frames: dur,
                        target_f0_hz: if ph.is_voiced() { base_f0 } else { 0.0 },
                        energy,
                        tone: BoundaryTone::StatementFall,
                    },
                );
            }
        }

        if let Some(pause) = pause_opt {
            let tone = pause.tone();
            shape_clause_intonation(
                &mut planned.as_mut_slice()[clause_start_idx..],
                base_f0,
                pitch_range,
                speech_rate,
                tone,
            );
            let pause_frames = scale_duration_frames(pause.frames(), Stress::None, false, speech_rate);
            planned.push(
                alloc,
                PlannedPhoneme {
                    phoneme: Phoneme::Sil,
                    stress: Stress::None,
                    duration_frames: pause_frames,
                    target_f0_hz: 0.0,
                    energy: 0.0,
                    tone,
                },
            );
            clause_start_idx = planned.len();
        } else if cursor < bytes.len() {
            // Brief inter-word micro-gap for crisp word boundaries.
            planned.push(
                alloc,
                PlannedPhoneme {
                    phoneme: Phoneme::Sil,
                    stress: Stress::None,
                    duration_frames: PauseKind::WordGap.frames(),
                    target_f0_hz: 0.0,
                    energy: 0.0,
                    tone: BoundaryTone::Continuation,
                },
            );
        }
    }

    raw_phonemes.free(alloc);

    // Shape any remaining trailing clause without terminal punctuation as a statement fall.
    if clause_start_idx < planned.len() {
        shape_clause_intonation(
            &mut planned.as_mut_slice()[clause_start_idx..],
            base_f0,
            pitch_range,
            speech_rate,
            BoundaryTone::StatementFall,
        );
        planned.push(
            alloc,
            PlannedPhoneme {
                phoneme: Phoneme::Sil,
                stress: Stress::None,
                duration_frames: 8,
                target_f0_hz: 0.0,
                energy: 0.0,
                tone: BoundaryTone::StatementFall,
            },
        );
    }

    // Expand planned phonemes into per-10ms ProsodyFrames.
    let mut frames: UnmanagedVec<'id, ProsodyFrame> = UnmanagedVec::new();
    let ph_slice = planned.as_slice();
    for idx in 0..ph_slice.len() {
        let cur = ph_slice[idx];
        let next = ph_slice.get(idx + 1).copied().unwrap_or(cur);
        let prev_f0 = if idx > 0 && ph_slice[idx - 1].target_f0_hz > 0.0 {
            ph_slice[idx - 1].target_f0_hz
        } else {
            cur.target_f0_hz
        };
        let next_f0 = if next.target_f0_hz > 0.0 {
            next.target_f0_hz
        } else {
            cur.target_f0_hz
        };

        let n_frames = usize::from(cur.duration_frames.max(1));
        if frames.len().saturating_add(n_frames) > MAX_PROSODY_FRAMES {
            frames.free(alloc);
            planned.free(alloc);
            normalized_text.free(alloc);
            return Err(TtsError::OutputLimitExceeded {
                what: "prosody_frames",
                limit: MAX_PROSODY_FRAMES,
            });
        }
        let denom = u32_to_f32(u32::from(cur.duration_frames.max(1)));

        for step in 0..n_frames {
            let progress = (usize_to_f32(step) + 0.5) / denom;
            // Smooth coarticulation ramp in the final 30% of each non-silence phoneme.
            let coart_blend = if cur.phoneme != Phoneme::Sil
                && next.phoneme != Phoneme::Sil
                && !next.phoneme.is_plosive()
                && progress > 0.70
            {
                ((progress - 0.70) / 0.30) * 0.45
            } else {
                0.0
            };

            let f0_hz = if cur.target_f0_hz > 0.0 {
                // Smooth piecewise-linear F0 interpolation across midpoint.
                if progress < 0.5 {
                    let t = progress * 2.0;
                    prev_f0 + (cur.target_f0_hz - prev_f0) * t
                } else {
                    let t = (progress - 0.5) * 2.0;
                    cur.target_f0_hz + (next_f0 - cur.target_f0_hz) * t
                }
            } else {
                0.0
            };

            frames.push(
                alloc,
                ProsodyFrame {
                    phoneme: cur.phoneme,
                    next_phoneme: next.phoneme,
                    progress,
                    coart_blend,
                    f0_hz,
                    energy: cur.energy,
                    stress: cur.stress,
                    tone: cur.tone,
                },
            );
        }
    }

    Ok(UtterancePlan {
        normalized_text,
        phonemes: planned,
        frames,
    })
}

/// Applies natural declination, lexical stress peaks, phrase-final lengthening, and terminal
/// intonation contours (`StatementFall`, `QuestionRise`, `ExclamationPeak`, `Continuation`).
fn shape_clause_intonation(
    clause: &mut [PlannedPhoneme],
    base_f0: f32,
    pitch_range: f32,
    speech_rate: f32,
    tone: BoundaryTone,
) {
    let n = clause.len();
    if n == 0 {
        return;
    }

    // Find the last vowel in the clause for phrase-final lengthening.
    let last_vowel = clause.iter().rposition(|p| p.phoneme.is_vowel());

    let denom = usize_to_f32(n.max(1));
    for (i, item) in clause.iter_mut().enumerate() {
        item.tone = tone;
        if Some(i) == last_vowel {
            item.duration_frames = scale_duration_frames(
                item.phoneme.base_frames(),
                item.stress,
                true,
                speech_rate,
            );
        }
        if !item.phoneme.is_voiced() {
            item.target_f0_hz = 0.0;
            continue;
        }

        let pos = usize_to_f32(i) / denom; // 0.0 (start of clause) -> 1.0 (end)
        // Natural declination across the clause.
        let mut mul = 1.06 - 0.14 * pos;

        // Stress accent prominence.
        match item.stress {
            Stress::Primary => {
                mul += 0.55 * pitch_range;
                item.energy = f32_clamp(item.energy * 1.12, 0.0, 1.25);
            }
            Stress::Secondary => {
                mul += 0.25 * pitch_range;
            }
            Stress::None => {}
        }

        // Terminal boundary contour over the last 30% of the clause.
        match tone {
            BoundaryTone::StatementFall => {
                if pos > 0.70 {
                    let t = (pos - 0.70) / 0.30;
                    mul -= 0.75 * pitch_range * t;
                }
            }
            BoundaryTone::QuestionRise => {
                if pos > 0.65 {
                    let t = (pos - 0.65) / 0.35;
                    mul += 1.15 * pitch_range * t;
                }
            }
            BoundaryTone::ExclamationPeak => {
                // Elevated emphasis peak near 65% of clause, crisp drop at the end.
                if pos < 0.75 {
                    mul += 0.45 * pitch_range;
                    item.energy = f32_clamp(item.energy * 1.10, 0.0, 1.25);
                } else {
                    let t = (pos - 0.75) / 0.25;
                    mul += 0.45 * pitch_range * (1.0 - t) - 0.30 * pitch_range * t;
                }
            }
            BoundaryTone::Continuation => {
                if pos > 0.75 {
                    let t = (pos - 0.75) / 0.25;
                    mul += 0.20 * pitch_range * t;
                }
            }
        }

        item.target_f0_hz = f32_clamp(base_f0 * mul, 55.0, 500.0);
    }
}
