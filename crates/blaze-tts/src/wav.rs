//! Pure `#![no_std]` Deterministic WAV Encoder (`PCM16` & `IEEE Float32`) and Header Parser.
//!
//! Dogfoods [`bstd::audio::Pcm`] for sample-rate and channel metadata, uses explicit
//! [`Alloc`] allocation with zero stored allocators, zero `std::io`, zero `as` casts,
//! and deterministic IEEE-754 quantization.

use bstd::audio::Pcm;
use blaze_own::{Alloc, DropWith, cap::Vec};

use crate::{
    TtsError,
    num::{f32_clamp, f32_sanitize, f32_to_i16_pcm},
};

/// Standard canonical RIFF/WAVE header length in bytes.
pub const WAV_HEADER_BYTES: usize = 44;

/// RIFF WAVE audio format tag.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u16)]
pub enum WavFormat {
    /// Uncompressed signed 16-bit little-endian linear PCM (`wFormatTag = 1`).
    Pcm16 = 1,
    /// Uncompressed 32-bit IEEE 754 little-endian float (`wFormatTag = 3`).
    Float32 = 3,
}

impl WavFormat {
    /// WAVE format tag (`1` for PCM16, `3` for IEEE Float32).
    #[inline]
    pub const fn format_tag(self) -> u16 {
        match self {
            Self::Pcm16 => 1,
            Self::Float32 => 3,
        }
    }

    /// Bits per sample (`16` or `32`).
    #[inline]
    pub const fn bits_per_sample(self) -> u16 {
        match self {
            Self::Pcm16 => 16,
            Self::Float32 => 32,
        }
    }

    /// Bytes per single channel sample (`2` or `4`).
    #[inline]
    pub const fn bytes_per_sample(self) -> usize {
        match self {
            Self::Pcm16 => 2,
            Self::Float32 => 4,
        }
    }
}

/// Named options for [`encode_wav`] (`#[blaze::args]`, Rule 83).
#[blaze::args]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WavEncodeOpts {
    /// Sample rate and channel count (`bstd::audio::Pcm`, default `24_000 Hz` mono).
    pub pcm: Pcm = Pcm { rate: 24_000, channels: 1 },
    /// Sample encoding format (`WavFormat::Pcm16` or `WavFormat::Float32`).
    pub format: WavFormat = WavFormat::Pcm16,
}

/// Zero-stored-allocator encoded RIFF/WAVE byte buffer.
#[derive(Debug)]
#[blaze::linear]
pub struct WavBuffer {
    // The RIFF length excludes the first eight bytes, so a whole file may exceed u32::MAX.
    pub bytes: Vec<u8>,
}

impl WavBuffer {
    /// Complete RIFF/WAVE byte stream.
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    /// Deterministic BLAKE3-256 content digest of the encoded WAV bytes (`bstd::digest::blake3`).
    #[inline]
    pub fn blake3_digest(&self) -> [u8; 32] {
        bstd::digest::blake3(self.bytes.as_slice())
    }

    /// Releases the byte buffer back into `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.bytes.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for WavBuffer {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        with alloc = alloc { self.free() }
    }
}

/// Both directions require a nonzero frame size and a representable byte rate.
struct FrameLayout {
    block_align: u16,
    byte_rate: u32,
}

impl FrameLayout {
    fn try_new(pcm: Pcm, format: WavFormat) -> Option<Self> {
        if pcm.rate == 0 || pcm.channels == 0 || pcm.channels > 8 {
            return None;
        }
        // One to eight channels of two or four bytes each.
        let block_align = pcm.channels * (format.bits_per_sample() / 8);
        let byte_rate = pcm.rate.checked_mul(u32::from(block_align))?;
        Some(Self { block_align, byte_rate })
    }
}

/// Parsed RIFF/WAVE header fields for deterministic verification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WavHeader {
    pub format: WavFormat,
    pub pcm: Pcm,
    pub byte_rate: u32,
    pub block_align: u16,
    pub bits_per_sample: u16,
    pub riff_chunk_size: u32,
    pub data_bytes: u32,
}

impl WavHeader {
    /// Parses and strictly validates a 44-byte canonical RIFF/WAVE header.
    pub fn parse(bytes: &[u8]) -> Result<Self, TtsError> {
        if bytes.len() < WAV_HEADER_BYTES {
            return Err(TtsError::InvalidWavHeader {
                reason: "buffer shorter than 44-byte RIFF/WAVE header",
            });
        }
        if !bytes.starts_with(b"RIFF") || bytes.get(8..12) != Some(b"WAVE".as_slice()) {
            return Err(TtsError::InvalidWavHeader {
                reason: "missing RIFF or WAVE magic",
            });
        }
        if bytes.get(12..16) != Some(b"fmt ".as_slice()) || bytes.get(36..40) != Some(b"data".as_slice()) {
            return Err(TtsError::InvalidWavHeader {
                reason: "missing fmt or data chunk tag",
            });
        }
        let riff_chunk_size = read_u32_le(bytes, 4)?;
        let fmt_chunk_size = read_u32_le(bytes, 16)?;
        if fmt_chunk_size != 16 {
            return Err(TtsError::InvalidWavHeader {
                reason: "fmt chunk size must be 16",
            });
        }
        let format_tag = read_u16_le(bytes, 20)?;
        let format = match format_tag {
            1 => WavFormat::Pcm16,
            3 => WavFormat::Float32,
            _ => {
                return Err(TtsError::InvalidWavHeader {
                    reason: "unsupported WAVE format tag",
                });
            }
        };
        let channels = read_u16_le(bytes, 22)?;
        let rate = read_u32_le(bytes, 24)?;
        let byte_rate = read_u32_le(bytes, 28)?;
        let block_align = read_u16_le(bytes, 32)?;
        let bits_per_sample = read_u16_le(bytes, 34)?;
        let data_bytes = read_u32_le(bytes, 40)?;

        if bits_per_sample != format.bits_per_sample() {
            return Err(TtsError::InvalidWavHeader {
                reason: "bits_per_sample mismatches format tag",
            });
        }
        let pcm = Pcm { rate, channels };
        let layout = FrameLayout::try_new(pcm, format).ok_or(TtsError::InvalidWavHeader {
            reason: "invalid rate, channel count or byte rate overflow",
        })?;
        if block_align != layout.block_align || byte_rate != layout.byte_rate {
            return Err(TtsError::InvalidWavHeader {
                reason: "block alignment or byte rate mismatches audio format",
            });
        }
        if data_bytes % u32::from(layout.block_align) != 0 {
            return Err(TtsError::InvalidWavHeader {
                reason: "data chunk ends in a partial audio frame",
            });
        }
        let expected_riff = data_bytes.checked_add(36).ok_or(TtsError::InvalidWavHeader {
            reason: "RIFF chunk size overflow",
        })?;
        if riff_chunk_size != expected_riff {
            return Err(TtsError::InvalidWavHeader {
                reason: "RIFF chunk size does not equal 36 + data_bytes",
            });
        }
        if usize::try_from(data_bytes) != Ok(bytes.len() - WAV_HEADER_BYTES) {
            return Err(TtsError::InvalidWavHeader {
                reason: "buffer length does not match 44 + data_bytes",
            });
        }

        Ok(Self {
            format,
            pcm,
            byte_rate,
            block_align,
            bits_per_sample,
            riff_chunk_size,
            data_bytes,
        })
    }
}

fn read_u16_le(bytes: &[u8], off: usize) -> Result<u16, TtsError> {
    let slice = bytes
        .get(off..).and_then(|tail| tail.get(..2))
        .ok_or(TtsError::InvalidWavHeader {
            reason: "truncated u16 header field",
        })?;
    let arr: [u8; 2] = slice.try_into().map_err(|_| TtsError::InvalidWavHeader {
        reason: "invalid u16 header slice",
    })?;
    Ok(u16::from_le_bytes(arr))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Result<u32, TtsError> {
    let slice = bytes
        .get(off..).and_then(|tail| tail.get(..4))
        .ok_or(TtsError::InvalidWavHeader {
            reason: "truncated u32 header field",
        })?;
    let arr: [u8; 4] = slice.try_into().map_err(|_| TtsError::InvalidWavHeader {
        reason: "invalid u32 header slice",
    })?;
    Ok(u32::from_le_bytes(arr))
}

/// Deterministically encodes interleaved `f32` audio samples (`[-1.0, 1.0]`) into a RIFF/WAVE
/// buffer using explicit `alloc`. Non-finite and subnormal samples encode as silence.
pub fn encode_wav(
    samples: &[f32],
    opts: WavEncodeOpts,
) -> Result<WavBuffer, TtsError> using alloc: Alloc<'_> {
    let rate = opts.pcm.rate;
    let channels = opts.pcm.channels;
    let FrameLayout { block_align, byte_rate } = FrameLayout::try_new(opts.pcm, opts.format)
        .ok_or(TtsError::InvalidAudioFormat { rate, channels })?;
    let ch_usize = usize::from(channels);
    if samples.len() % ch_usize != 0 {
        return Err(TtsError::InvalidAudioFormat { rate, channels });
    }

    let bytes_per_sample = opts.format.bytes_per_sample();
    let data_bytes_usize = samples
        .len()
        .checked_mul(bytes_per_sample)
        .ok_or(TtsError::InvalidAudioFormat { rate, channels })?;
    let data_bytes = u32::try_from(data_bytes_usize)
        .map_err(|_| TtsError::InvalidAudioFormat { rate, channels })?;
    let riff_chunk_size = data_bytes
        .checked_add(36)
        .ok_or(TtsError::InvalidAudioFormat { rate, channels })?;

    let total_bytes = WAV_HEADER_BYTES
        .checked_add(data_bytes_usize)
        .ok_or(TtsError::InvalidAudioFormat { rate, channels })?;
    let mut out = Vec::try_with_capacity(total_bytes).map_err(TtsError::Allocation)?;

    // RIFF header (12 bytes)
    out.extend_from_slice(b"RIFF");
    out.extend_from_slice(&riff_chunk_size.to_le_bytes());
    out.extend_from_slice(b"WAVE");

    // fmt subchunk (24 bytes)
    out.extend_from_slice(b"fmt ");
    out.extend_from_slice(&16u32.to_le_bytes());
    out.extend_from_slice(&opts.format.format_tag().to_le_bytes());
    out.extend_from_slice(&channels.to_le_bytes());
    out.extend_from_slice(&rate.to_le_bytes());
    out.extend_from_slice(&byte_rate.to_le_bytes());
    out.extend_from_slice(&block_align.to_le_bytes());
    out.extend_from_slice(&opts.format.bits_per_sample().to_le_bytes());

    // data subchunk header (8 bytes)
    out.extend_from_slice(b"data");
    out.extend_from_slice(&data_bytes.to_le_bytes());

    // Deterministic sample payload
    match opts.format {
        WavFormat::Pcm16 => {
            for &s in samples {
                let q = f32_to_i16_pcm(s);
                out.extend_from_slice(&q.to_le_bytes());
            }
        }
        WavFormat::Float32 => {
            for &s in samples {
                let clean = f32_clamp(f32_sanitize(s), -1.0, 1.0);
                out.extend_from_slice(&clean.to_le_bytes());
            }
        }
    }

    Ok(WavBuffer { bytes: out })
}
