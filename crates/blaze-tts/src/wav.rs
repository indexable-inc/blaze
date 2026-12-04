//! Pure `#![no_std]` Deterministic WAV Encoder (`PCM16` & `IEEE Float32`) and Header Parser.
//!
//! Dogfoods [`bstd::audio::Pcm`] for sample-rate and channel metadata, uses explicit
//! [`BrandedAlloc`] allocation with zero stored allocators, zero `std::io`, zero `as` casts,
//! and deterministic IEEE-754 quantization.

use core::alloc::Allocator;

use bstd::audio::Pcm;
use blaze_own::{BrandedAlloc, DropWith, UnmanagedVec};

use crate::{
    TtsError,
    num::{f32_clamp, f32_sanitize, f32_to_i16_pcm, usize_to_u32},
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
pub struct WavBuffer<'id> {
    pub bytes: UnmanagedVec<'id, u8>,
}

impl<'id> WavBuffer<'id> {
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
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.bytes.free(alloc);
    }
}

impl<'id, 'a, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for WavBuffer<'id> {
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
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
        if &bytes[0..4] != b"RIFF" || &bytes[8..12] != b"WAVE" {
            return Err(TtsError::InvalidWavHeader {
                reason: "missing RIFF or WAVE magic",
            });
        }
        if &bytes[12..16] != b"fmt " || &bytes[36..40] != b"data" {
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
        let expected_riff = data_bytes.checked_add(36).ok_or(TtsError::InvalidWavHeader {
            reason: "RIFF chunk size overflow",
        })?;
        if riff_chunk_size != expected_riff {
            return Err(TtsError::InvalidWavHeader {
                reason: "RIFF chunk size does not equal 36 + data_bytes",
            });
        }
        let expected_total = usize::try_from(data_bytes)
            .ok()
            .and_then(|d| d.checked_add(WAV_HEADER_BYTES))
            .ok_or(TtsError::InvalidWavHeader {
                reason: "WAV total size overflow",
            })?;
        if bytes.len() != expected_total {
            return Err(TtsError::InvalidWavHeader {
                reason: "buffer length does not match 44 + data_bytes",
            });
        }

        Ok(Self {
            format,
            pcm: Pcm { rate, channels },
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
        .get(off..off + 2)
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
        .get(off..off + 4)
        .ok_or(TtsError::InvalidWavHeader {
            reason: "truncated u32 header field",
        })?;
    let arr: [u8; 4] = slice.try_into().map_err(|_| TtsError::InvalidWavHeader {
        reason: "invalid u32 header slice",
    })?;
    Ok(u32::from_le_bytes(arr))
}

fn push_slice<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    alloc: &BrandedAlloc<'id, A>,
    bytes: &[u8],
) {
    for &b in bytes {
        out.push(alloc, b);
    }
}

/// Deterministically encodes interleaved `f32` audio samples (`[-1.0, 1.0]`) into a RIFF/WAVE
/// buffer using explicit `alloc`.
pub fn encode_wav<'id, A: Allocator>(
    samples: &[f32],
    opts: WavEncodeOpts,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<WavBuffer<'id>, TtsError> {
    let rate = opts.pcm.rate;
    let channels = opts.pcm.channels;
    if rate == 0 || channels == 0 || channels > 8 {
        return Err(TtsError::InvalidAudioFormat { rate, channels });
    }
    let ch_usize = usize::from(channels);
    if samples.len() % ch_usize != 0 {
        return Err(TtsError::InvalidAudioFormat { rate, channels });
    }

    let bytes_per_sample = opts.format.bytes_per_sample();
    let data_bytes_usize = samples
        .len()
        .checked_mul(bytes_per_sample)
        .ok_or(TtsError::InvalidAudioFormat { rate, channels })?;
    let data_bytes = usize_to_u32(data_bytes_usize)
        .ok_or(TtsError::InvalidAudioFormat { rate, channels })?;
    let riff_chunk_size = data_bytes
        .checked_add(36)
        .ok_or(TtsError::InvalidAudioFormat { rate, channels })?;

    let bps_u16 = u16::try_from(bytes_per_sample)
        .map_err(|_| TtsError::InvalidAudioFormat { rate, channels })?;
    let block_align = channels
        .checked_mul(bps_u16)
        .ok_or(TtsError::InvalidAudioFormat { rate, channels })?;
    let byte_rate = rate
        .checked_mul(u32::from(block_align))
        .ok_or(TtsError::InvalidAudioFormat { rate, channels })?;

    let total_bytes = WAV_HEADER_BYTES
        .checked_add(data_bytes_usize)
        .ok_or(TtsError::InvalidAudioFormat { rate, channels })?;
    let mut out = UnmanagedVec::new();
    out.reserve(alloc, total_bytes);

    // RIFF header (12 bytes)
    push_slice(&mut out, alloc, b"RIFF");
    push_slice(&mut out, alloc, &riff_chunk_size.to_le_bytes());
    push_slice(&mut out, alloc, b"WAVE");

    // fmt subchunk (24 bytes)
    push_slice(&mut out, alloc, b"fmt ");
    push_slice(&mut out, alloc, &16u32.to_le_bytes());
    push_slice(&mut out, alloc, &opts.format.format_tag().to_le_bytes());
    push_slice(&mut out, alloc, &channels.to_le_bytes());
    push_slice(&mut out, alloc, &rate.to_le_bytes());
    push_slice(&mut out, alloc, &byte_rate.to_le_bytes());
    push_slice(&mut out, alloc, &block_align.to_le_bytes());
    push_slice(&mut out, alloc, &opts.format.bits_per_sample().to_le_bytes());

    // data subchunk header (8 bytes)
    push_slice(&mut out, alloc, b"data");
    push_slice(&mut out, alloc, &data_bytes.to_le_bytes());

    // Deterministic sample payload
    match opts.format {
        WavFormat::Pcm16 => {
            for &s in samples {
                let q = f32_to_i16_pcm(s);
                push_slice(&mut out, alloc, &q.to_le_bytes());
            }
        }
        WavFormat::Float32 => {
            for &s in samples {
                let clean = f32_clamp(f32_sanitize(s), -1.0, 1.0);
                let canon = if clean == 0.0 { 0.0_f32 } else { clean };
                push_slice(&mut out, alloc, &canon.to_le_bytes());
            }
        }
    }

    Ok(WavBuffer { bytes: out })
}
