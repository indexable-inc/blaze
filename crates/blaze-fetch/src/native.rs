//! A pinned native input's archive (docs/plan/design/native-inputs.md, D232) into a record:
//! the pin's size and SHA-256 checked on the whole archive before a byte of it is decoded
//! ([`verify`], whose [`Verified`] is the only way into [`record_in`], rule 74), then decoded
//! and read as tar under [`Limits`], every entry placed by the one rule a `.crate`'s are
//! ([`crate::unpack::place`]: under the pin's `top` folder when it names one, no absolute path,
//! no `..`, no link out, no hard link), into a [`pack::Kind::Tree`] record whose source is the
//! archive's SHA-256. Last, the record's tree digest is compared to the pin's: a pin whose
//! tree is still `PENDING` is refused, saying the digest to pin.
//!
//! The record is content-addressed like every other: a caller stores it under
//! [`unit_key`], which is a function of the archive's SHA-256 alone (nothing of the machine),
//! and a script's key holds the record's tree digest. Pure: bytes in, a record or a refusal
//! out. The download is the driver's (an `Effect::Http` of [`url_in`], bounded by the pin's
//! size).
//!
//! Formats, by the archive name's suffix: `.tar`, `.tar.gz`/`.tgz` (blaze-deflate, inflated a
//! piece at a time), `.tar.bz2` (blaze-bzip2, decoded a piece at a time in one block's memory)
//! and `.tar.zst` (blaze-zstd). `.tar.xz` is refused naming the decoder the tree does not have
//! yet (native-inputs.md, "Open").

#![blaze::sans_io]

use blaze_deflate::{GzipDecoder, Limits as Inflate};
use blaze_ids::{ContentId, Hasher};
use blaze_manifest::native::{Archive, TreePin};
use blaze_own::{Alloc, AllocFailure, String, Vec};
use blaze_tar::{Event, Links, Reader};
use blaze_text::{Put, PutDisplay as _, Show, Writes as _};

use crate::pack::{self, Builder, PackRefused, PackView, Sink};
use crate::unpack::{self, Made, PIECE, UnpackError};

/// Every bound of a native input's unpacking (rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Limits {
    /// The largest archive a pin may name: past it the pin is refused before anything is
    /// fetched.
    pub most_archive: u64,
    /// The record's files (count, bytes, path length).
    pub pack: pack::Limits,
    /// Bytes of the decoded tar.
    pub most_unpacked: u64,
    /// Decoded bytes per archive byte: past it, a bomb.
    pub most_ratio: u64,
}

impl Limits {
    /// For real distributions: CEF's minimal macOS archive is 135 MB and about 400 MB unpacked,
    /// a clang/LLVM release about 1.5 GB and 8 GB unpacked; a million files, 4 KiB paths.
    pub const REAL: Limits = Limits {
        most_archive: 4 << 30,
        pack: pack::Limits { most_files: 1 << 20, most_bytes: 16 << 30, most_path: 4096 },
        most_unpacked: 16 << 30,
        most_ratio: 1032,
    };
}

/// The archive's format, by its name's suffix.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Format {
    Tar,
    TarGz,
    TarBz2,
    TarZst,
}

impl Format {
    /// The format `name` is, or why it cannot be read.
    pub fn of(name: &str) -> Result<Format, NativeError> {
        match () {
            () if name.ends_with(".tar.gz") || name.ends_with(".tgz") => Ok(Format::TarGz),
            () if name.ends_with(".tar.zst") => Ok(Format::TarZst),
            () if name.ends_with(".tar") => Ok(Format::Tar),
            () if name.ends_with(".tar.bz2") => Ok(Format::TarBz2),
            () if name.ends_with(".tar.xz") => Err(NativeError::NoDecoder { format: "xz", piece: "an xz/LZMA2 decoder crate (blaze-xz) beside blaze-deflate" }),
            () => Err(NativeError::UnknownFormat),
        }
    }
}

/// Why a native input's archive made no record.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum NativeError {
    /// The pin names an archive larger than [`Limits::most_archive`].
    TooBig { pinned: u64, most: u64 },
    /// The bytes fetched are not the pin's size.
    Size { pinned: u64, got: u64 },
    /// The bytes fetched do not hash to the pin's SHA-256.
    Digest { pinned: [u8; 32], got: [u8; 32] },
    /// A format the tree has no decoder for: which, and the piece that would add it.
    NoDecoder { format: &'static str, piece: &'static str },
    /// The name ends in none of `.tar`, `.tar.gz`, `.tgz`, `.tar.zst`, `.tar.bz2`, `.tar.xz`.
    UnknownFormat,
    /// Bytes after the one gzip member, or the zstd frames.
    After { extra: u64 },
    Zstd(blaze_zstd::ZstdError),
    /// The bzip2 streams refused (bytes after the last stream among the causes).
    Bzip2(blaze_bzip2::Bzip2Error),
    Unpack(UnpackError),
    /// The tree unpacked is not the one pinned.
    Tree { pinned: [u8; 32], got: [u8; 32] },
    /// The pin's tree is `PENDING`: the digest computed, to be pinned after a person checks it.
    TreePending { got: [u8; 32] },
    Alloc(AllocFailure),
}

fn hex(out: &mut (impl Put + ?Sized), bytes: &[u8; 32]) {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    for byte in bytes {
        out.byte(DIGITS[usize::from(byte >> 4)]).byte(DIGITS[usize::from(byte & 15)]);
    }
}

impl Show for NativeError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            NativeError::TooBig { pinned, most } => {
                out.str("the pin names an archive of ").int(*pinned).str(" bytes, past the most a native input may be (").int(*most).str(")");
            }
            NativeError::Size { pinned, got } => {
                out.str("the archive is ").int(*got).str(" bytes, the pin says ").int(*pinned).str(": refused before its digest or a byte of it is read");
            }
            NativeError::Digest { pinned, got } => {
                out.str("the archive's SHA-256 is ");
                hex(out, got);
                out.str(", the pin says ");
                hex(out, pinned);
                out.str(": refused before a byte of it is unpacked");
            }
            NativeError::NoDecoder { format, piece } => {
                out.str("the archive is ").str(format).str("-compressed, which blaze cannot decode yet: the missing piece is ").str(piece);
            }
            NativeError::UnknownFormat => _ = out.str("the archive's name ends in none of .tar, .tar.gz, .tgz, .tar.zst, .tar.bz2, .tar.xz"),
            NativeError::After { extra } => _ = out.int(*extra).str(" bytes after the archive's compressed stream"),
            NativeError::Zstd(e) => _ = out.str("zstd: ").put_display(e),
            NativeError::Bzip2(e) => _ = out.show(e),
            NativeError::Unpack(e) => _ = out.show(e),
            NativeError::Tree { pinned, got } => {
                out.str("the unpacked tree's digest is ");
                hex(out, got);
                out.str(", the pin says ");
                hex(out, pinned);
            }
            NativeError::TreePending { got } => {
                out.str("the pin's tree is PENDING; the unpacked tree's digest is ");
                hex(out, got);
                out.str(" (check what it holds, then pin it as the archive's \"tree\")");
            }
            NativeError::Alloc(e) => _ = out.put_display(e),
        }
    }
}

/// The domain of [`unit_key`].
pub const NATIVE_DOMAIN: &str = "blaze-fetch: a native input's files, pack v5";

/// The record's key in the store: the archive's SHA-256 under a domain of its own, so a native
/// input is one record for anyone who pins the same bytes (rule 21: no path, host or time).
pub fn unit_key(sha256: &[u8; 32]) -> ContentId {
    Hasher::new(NATIVE_DOMAIN).part(sha256).finish()
}

/// The archive's URL: `release` then the name percent-encoded (`+` as `%2B`), into `alloc`.
pub fn url_in<'a>(release: &str, name: &str, alloc: Alloc<'a>) -> Result<String<Alloc<'a>>, AllocFailure> {
    let mut url = String::new_in(alloc);
    url.try_reserve(release.len() + name.len() * 3)?;
    url.push_str(release);
    for byte in name.bytes() {
        match byte {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'.' | b'_' | b'~' => url.push(char::from(byte)),
            _ => {
                const DIGITS: &[u8; 16] = b"0123456789ABCDEF";
                url.push('%');
                url.push(char::from(DIGITS[usize::from(byte >> 4)]));
                url.push(char::from(DIGITS[usize::from(byte & 15)]));
            }
        }
    }
    Ok(url)
}

/// A pin's archive checked against `limits` before anything is fetched: the most a download of
/// it may take is its pinned size.
pub fn admit(archive: &Archive<'_>, limits: &Limits) -> Result<Format, NativeError> {
    if archive.size > limits.most_archive {
        return Err(NativeError::TooBig { pinned: archive.size, most: limits.most_archive });
    }
    Format::of(archive.name.as_str())
}

/// Bytes whose size and SHA-256 are the pin's: made only by [`verify`].
pub struct Verified<'b> {
    bytes: &'b [u8],
    sha256: [u8; 32],
    format: Format,
}

impl Verified<'_> {
    pub fn sha256(&self) -> &[u8; 32] {
        &self.sha256
    }
}

/// `bytes` checked against `archive`'s pin: its format and limit ([`admit`]), then its exact
/// length, then its SHA-256. Nothing of it is decoded here.
pub fn verify<'b>(bytes: &'b [u8], archive: &Archive<'_>, limits: &Limits) -> Result<Verified<'b>, NativeError> {
    let format = admit(archive, limits)?;
    let got = bytes.len() as u64;
    if got != archive.size {
        return Err(NativeError::Size { pinned: archive.size, got });
    }
    let sha256 = blaze_sha256::digest(bytes);
    if sha256 != archive.sha256 {
        return Err(NativeError::Digest { pinned: archive.sha256, got: sha256 });
    }
    Ok(Verified { bytes, sha256, format })
}

/// The tar of a native input, read into a builder piece by piece.
struct TarInto<'a, 't, S: Sink> {
    reader: Reader<Alloc<'a>>,
    builder: Builder<'a, S>,
    top: Option<&'t str>,
    keeping: bool,
    ended: bool,
}

impl<S: Sink> TarInto<'_, '_, S> {
    fn take(&mut self, mut bytes: &[u8]) -> Result<(), NativeError> {
        while !self.ended && !bytes.is_empty() {
            let step = self.reader.step(bytes).map_err(|e| NativeError::Unpack(UnpackError::Tar(e)))?;
            bytes = &bytes[step.consumed..];
            match step.event {
                None => break,
                Some(Event::End) => self.ended = true,
                Some(Event::Data { bytes: data, .. }) => {
                    if self.keeping {
                        self.builder.append(data).map_err(|e| NativeError::Unpack(UnpackError::Pack(e)))?;
                    }
                }
                Some(Event::Entry(entry)) => self.keeping = unpack::place(&mut self.builder, &entry, self.top).map_err(NativeError::Unpack)?,
            }
        }
        Ok(())
    }
}

/// The record of a verified native archive, written into `out`, its tree compared to the
/// pin's.
pub fn record_in<'a, S: Sink>(
    verified: Verified<'_>,
    archive: &Archive<'_>,
    limits: &Limits,
    out: S,
    alloc: Alloc<'a>,
) -> Result<(S, Made), NativeError> {
    let bytes = verified.bytes;
    let most_unpacked = limits.most_unpacked.min((bytes.len() as u64).saturating_mul(limits.most_ratio));
    let tar_limits = blaze_tar::Limits {
        most_path: u32::from(limits.pack.most_path),
        most_meta: 64 << 10,
        most_entry: limits.pack.most_bytes,
        most_total: most_unpacked,
        most_entries: limits.pack.most_files.saturating_mul(2).saturating_add(64),
        links: Links::Inside,
    };
    let builder = Builder::with_sink(pack::Kind::Tree, verified.sha256, limits.pack, archive.size, out, alloc)
        .map_err(|e| NativeError::Unpack(UnpackError::Pack(e)))?;
    let mut into = TarInto { reader: Reader::new_in(tar_limits, alloc), builder, top: archive.top.as_ref().map(|top| top.as_str()), keeping: false, ended: false };
    match verified.format {
        Format::Tar => into.take(bytes)?,
        Format::TarGz => {
            let inflate = Inflate { most_out: most_unpacked, most_ratio: limits.most_ratio, most_header: 4096 };
            let mut gzip = GzipDecoder::new_in(inflate, alloc);
            let mut piece: Vec<u8, Alloc<'a>> = Vec::new_in(alloc);
            let mut fed_at = 0usize;
            loop {
                piece.clear();
                let input = &bytes[fed_at..(fed_at + PIECE).min(bytes.len())];
                let fed = gzip.feed(input, &mut piece).map_err(|e| NativeError::Unpack(UnpackError::Gzip(e)))?;
                fed_at += fed.consumed;
                into.take(&piece)?;
                if fed.done || input.is_empty() {
                    break;
                }
            }
            gzip.finish().map_err(|e| NativeError::Unpack(UnpackError::Gzip(e)))?;
            let extra = bytes.len() as u64 - gzip.stream_len();
            if extra != 0 {
                return Err(NativeError::After { extra });
            }
        }
        Format::TarBz2 => {
            // A piece at a time: the decoder holds one block (at most 3.6 MB at level 9), the
            // piece is the tar reader's next bytes. Bytes after the last stream are refused by
            // the decoder (no `BZh` where a next stream would start).
            let limits = blaze_bzip2::Limits { most_level: 9, most_out: most_unpacked };
            let mut bzip2 = blaze_bzip2::Decoder::new(blaze_bzip2::DecoderOpts { alloc, limits });
            let mut piece: Vec<u8, Alloc<'a>> = Vec::new_in(alloc);
            piece.try_reserve_exact(PIECE).map_err(NativeError::Alloc)?;
            piece.resize(PIECE, 0);
            let mut fed_at = 0usize;
            // Bounded: a pass that stops for room wrote a whole piece, counted against
            // `most_unpacked`; any other pass took the rest of the input.
            loop {
                let step = bzip2.step(bytes.get(fed_at..).unwrap_or(&[]), piece.as_mut_slice()).map_err(NativeError::Bzip2)?;
                fed_at += step.consumed;
                if let Err(err) = into.take(piece.get(..step.produced).unwrap_or(&[])) {
                    // `blaze_bzip2` verifies a block's CRC only once the block's last byte leaves
                    // `State::Output`. If `into.take` rejected bytes from an in-progress block,
                    // drain that single block (with zero new input) so a corrupt bzip2 block
                    // surfaces as `NativeError::Bzip2` rather than a downstream tar error.
                    match step.status {
                        blaze_bzip2::Status::OutputFull => loop {
                            let drain = bzip2.step(&[], piece.as_mut_slice()).map_err(NativeError::Bzip2)?;
                            if drain.status != blaze_bzip2::Status::OutputFull {
                                break;
                            }
                        },
                        blaze_bzip2::Status::NeedsInput => {
                            bzip2.finish().map_err(NativeError::Bzip2)?;
                        }
                        blaze_bzip2::Status::Done => {}
                    }
                    return Err(err);
                }
                match step.status {
                    blaze_bzip2::Status::OutputFull => {}
                    blaze_bzip2::Status::NeedsInput | blaze_bzip2::Status::Done => break,
                }
            }
            bzip2.finish().map_err(NativeError::Bzip2)?;
        }
        Format::TarZst => {
            // Whole, under the bound: a streaming zstd reader is the "Open" piece of the spec
            // for archives whose tar does not fit the task's frame.
            let zstd = blaze_zstd::ZstdLimits {
                most_output_bytes: usize::try_from(most_unpacked).unwrap_or(usize::MAX),
                most_window_bytes: 128 << 20,
                most_frames: 1_024,
            };
            let tar = blaze_zstd::decompress_in(bytes, zstd, alloc).map_err(NativeError::Zstd)?;
            into.take(&tar)?;
        }
    }
    into.reader.finish().map_err(|e| NativeError::Unpack(UnpackError::Tar(e)))?;
    let (files, unpacked) = into.builder.counts();
    let record = into.builder.finish().map_err(|e| NativeError::Unpack(UnpackError::Pack(e)))?;
    let view = PackView::open(record.bytes()).map_err(|e: PackRefused| NativeError::Unpack(UnpackError::Pack(e)))?;
    let got = view.tree().0;
    match archive.tree {
        TreePin::Pending => return Err(NativeError::TreePending { got }),
        TreePin::Blake3(pinned) if pinned != got => return Err(NativeError::Tree { pinned, got }),
        TreePin::Blake3(_) => {}
    }
    Ok((record, Made { files, bytes: unpacked, cache: None }))
}

#[cfg(test)]
mod tests;
