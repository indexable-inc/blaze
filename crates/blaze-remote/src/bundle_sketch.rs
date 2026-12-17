//! A static bucket serves a rateless stream in successively larger checked ranges.
//! Each IBLT frame is split into bounded RLNC generations. A packet checksum turns
//! damage into an erasure, and a single repair packet per generation covers one erasure.
//! The signed bundle remains the authority for segment membership and metadata.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_cas::iblt::{Error, batch_len};
use blaze_ids::crc32c::crc32c;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap};

use crate::bundle::SEGMENTS_MOST;
use crate::rlnc::{self, Decoder, Packet, Progress, Shape};

#[cfg(feature = "sign")]
use blaze_cas::iblt::{Encoder, encode_batch};
#[cfg(feature = "sign")]
use blaze_own::Vec;
#[cfg(feature = "sign")]
use crate::rlnc::{PacketBuffer, RecodeBuffer};

const SOURCES: usize = 8;
const WIDTH: usize = 1024;
const GROUP_BYTES: usize = SOURCES * WIDTH;
const CRC_BYTES: usize = 4;
// The last doubling frame contains half the maximum symbol stream.
const FRAME_SYMBOLS_MOST: usize = symbol_limit(SEGMENTS_MOST) / 2;

struct Group {
    count: usize,
    width: usize,
    shape: Shape,
}

fn coding_error(cause: rlnc::Error) -> Error {
    match cause {
        rlnc::Error::Shape | rlnc::Error::Wire => Error::Frame,
        rlnc::Error::Inconsistent => Error::Corrupt,
        rlnc::Error::Capacity => Error::Capacity,
    }
}

fn capacity(cause: AllocFailure) -> Error {
    match cause {
        AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. } => Error::Capacity,
    }
}

impl Group {
    fn new(len: usize) -> Result<Self, Error> {
        if len == 0 || len > GROUP_BYTES {
            return Err(Error::Frame);
        }
        // The group is nonempty, so count its last byte's slot plus one.
        let count = (len - 1) / WIDTH + 1;
        let width = (len - 1) / count + 1;
        let (Ok(sources), Ok(span)) = (u16::try_from(count), u16::try_from(width)) else {
            return Err(Error::Frame);
        };
        let shape = Shape::new(sources, span).map_err(coding_error)?;
        Ok(Self { count, width, shape })
    }

    fn slots(&self) -> impl Iterator<Item = usize> + '_ {
        // One all-ones equation repairs any single erased packet in this group.
        core::iter::repeat(self.shape.systematic_wire_len() + CRC_BYTES).take(self.count)
            .chain(core::iter::once(self.shape.recoded_wire_len() + CRC_BYTES))
    }
}

pub(crate) fn frame_len(symbols: usize) -> Result<usize, Error> {
    if symbols > FRAME_SYMBOLS_MOST {
        return Err(Error::Capacity);
    }
    let len = batch_len(symbols)?;
    let full = Group::new(GROUP_BYTES)?.slots().sum::<usize>();
    let tail = match len % GROUP_BYTES {
        0 => 0,
        rem => Group::new(rem)?.slots().sum::<usize>(),
    };
    (len / GROUP_BYTES).checked_mul(full)
        .and_then(|n| n.checked_add(tail))
        .ok_or(Error::Capacity)
}

#[cfg(feature = "sign")]
pub(crate) fn encode_frame(
    batch: &[u8],
    mut emit: impl FnMut(&[u8]) -> Result<(), AllocFailure>,
) -> Result<(), Error> {
    if batch.len() > batch_len(FRAME_SYMBOLS_MOST)? {
        return Err(Error::Capacity);
    }
    let mut padded = [0; GROUP_BYTES];
    let mut payload = [0; WIDTH];
    let mut row = [0; SOURCES];
    let mut expanded = [0; SOURCES];
    // A dense row (tag and at most SOURCES coefficients) bounds a systematic header too.
    let mut packet_bytes = [0; 1 + SOURCES + WIDTH];
    for bytes in batch.chunks(GROUP_BYTES) {
        let group = Group::new(bytes.len())?;
        let source = padded.get_mut(..group.count * group.width).ok_or(Error::Frame)?;
        source.get_mut(..bytes.len()).ok_or(Error::Frame)?.copy_from_slice(bytes);
        source.get_mut(bytes.len()..).ok_or(Error::Frame)?.fill(0);
        let encoder = rlnc::Encoder::new(group.shape, source).map_err(coding_error)?;
        let parity = rlnc::recode(group.shape, encoder.systematics().map(|packet| (1, packet)), RecodeBuffer {
            output: PacketBuffer {
                row: row.get_mut(..group.count).ok_or(Error::Frame)?,
                payload: payload.get_mut(..group.width).ok_or(Error::Frame)?,
            },
            expanded: expanded.get_mut(..group.count).ok_or(Error::Frame)?,
        }).map_err(coding_error)?;
        for packet in encoder.systematics().chain(core::iter::once(parity)) {
            let wire = packet_bytes.get_mut(..packet.wire_len()).ok_or(Error::Frame)?;
            packet.encode(wire).map_err(coding_error)?;
            let checksum = crc32c(wire);
            emit(wire).map_err(capacity)?;
            emit(&checksum.to_le_bytes()).map_err(capacity)?;
        }
    }
    Ok(())
}

pub(crate) fn decode_frame<'a>(
    mut bytes: &[u8],
    symbols: usize,
    alloc: Alloc<'a>,
) -> Result<LinearGuard<cap::Vec<u8>, impl FnOnce(cap::Vec<u8>) + 'a>, Error> {
    let len = batch_len(symbols)?;
    if bytes.len() != frame_len(symbols)? {
        return Err(Error::Frame);
    }
    let mut batch = LinearGuard::new(cap::Vec::new(), move |v: cap::Vec<u8>| v.drop_with(alloc));
    with alloc = alloc {
        batch.try_reserve_exact(len).map_err(capacity)?;
    }
    for start in (0..len).step_by(GROUP_BYTES) {
        let group = Group::new((len - start).min(GROUP_BYTES))?;
        let mut decoder = Decoder::new(group.shape, alloc).map_err(coding_error)?;
        let mut complete = false;
        for slot_len in group.slots() {
            let slot = bytes.get(..slot_len).ok_or(Error::Frame)?;
            bytes = bytes.get(slot_len..).ok_or(Error::Frame)?;
            if complete {
                continue;
            }
            let end = slot_len.checked_sub(CRC_BYTES).ok_or(Error::Frame)?;
            let wire = slot.get(..end).ok_or(Error::Frame)?;
            let checksum = slot.get(end..).ok_or(Error::Frame)?;
            if crc32c(wire).to_le_bytes().as_slice() != checksum {
                continue;
            }
            let packet = Packet::decode(group.shape, wire).map_err(coding_error)?;
            complete = decoder.push(packet).map_err(coding_error)? == Progress::Complete;
        }
        let data = decoder.recovered().ok_or(Error::Incomplete)?;
        let take = data.len().min(len - batch.len());
        with alloc = alloc {
            batch.extend_from_slice(data.get(..take).ok_or(Error::Frame)?);
        }
    }
    if !bytes.is_empty() || batch.len() != len {
        return Err(Error::Frame);
    }
    Ok(batch)
}

/// Include room for both sides to hold disjoint sets the size of the bundle.
pub(crate) const fn symbol_limit(segments: usize) -> usize {
    let bounded = if segments > SEGMENTS_MOST { SEGMENTS_MOST } else { segments };
    8 * bounded.next_power_of_two()
}

pub(crate) fn frame_symbols(at: usize) -> usize {
    at.max(1)
}

#[cfg(feature = "sign")]
pub(crate) fn encode(
    keys: &[[u8; 32]],
    segments: usize,
    alloc: Alloc<'_>,
    mut emit: impl FnMut(&[u8]) -> Result<(), AllocFailure>,
) -> Result<(), Error> {
    if segments > SEGMENTS_MOST || keys.len() > segments {
        return Err(Error::Capacity);
    }
    let mut encoder = Encoder::new(keys, alloc)?;
    let mut frame = LinearGuard::new(cap::Vec::new(), |v: cap::Vec<blaze_cas::iblt::CodedSymbol>| v.drop_with(alloc));
    let mut batch = Vec::new_in(alloc);
    let mut at = 0;
    while at < symbol_limit(segments) {
        let count = frame_symbols(at);
        frame.clear();
        with alloc = alloc {
            frame.try_reserve(count).map_err(capacity)?;
            for _ in 0..count {
                frame.push(encoder.next_symbol()?);
            }
        }
        batch.clear();
        encode_batch(frame.as_slice(), &mut batch)?;
        encode_frame(&batch, &mut emit)?;
        at += count;
    }
    Ok(())
}
