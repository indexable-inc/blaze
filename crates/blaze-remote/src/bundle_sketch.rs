//! A static bucket serves a rateless stream in successively larger checked ranges.
//! Each IBLT frame is split into bounded RLNC generations. A packet checksum turns
//! damage into an erasure, and a single repair packet per generation covers one erasure.
//! The signed bundle remains the authority for segment membership and metadata.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_cas::iblt::{Error, batch_len};
use blaze_ids::crc32c::crc32c;
use blaze_own::{Alloc, Vec};

use crate::bundle::SEGMENTS_MOST;
use crate::rlnc::{Decoder, Packet, Progress, Shape};

#[cfg(feature = "sign")]
use blaze_cas::iblt::{Encoder, encode_batch};
#[cfg(feature = "sign")]
use crate::rlnc::{self, PacketBuffer, RecodeBuffer};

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

impl Group {
    fn new(len: usize) -> Result<Self, Error> {
        if len == 0 || len > GROUP_BYTES {
            return Err(Error::Frame);
        }
        // The group is nonempty, so count its last byte's slot plus one.
        let count = (len - 1) / WIDTH + 1;
        let width = (len - 1) / count + 1;
        let shape = Shape::new(
            u16::try_from(count).map_err(|_| Error::Frame)?,
            u16::try_from(width).map_err(|_| Error::Frame)?,
        ).map_err(|_| Error::Frame)?;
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
pub(crate) fn encode_frame(batch: &[u8], out: &mut Vec<u8, Alloc<'_>>) -> Result<(), Error> {
    if batch.len() > batch_len(FRAME_SYMBOLS_MOST)? {
        return Err(Error::Capacity);
    }
    let mut padded = [0; GROUP_BYTES];
    let mut payload = [0; WIDTH];
    let mut row = [0; SOURCES];
    let mut expanded = [0; SOURCES];
    for bytes in batch.chunks(GROUP_BYTES) {
        let group = Group::new(bytes.len())?;
        let source = padded.get_mut(..group.count * group.width).ok_or(Error::Frame)?;
        source.get_mut(..bytes.len()).ok_or(Error::Frame)?.copy_from_slice(bytes);
        source.get_mut(bytes.len()..).ok_or(Error::Frame)?.fill(0);
        let encoder = rlnc::Encoder::new(group.shape, source).map_err(|_| Error::Frame)?;
        let parity = rlnc::recode(group.shape, encoder.systematics().map(|packet| (1, packet)), RecodeBuffer {
            output: PacketBuffer {
                row: row.get_mut(..group.count).ok_or(Error::Frame)?,
                payload: payload.get_mut(..group.width).ok_or(Error::Frame)?,
            },
            expanded: expanded.get_mut(..group.count).ok_or(Error::Frame)?,
        }).map_err(|_| Error::Frame)?;
        for (packet, slot) in encoder.systematics().chain(core::iter::once(parity)).zip(group.slots()) {
            out.try_reserve(slot).map_err(|_| Error::Capacity)?;
            let start = out.len();
            let end = start.checked_add(packet.wire_len()).ok_or(Error::Capacity)?;
            out.resize(end, 0);
            let wire = out.as_mut_slice().get_mut(start..).ok_or(Error::Frame)?;
            packet.encode(wire).map_err(|_| Error::Frame)?;
            let checksum = crc32c(wire);
            out.extend_from_slice(&checksum.to_le_bytes());
        }
    }
    Ok(())
}

pub(crate) fn decode_frame<'a>(mut bytes: &[u8], symbols: usize, alloc: Alloc<'a>) -> Result<Vec<u8, Alloc<'a>>, Error> {
    let len = batch_len(symbols)?;
    if bytes.len() != frame_len(symbols)? {
        return Err(Error::Frame);
    }
    let mut batch = Vec::try_with_capacity_in(len, alloc).map_err(|_| Error::Capacity)?;
    for start in (0..len).step_by(GROUP_BYTES) {
        let group = Group::new((len - start).min(GROUP_BYTES))?;
        let mut decoder = Decoder::new(group.shape, alloc).map_err(|_| Error::Capacity)?;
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
            let packet = Packet::decode(group.shape, wire).map_err(|_| Error::Frame)?;
            complete = decoder.push(packet).map_err(|_| Error::Frame)? == Progress::Complete;
        }
        let data = decoder.recovered().ok_or(Error::Incomplete)?;
        let take = data.len().min(len - batch.len());
        batch.extend_from_slice(data.get(..take).ok_or(Error::Frame)?);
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
pub(crate) fn encode<'a>(keys: &[[u8; 32]], segments: usize, alloc: Alloc<'a>) -> Result<Vec<u8, Alloc<'a>>, Error> {
    if segments > SEGMENTS_MOST || keys.len() > segments {
        return Err(Error::Capacity);
    }
    let mut encoder = Encoder::new(keys, alloc)?;
    let mut bytes = Vec::new_in(alloc);
    let mut frame = Vec::new_in(alloc);
    let mut batch = Vec::new_in(alloc);
    let mut at = 0;
    while at < symbol_limit(segments) {
        let count = frame_symbols(at);
        frame.clear();
        frame.try_reserve(count).map_err(|_| Error::Capacity)?;
        for _ in 0..count {
            frame.push(encoder.next_symbol()?);
        }
        batch.clear();
        encode_batch(&frame, &mut batch)?;
        encode_frame(&batch, &mut bytes)?;
        at += count;
    }
    Ok(bytes)
}
