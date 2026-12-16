//! A static bucket serves a rateless stream in successively larger checked ranges.
//! Each IBLT frame is split into bounded RLNC generations. A packet checksum turns
//! damage into an erasure, and a single repair packet per generation covers one erasure.
//! The signed bundle remains the authority for segment membership and metadata.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_cas::iblt::{Error, batch_len};
use blaze_ids::crc32c::crc32c;
use blaze_own::{Alloc, Vec};

use crate::rlnc::{Decoder, Packet, Progress, Shape};

#[cfg(feature = "sign")]
use blaze_cas::iblt::{Encoder, encode_batch};
#[cfg(feature = "sign")]
use crate::rlnc::{self, PacketBuffer, RecodeBuffer};

const SOURCES: usize = 8;
const WIDTH: usize = 1024;
const GROUP_BYTES: usize = SOURCES * WIDTH;
const CRC_BYTES: usize = 4;

struct Group {
    count: usize,
    width: usize,
    shape: Shape,
}

impl Group {
    fn new(len: usize) -> Self {
        let count = len.div_ceil(WIDTH);
        let width = len.div_ceil(count);
        let shape = Shape::new(count as u16, width as u16).expect("bounded nonempty group");
        Self { count, width, shape }
    }

    fn slots(&self) -> impl Iterator<Item = usize> + '_ {
        // One all-ones equation repairs any single erased packet in this group.
        core::iter::repeat_n(self.shape.systematic_wire_len() + CRC_BYTES, self.count)
            .chain(core::iter::once(self.shape.recoded_wire_len() + CRC_BYTES))
    }
}

fn groups(len: usize) -> impl Iterator<Item = Group> {
    (0..len).step_by(GROUP_BYTES).map(move |start| Group::new((len - start).min(GROUP_BYTES)))
}

pub(crate) fn frame_len(symbols: usize) -> Result<usize, Error> {
    let len = batch_len(symbols)?;
    let full = Group::new(GROUP_BYTES).slots().sum::<usize>();
    let tail = match len % GROUP_BYTES {
        0 => 0,
        rem => Group::new(rem).slots().sum::<usize>(),
    };
    (len / GROUP_BYTES).checked_mul(full)
        .and_then(|n| n.checked_add(tail))
        .ok_or(Error::Capacity)
}

#[cfg(feature = "sign")]
pub(crate) fn encode_frame(batch: &[u8], out: &mut Vec<u8, Alloc<'_>>) -> Result<(), Error> {
    let mut padded = [0; GROUP_BYTES];
    let mut payload = [0; WIDTH];
    let mut row = [0; SOURCES];
    let mut expanded = [0; SOURCES];
    for (group, bytes) in groups(batch.len()).zip(batch.chunks(GROUP_BYTES)) {
        let source = &mut padded[..group.count * group.width];
        source[..bytes.len()].copy_from_slice(bytes);
        source[bytes.len()..].fill(0);
        let encoder = rlnc::Encoder::new(group.shape, source).map_err(|_| Error::Frame)?;
        let packets = || (0..group.count as u16).map(|index| encoder.systematic(index).expect("group index"));
        let parity = rlnc::recode(group.shape, packets().map(|packet| (1, packet)), RecodeBuffer {
            output: PacketBuffer { row: &mut row[..group.count], payload: &mut payload[..group.width] },
            expanded: &mut expanded[..group.count],
        }).map_err(|_| Error::Frame)?;
        for (packet, slot) in packets().chain(core::iter::once(parity)).zip(group.slots()) {
            out.try_reserve(slot).map_err(|_| Error::Capacity)?;
            let start = out.len();
            out.resize(start + slot, 0);
            let (wire, checksum) = out[start..].split_at_mut(slot - CRC_BYTES);
            packet.encode(wire).map_err(|_| Error::Frame)?;
            checksum.copy_from_slice(&crc32c(wire).to_le_bytes());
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
    for group in groups(len) {
        let mut decoder = Decoder::new(group.shape, alloc).map_err(|_| Error::Capacity)?;
        let mut complete = false;
        for slot_len in group.slots() {
            let (slot, rest) = bytes.split_at_checked(slot_len).ok_or(Error::Frame)?;
            bytes = rest;
            if complete {
                continue;
            }
            let (wire, checksum) = slot.split_at(slot_len - CRC_BYTES);
            if crc32c(wire).to_le_bytes().as_slice() != checksum {
                continue;
            }
            let packet = Packet::decode(group.shape, wire).map_err(|_| Error::Frame)?;
            complete = decoder.push(packet).map_err(|_| Error::Frame)? == Progress::Complete;
        }
        let data = decoder.recovered().ok_or(Error::Incomplete)?;
        batch.extend_from_slice(&data[..data.len().min(len - batch.len())]);
    }
    debug_assert!(bytes.is_empty());
    Ok(batch)
}

/// Include room for both sides to hold disjoint sets the size of the bundle.
pub(crate) fn symbol_limit(segments: usize) -> usize {
    8 * segments.next_power_of_two()
}

pub(crate) fn frame_symbols(at: usize) -> usize {
    at.max(1)
}

#[cfg(feature = "sign")]
pub(crate) fn encode<'a>(keys: &[[u8; 32]], segments: usize, alloc: Alloc<'a>) -> Result<Vec<u8, Alloc<'a>>, Error> {
    let mut encoder = Encoder::new(keys, alloc)?;
    let mut bytes = Vec::new_in(alloc);
    let mut frame = Vec::new_in(alloc);
    let mut batch = Vec::new_in(alloc);
    let mut at = 0;
    while at < symbol_limit(segments) {
        let count = frame_symbols(at);
        frame.clear();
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
