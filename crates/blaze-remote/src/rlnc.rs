//! Systematic random linear network coding over GF(2^8).
//!
//! A generation's exact shape and identity are supplied by the enclosing protocol. Peers
//! must use the same ordered sources for a generation. Coding provides erasure recovery.
//! The enclosing protocol authenticates the recovered bytes.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::fmt;

use blaze_ids::b3;
use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, replace_linear};

const SYSTEMATIC_HEADER: usize = 3;
const SEEDED_HEADER: usize = 17;

/// Multiply modulo x^8 + x^4 + x^3 + x^2 + 1.
#[inline]
pub fn multiply(left: u8, right: u8) -> u8 {
    let mut product = 0u8;
    for bit in (0..8).rev() {
        product = (product << 1) ^ (0x1d & 0u8.wrapping_sub(product >> 7));
        product ^= left & 0u8.wrapping_sub((right >> bit) & 1);
    }
    product
}

pub fn inverse(value: u8) -> Option<u8> {
    if value == 0 {
        return None;
    }
    let mut square = value;
    let mut power = 1;
    // a^254 = a^(2+4+8+16+32+64+128).
    for _ in 0..7 {
        square = multiply(square, square);
        power = multiply(power, square);
    }
    Some(power)
}

fn multiply_add(dst: &mut [u8], src: &[u8], factor: u8) {
    match factor {
        0 => {}
        1 => dst.iter_mut().zip(src).for_each(|(dst, &src)| *dst ^= src),
        _ => dst.iter_mut().zip(src).for_each(|(dst, &src)| *dst ^= multiply(src, factor)),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    Shape,
    Wire,
    Capacity,
    Inconsistent,
}

impl fmt::Display for Error {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(match self {
            Self::Shape => "RLNC generation shape mismatch",
            Self::Wire => "invalid RLNC packet",
            Self::Capacity => "RLNC allocation capacity exceeded",
            Self::Inconsistent => "inconsistent RLNC equations",
        })
    }
}

impl core::error::Error for Error {}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Shape {
    sources: usize,
    width: usize,
}

impl Shape {
    pub fn new(sources: u16, width: u16) -> Result<Self, Error> {
        if sources == 0 || width == 0 {
            return Err(Error::Shape);
        }
        Ok(Self { sources: usize::from(sources), width: usize::from(width) })
    }

    pub(crate) fn systematic_wire_len(self) -> usize {
        SYSTEMATIC_HEADER + self.width
    }

    pub(crate) fn recoded_wire_len(self) -> usize {
        1 + self.sources + self.width
    }
}

/// Use different seeds across peers. IDs 0 through K-1 name the systematic prefix.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Sequence {
    pub seed: u64,
    pub packet_id: u64,
}

impl Sequence {
    fn expand(self, out: &mut [u8]) {
        let mut hash = b3::Hasher::new_derive_key("blaze remote RLNC coefficients 1");
        hash.update(&self.seed.to_le_bytes());
        hash.update(&self.packet_id.to_le_bytes());
        hash.finalize_xof().fill(out);
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Coefficients<'a> {
    Systematic(u16),
    Seeded(Sequence),
    Dense(&'a [u8]),
}

impl Coefficients<'_> {
    fn expand(self, out: &mut [u8]) -> Result<(), Error> {
        match self {
            Self::Systematic(index) => {
                out.fill(0);
                *out.get_mut(usize::from(index)).ok_or(Error::Shape)? = 1;
            }
            Self::Seeded(sequence) => sequence.expand(out),
            Self::Dense(row) => out.copy_from_slice(row),
        }
        Ok(())
    }

    fn wire_len(self) -> usize {
        match self {
            Self::Systematic(_) => SYSTEMATIC_HEADER,
            Self::Seeded(_) => SEEDED_HEADER,
            Self::Dense(row) => 1 + row.len(),
        }
    }
}

/// One equation and its coded payload. The wire carries a tag, the coefficient descriptor,
/// then the fixed-width payload. Systematic and seeded descriptors omit the expanded row.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Packet<'a> {
    shape: Shape,
    coefficients: Coefficients<'a>,
    payload: &'a [u8],
}

impl<'a> Packet<'a> {
    pub fn wire_len(self) -> usize {
        self.coefficients.wire_len() + self.shape.width
    }

    pub fn encode(self, out: &mut [u8]) -> Result<(), Error> {
        if out.len() != self.wire_len() {
            return Err(Error::Wire);
        }
        let len = self.coefficients.wire_len();
        let header = out.get_mut(..len).ok_or(Error::Wire)?;
        let (tag, fields) = header.split_first_mut().ok_or(Error::Wire)?;
        match self.coefficients {
            Coefficients::Systematic(index) => {
                *tag = 0;
                fields.copy_from_slice(&index.to_le_bytes());
            }
            Coefficients::Seeded(sequence) => {
                *tag = 1;
                fields.get_mut(..8).ok_or(Error::Wire)?.copy_from_slice(&sequence.seed.to_le_bytes());
                fields.get_mut(8..).ok_or(Error::Wire)?.copy_from_slice(&sequence.packet_id.to_le_bytes());
            }
            Coefficients::Dense(row) => {
                *tag = 2;
                fields.copy_from_slice(row);
            }
        }
        out.get_mut(len..).ok_or(Error::Wire)?.copy_from_slice(self.payload);
        Ok(())
    }

    pub fn decode(shape: Shape, bytes: &'a [u8]) -> Result<Self, Error> {
        let header_len = bytes.len().checked_sub(shape.width).ok_or(Error::Wire)?;
        let header = bytes.get(..header_len).ok_or(Error::Wire)?;
        let payload = bytes.get(header_len..).ok_or(Error::Wire)?;
        let coefficients = match header {
            [0, lo, hi] => {
                let index = u16::from_le_bytes([*lo, *hi]);
                if usize::from(index) >= shape.sources {
                    return Err(Error::Wire);
                }
                Coefficients::Systematic(index)
            }
            [1, seed @ ..] if seed.len() == SEEDED_HEADER - 1 => {
                let sequence = Sequence {
                    seed: crate::wire::u64_at(seed, 0).ok_or(Error::Wire)?,
                    packet_id: crate::wire::u64_at(seed, 8).ok_or(Error::Wire)?,
                };
                if sequence.packet_id < crate::wide(shape.sources) {
                    return Err(Error::Wire);
                }
                Coefficients::Seeded(sequence)
            }
            [2, row @ ..] if row.len() == shape.sources => Coefficients::Dense(row),
            _ => return Err(Error::Wire),
        };
        Ok(Self { shape, coefficients, payload })
    }
}

pub struct Encoder<'a> {
    shape: Shape,
    sources: &'a [u8],
}

impl<'a> Encoder<'a> {
    /// Sources are concatenated in generation order, each exactly one packet wide.
    pub fn new(shape: Shape, sources: &'a [u8]) -> Result<Self, Error> {
        if shape.sources.checked_mul(shape.width) != Some(sources.len()) {
            return Err(Error::Shape);
        }
        Ok(Self { shape, sources })
    }

    pub fn systematic(&self, index: u16) -> Result<Packet<'a>, Error> {
        self.systematics().nth(usize::from(index)).ok_or(Error::Shape)
    }

    pub(crate) fn systematics(&self) -> impl Iterator<Item = Packet<'a>> + '_ {
        let shape = self.shape;
        // Encoder::new checked exactly shape.sources chunks, at most u16::MAX.
        (0..u16::MAX).zip(self.sources.chunks_exact(shape.width)).map(move |(index, payload)| Packet {
            shape,
            coefficients: Coefficients::Systematic(index),
            payload,
        })
    }

    /// Scratch is needed only for repairs. The first K IDs borrow the original bytes.
    pub fn packet<'b>(&'b self, sequence: Sequence, scratch: PacketBuffer<'b>) -> Result<Packet<'b>, Error> {
        if let Ok(index) = u16::try_from(sequence.packet_id) {
            if usize::from(index) < self.shape.sources {
                return self.systematic(index);
            }
        }
        let PacketBuffer { row, payload } = scratch;
        if row.len() != self.shape.sources || payload.len() != self.shape.width {
            return Err(Error::Shape);
        }
        sequence.expand(row);
        payload.fill(0);
        for (&weight, source) in row.iter().zip(self.sources.chunks_exact(self.shape.width)) {
            multiply_add(payload, source, weight);
        }
        Ok(Packet { shape: self.shape, coefficients: Coefficients::Seeded(sequence), payload })
    }
}

pub struct PacketBuffer<'a> {
    pub row: &'a mut [u8],
    pub payload: &'a mut [u8],
}

/// Form a weighted equation from packets already available, without recovering their sources.
pub fn recode<'a, 'p>(
    shape: Shape,
    packets: impl IntoIterator<Item = (u8, Packet<'p>)>,
    mix: RecodeBuffer<'a, '_>,
) -> Result<Packet<'a>, Error> {
    let RecodeBuffer { output: PacketBuffer { row, payload }, expanded } = mix;
    if row.len() != shape.sources || payload.len() != shape.width || expanded.len() != shape.sources {
        return Err(Error::Shape);
    }
    row.fill(0);
    payload.fill(0);
    for (weight, packet) in packets {
        if packet.shape != shape {
            return Err(Error::Shape);
        }
        match packet.coefficients {
            Coefficients::Systematic(index) => *row.get_mut(usize::from(index)).ok_or(Error::Shape)? ^= weight,
            Coefficients::Dense(source) => multiply_add(row, source, weight),
            Coefficients::Seeded(sequence) => {
                sequence.expand(expanded);
                multiply_add(row, expanded, weight);
            }
        }
        multiply_add(payload, packet.payload, weight);
    }
    Ok(Packet { shape, coefficients: Coefficients::Dense(row), payload })
}

pub struct RecodeBuffer<'a, 's> {
    pub output: PacketBuffer<'a>,
    pub expanded: &'s mut [u8],
}

#[must_use]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Progress {
    Independent,
    Dependent,
    Complete,
}

pub struct Decoder<'a> {
    shape: Shape,
    rank: usize,
    mixed: bool,
    alloc: Alloc<'a>,
    rows: Vec<u8>,
    data: Vec<u8>,
    scratch: Vec<u8>,
}

impl Drop for Decoder<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.scratch, Vec::new()).drop_with(self.alloc);
        replace_linear(&mut self.data, Vec::new()).drop_with(self.alloc);
        replace_linear(&mut self.rows, Vec::new()).drop_with(self.alloc);
    }
}

fn zeroed(len: usize) -> Result<Vec<u8>, Error> using alloc: Alloc<'_> {
    Vec::try_from_elem(0, len).map_err(|cause| match cause {
        AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. } => Error::Capacity,
    })
}

impl<'a> Decoder<'a> {
    /// Refuse generations requiring more than 64 MiB of decoder working memory.
    /// Enforce the combined budget before zeroing even the first matrix.
    pub fn new(shape: Shape, alloc: Alloc<'a>) -> Result<Self, Error> {
        let rows = shape.sources.checked_mul(shape.sources).ok_or(Error::Capacity)?;
        let data = shape.sources.checked_mul(shape.width).ok_or(Error::Capacity)?;
        let scratch = shape.sources.checked_add(shape.width).ok_or(Error::Capacity)?;
        let bytes = rows.checked_add(data).and_then(|n| n.checked_add(scratch)).ok_or(Error::Capacity)?;
        if bytes > 64 * 1024 * 1024 {
            return Err(Error::Capacity);
        }
        with alloc = alloc {
            let rows = LinearGuard::new(zeroed(rows)?, |v| v.drop_with(alloc));
            let data = LinearGuard::new(zeroed(data)?, |v| v.drop_with(alloc));
            let scratch = zeroed(scratch)?;
            Ok(Self {
                shape,
                rank: 0,
                mixed: false,
                alloc,
                rows: LinearGuard::dismiss(rows),
                data: LinearGuard::dismiss(data),
                scratch,
            })
        }
    }

    pub fn rank(&self) -> usize {
        self.rank
    }

    pub fn recovered(&self) -> Option<&[u8]> {
        (self.rank == self.shape.sources).then_some(self.data.as_slice())
    }

    pub fn push(&mut self, packet: Packet<'_>) -> Result<Progress, Error> {
        if packet.shape != self.shape {
            return Err(Error::Shape);
        }
        let Shape { sources, width } = self.shape;
        if let (false, Coefficients::Systematic(index)) = (self.mixed, packet.coefficients) {
            let pivot = usize::from(index);
            let diagonal = pivot * sources + pivot;
            let data = self.data.chunks_exact_mut(width).nth(pivot).ok_or(Error::Shape)?;
            let entry = self.rows.as_mut_slice().get_mut(diagonal).ok_or(Error::Shape)?;
            if *entry != 0 {
                return if data == packet.payload { Ok(Progress::Dependent) } else { Err(Error::Inconsistent) };
            }
            *entry = 1;
            data.copy_from_slice(packet.payload);
            return self.advance();
        }

        // Keep both work buffers in one allocation. A larger-first layout
        // yields exactly two disjoint chunks, even for unequal widths.
        let mut chunks = self.scratch.chunks_mut(sources.max(width));
        let first = chunks.next().ok_or(Error::Shape)?;
        let second = chunks.next().ok_or(Error::Shape)?;
        let (row, payload) = if sources >= width { (first, second) } else { (second, first) };
        packet.coefficients.expand(row)?;
        payload.copy_from_slice(packet.payload);
        for (pivot, (stored, data)) in self.rows.chunks_exact_mut(sources).zip(self.data.chunks_exact_mut(width)).enumerate() {
            let tail = row.get_mut(pivot..).ok_or(Error::Shape)?;
            let factor = *tail.first().ok_or(Error::Shape)?;
            if factor == 0 {
                continue;
            }
            let stored = stored.get_mut(pivot..).ok_or(Error::Shape)?;
            if *stored.first().ok_or(Error::Shape)? != 0 {
                multiply_add(tail, stored, factor);
                multiply_add(payload, data, factor);
                continue;
            }
            let reciprocal = inverse(factor).ok_or(Error::Inconsistent)?;
            multiply_add(stored, tail, reciprocal);
            multiply_add(data, payload, reciprocal);
            self.mixed = true;
            return self.advance();
        }
        if payload.iter().any(|&byte| byte != 0) {
            return Err(Error::Inconsistent);
        }
        Ok(Progress::Dependent)
    }

    fn advance(&mut self) -> Result<Progress, Error> {
        self.rank += 1;
        let Shape { sources, width } = self.shape;
        if self.rank < sources {
            return Ok(Progress::Independent);
        }
        if self.mixed {
            for (pivot, row) in self.rows.chunks_exact_mut(sources).enumerate().rev() {
                let mut later = self.data.chunks_exact_mut(width);
                let data = later.nth(pivot).ok_or(Error::Shape)?;
                for (factor, source) in row.iter_mut().skip(pivot + 1).zip(later) {
                    multiply_add(data, source, *factor);
                    *factor = 0;
                }
            }
        }
        Ok(Progress::Complete)
    }
}

#[cfg(test)]
mod tests {
    use super::{Coefficients, Decoder, Encoder, Error, Packet, PacketBuffer, Progress, RecodeBuffer, Sequence, Shape, inverse, multiply, recode};
    use blaze_ids::b3;
    use blaze_own::Alloc;

    fn alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    fn source_bytes(out: &mut [u8], seed: u64) {
        let mut hash = b3::Hasher::new_derive_key("blaze remote RLNC test data");
        hash.update(&seed.to_le_bytes());
        hash.finalize_xof().fill(out);
    }

    fn polynomial_product(left: u8, right: u8) -> u8 {
        let mut product = 0u16;
        for bit in 0..8 {
            if right & (1 << bit) != 0 {
                product ^= u16::from(left) << bit;
            }
        }
        for bit in (8..15).rev() {
            if product & (1 << bit) != 0 {
                product ^= 0x11d << (bit - 8);
            }
        }
        u8::try_from(product).expect("reduced GF(256) polynomial")
    }

    #[test]
    fn rlnc_gf256_laws_and_every_inverse() {
        assert_eq!(inverse(0), None);
        for a in 0u8..=255 {
            assert_eq!(multiply(a, 0), 0);
            assert_eq!(multiply(a, 1), a);
            if let Some(reciprocal) = inverse(a) {
                assert_ne!(a, 0);
                assert_eq!(multiply(a, reciprocal), 1);
            } else {
                assert_eq!(a, 0);
            }
            for b in 0u8..=255 {
                let c = a.rotate_left(3) ^ b.wrapping_mul(123);
                let ab = multiply(a, b);
                assert_eq!(ab, polynomial_product(a, b));
                assert_eq!(ab, multiply(b, a));
                assert_eq!(multiply(ab, c), multiply(a, multiply(b, c)));
                assert_eq!(multiply(a, b ^ c), ab ^ multiply(a, c));
            }
        }
    }

    #[test]
    fn rlnc_systematic_path_needs_no_repair_or_encoder_scratch() {
        let shape = Shape::new(4, 17).unwrap();
        let mut original = [0; 68];
        source_bytes(&mut original, 42);
        let encoder = Encoder::new(shape, &original).unwrap();
        let mut decoder = Decoder::new(shape, alloc()).unwrap();

        for (arrived, index) in [3u16, 0, 2, 1].into_iter().enumerate() {
            let packet = encoder.packet(Sequence { seed: 42, packet_id: u64::from(index) }, PacketBuffer {
                row: &mut [], payload: &mut [],
            }).unwrap();
            let offset = usize::from(index) * shape.width;
            assert_eq!(packet.payload.as_ptr(), original[offset..].as_ptr());
            assert_eq!(packet.coefficients, Coefficients::Systematic(index));
            assert_eq!(decoder.push(packet).unwrap(), if arrived == 3 { Progress::Complete } else { Progress::Independent });
            assert_eq!(decoder.rank(), arrived + 1);
            assert_eq!(decoder.push(packet).unwrap(), Progress::Dependent);
            assert_eq!(decoder.rank(), arrived + 1);
        }
        assert!(!decoder.mixed);
        assert_eq!(decoder.recovered(), Some(original.as_slice()));
    }

    #[test]
    fn rlnc_recovers_every_byte_under_thirty_percent_loss() {
        const WIDTH: usize = 71;
        for k in [1, 2, 4, 9, 16, 33, 64] {
            let shape = Shape::new(k, u16::try_from(WIDTH).expect("small packet width")).unwrap();
            for seed in 0..24 {
                let mut original = [0; 64 * WIDTH];
                let original = &mut original[..usize::from(k) * WIDTH];
                source_bytes(original, seed);
                let encoder = Encoder::new(shape, original).unwrap();
                let mut decoder = Decoder::new(shape, alloc()).unwrap();
                let mut row = [0; 64];
                let mut payload = [0; WIDTH];

                // Every ten sends lose exactly three, with the positions varying by trial
                // and window. Keep a fixed surplus so the trial also detects stalled rank.
                let needed = u64::from(k) + 8;
                let budget = (needed / 7 + u64::from(needed % 7 != 0)) * 10;
                let mut received = 0;
                let mut complete = false;
                for id in 0..budget {
                    if (7 * id + seed + id / 10) % 10 < 3 {
                        continue;
                    }
                    received += 1;
                    if complete {
                        continue;
                    }
                    let packet = encoder.packet(Sequence { seed, packet_id: id }, PacketBuffer {
                        row: &mut row[..usize::from(k)], payload: &mut payload,
                    }).unwrap();
                    complete = decoder.push(packet).unwrap() == Progress::Complete;
                }
                assert_eq!(received, budget * 7 / 10);
                assert!(complete, "k={k}, seed={seed}");
                assert_eq!(decoder.rank(), usize::from(k), "k={k}, seed={seed}");
                assert_eq!(decoder.recovered(), Some(&*original), "k={k}, seed={seed}");
            }
        }
    }

    #[test]
    fn rlnc_uncoordinated_peers_and_recoding_track_innovative_rank() {
        let shape = Shape::new(6, 19).unwrap();
        let mut original = [0; 114];
        source_bytes(&mut original, 2026);
        let peers = [Encoder::new(shape, &original).unwrap(), Encoder::new(shape, &original).unwrap()];
        let mut decoder = Decoder::new(shape, alloc()).unwrap();
        assert_eq!(decoder.push(peers[0].systematic(3).unwrap()).unwrap(), Progress::Independent);
        assert_eq!(decoder.push(peers[1].systematic(3).unwrap()).unwrap(), Progress::Dependent);
        assert_eq!(decoder.rank(), 1);

        let mut rows = [[0; 6]; 2];
        let mut payloads = [[0; 19]; 2];
        let mut mix_row = [0; 6];
        let mut mix_payload = [0; 19];
        let mut expanded = [0; 6];
        for (peer, (encoder, (row, payload))) in peers.iter().zip(rows.iter_mut().zip(&mut payloads)).enumerate() {
            let rank = decoder.rank();
            for id in 6..22 {
                let repair = encoder.packet(Sequence { seed: 13 + crate::wide(peer), packet_id: id }, PacketBuffer {
                    row, payload,
                }).unwrap();
                let systematic = encoder.systematic(3).unwrap();
                let mixed = recode(shape, [(7, repair), (9, systematic)], RecodeBuffer {
                    output: PacketBuffer { row: &mut mix_row, payload: &mut mix_payload },
                    expanded: &mut expanded,
                }).unwrap();
                if decoder.push(repair).unwrap() == Progress::Independent {
                    assert_eq!(decoder.push(mixed).unwrap(), Progress::Dependent);
                    break;
                }
            }
            assert_eq!(decoder.rank(), rank + 1);
        }
        assert!(decoder.recovered().is_none());
        for index in [5, 0, 4, 1, 2] {
            let mixed = recode(
                shape,
                [(17, peers[0].systematic(3).unwrap()), (31, peers[1].systematic(index).unwrap())],
                RecodeBuffer {
                    output: PacketBuffer { row: &mut mix_row, payload: &mut mix_payload },
                    expanded: &mut expanded,
                },
            ).unwrap();
            if decoder.push(mixed).unwrap() == Progress::Independent {
                assert_eq!(decoder.push(peers[1].systematic(index).unwrap()).unwrap(), Progress::Dependent);
                break;
            }
        }
        assert_eq!(decoder.rank(), 4);
        for index in [5, 0, 4, 1, 2] {
            if decoder.push(peers[1].systematic(index).unwrap()).unwrap() == Progress::Complete {
                break;
            }
        }
        assert_eq!(decoder.rank(), 6);
        assert_eq!(decoder.recovered(), Some(original.as_slice()));
    }

    #[test]
    fn decoder_bounds_the_entire_generation_before_allocating() {
        let shape = Shape::new(u16::MAX, u16::MAX).unwrap();
        assert!(matches!(Decoder::new(shape, alloc()), Err(Error::Capacity)));
    }

    #[test]
    fn rlnc_wire_round_trips_and_rejects_malformed_input() {
        let shape = Shape::new(3, 5).unwrap();
        let original = [4; 15];
        let encoder = Encoder::new(shape, &original).unwrap();
        let systematic = encoder.systematic(2).unwrap();
        let mut row = [0; 3];
        let mut payload = [0; 5];
        let repair = encoder.packet(Sequence { seed: 9, packet_id: 3 }, PacketBuffer {
            row: &mut row, payload: &mut payload,
        }).unwrap();
        let mut mix_row = [0; 3];
        let mut mix_payload = [0; 5];
        let recoded = recode(shape, [(17, systematic), (31, repair)], RecodeBuffer {
            output: PacketBuffer { row: &mut mix_row, payload: &mut mix_payload },
            expanded: &mut [0; 3],
        }).unwrap();
        for packet in [systematic, repair, recoded] {
            let mut wire = [0; 32];
            let len = packet.wire_len();
            assert_eq!(packet.encode(&mut wire), Err(Error::Wire));
            packet.encode(&mut wire[..len]).unwrap();
            assert_eq!(Packet::decode(shape, &wire[..len]), Ok(packet));
            assert_eq!(Packet::decode(shape, &wire[..len - 1]), Err(Error::Wire));
            assert_eq!(Packet::decode(shape, &wire[..len + 1]), Err(Error::Wire));
            wire[0] = 255;
            assert_eq!(Packet::decode(shape, &wire[..len]), Err(Error::Wire));
        }
        assert_eq!(Packet::decode(shape, &[0, 3, 0, 0, 0, 0, 0, 0]), Err(Error::Wire));
        let mut bad_seed = [0; 22];
        bad_seed[0] = 1;
        assert_eq!(Packet::decode(shape, &bad_seed), Err(Error::Wire));
        let mut decoder = Decoder::new(shape, alloc()).unwrap();
        assert_eq!(decoder.push(systematic).unwrap(), Progress::Independent);
        let conflicting = Packet::decode(shape, &[0, 2, 0, 0, 0, 0, 0, 0]).unwrap();
        assert_eq!(decoder.push(conflicting), Err(Error::Inconsistent));
        assert_eq!(decoder.rank(), 1);
        assert_eq!(Shape::new(0, 5), Err(Error::Shape));
        assert_eq!(Shape::new(3, 0), Err(Error::Shape));
    }

    #[cfg(feature = "sign")]
    #[test]
    fn rlnc_bundle_frame_repairs_a_middle_packet_and_checks_the_tail() {
        use blaze_cas::iblt::{Batch, Encoder as IbltEncoder, batch_len, encode_batch};
        use blaze_own::{DropWith, LinearGuard, Vec, cap};

        use crate::bundle_sketch::{decode_frame, encode_frame, frame_len};

        let alloc = alloc();
        let mut iblt = IbltEncoder::new(&[[42; 32]], alloc).unwrap();
        let symbols = 256;
        let mut source = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
        for _ in 0..symbols {
            with alloc = alloc { source.push(iblt.next_symbol().unwrap()) };
        }
        let mut batch = Vec::new_in(alloc);
        encode_batch(&source, &mut batch).unwrap();
        assert_eq!(batch.len(), batch_len(symbols).unwrap());
        let mut encoded = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));
        encode_frame(&batch, |chunk| with alloc = alloc { encoded.try_extend_from_slice(chunk) }).unwrap();
        assert_eq!(encoded.len(), frame_len(symbols).unwrap());
        // This frame spans multiple generations. Damage an interior packet of the first.
        let damaged = encoded.len() / 4;
        encoded[damaged] ^= 1;
        let repaired = decode_frame(&encoded, symbols, alloc).unwrap();
        assert_eq!(repaired.as_slice(), batch.as_slice());
        assert!(Batch::decode(&repaired, symbols).unwrap().symbols().eq(source.iter().copied()));
        assert!(decode_frame(&encoded[..encoded.len() - 1], symbols, alloc).is_err());
    }
}
