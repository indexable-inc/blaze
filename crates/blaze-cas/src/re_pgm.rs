//! Rank-equispaced piecewise-linear index for strictly increasing u64 keys.
//!
//! The little-endian image has a 24-byte header (magic/version, key count,
//! epsilon, layer count, checksum), followed by 36-byte segments, bottom layer first.
//! The FNV-1a checksum covers every byte except its own field.
//! The trailing directory has one entry per layer (segment count and sampling
//! stride, both u32). A segment stores its start key, line anchor
//! key, slope denominator, slope numerator, anchor rank and start rank.
//!
//! Upper layers fit every stride-th child start in units of sampled ranks.
//! Each descent locates a sampled predecessor, then searches that pivot's
//! single stride of child starts. The stride is at least the square root of
//! the child count, so even if every pivot needs a segment, layer sizes
//! decrease by a square root (rounded up). The root has at most eight starts.
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_int::Int;
use blaze_own::{Alloc, AllocFailure, DropWith, Erased, cap::Vec, replace_linear};
use core::alloc::Allocator;
use core::cmp::Ordering;
use core::ops::Range;

const MAGIC: &[u8; 8] = b"BLRPGM\x02\0";
const CHECKSUM_AT: usize = 16;
const HEADER: usize = CHECKSUM_AT + 8;
const SEGMENT: usize = 36;
const DIRECTORY: usize = 8;
const ROOT: usize = 8;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// Keys must increase strictly.
    Unsorted { index: usize },
    TooLarge(core::num::TryFromIntError),
    Allocation(AllocFailure),
    InvalidHeader,
    InvalidChecksum,
    InvalidLayout,
}

pub struct RePgm<A: Allocator> {
    bytes: Vec<u8>,
    alloc: A,
    split: usize,
    len: usize,
    epsilon: u16,
}

impl<A: Allocator> Drop for RePgm<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.bytes, Vec::new()).drop_with(Erased::new(&self.alloc).handle());
    }
}

/// A validated image, borrowing unaligned bytes in place.
#[derive(Clone, Copy)]
pub struct RePgmView<'a> {
    records: &'a [u8],
    directory: &'a [u8],
    len: usize,
    epsilon: u16,
}

#[derive(Clone, Copy)]
struct Point {
    x: u64,
    y: i64,
}

#[derive(Clone, Copy)]
struct Slope {
    rise: i128,
    run: i128,
}

impl Point {
    fn slope(self, to: Self) -> Slope {
        Slope {
            rise: i128::from(to.y) - i128::from(self.y),
            run: i128::from(to.x) - i128::from(self.x),
        }
    }
}

impl Slope {
    fn cmp(self, other: Self) -> Ordering {
        // Rank differences use at most 33 bits, key differences at most 64.
        (self.rise * other.run).cmp(&(other.rise * self.run))
    }
}

fn hull_push(
    hull: &mut Vec<Point>,
    cursor: &mut usize,
    point: Point,
    discard: Ordering,
) -> Result<(), Error> using alloc: Alloc<'_> {
    while let [.., a, b] = hull.as_slice() {
        if a.slope(*b).cmp(b.slope(point)) == discard {
            break;
        }
        hull.truncate(hull.len() - 1);
    }
    *cursor = (*cursor).min(hull.len().checked_sub(1).ok_or(Error::InvalidLayout)?);
    hull.try_push(point).map_err(|error| Error::Allocation(error.why))
}

fn tangent(hull: &[Point], cursor: &mut usize, point: Point, improve: Ordering) -> Result<Point, Error> {
    let mut iter = hull.get(*cursor..).ok_or(Error::InvalidLayout)?.iter();
    let mut current = *iter.next().ok_or(Error::InvalidLayout)?;
    for &next in iter {
        if next.slope(point).cmp(current.slope(point)) == improve.reverse() {
            break;
        }
        current = next;
        *cursor += 1;
    }
    Ok(current)
}

/// The two supporting chords delimit the feasible cone. Each tangent advances
/// along a hull, and every vertex removed from a hull is charged to its push.
#[blaze::linear]
struct Cone {
    upper: Vec<Point>,
    lower: Vec<Point>,
    upper_cursor: usize,
    lower_cursor: usize,
    min: (Point, Point),
    max: (Point, Point),
}

impl<'a> DropWith<Alloc<'a>> for Cone {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.upper.drop_with(alloc);
        self.lower.drop_with(alloc);
    }
}

impl Cone {
    fn new() -> Self {
        let point = Point { x: 0, y: 0 };
        Self {
            upper: Vec::new(),
            lower: Vec::new(),
            upper_cursor: 0,
            lower_cursor: 0,
            min: (point, point),
            max: (point, point),
        }
    }

    fn reset(&mut self, upper: Point, lower: Point) -> Result<(), Error> using alloc: Alloc<'_> {
        self.upper.clear();
        self.lower.clear();
        self.upper_cursor = 0;
        self.lower_cursor = 0;
        self.min = (upper, upper);
        self.max = (lower, lower);
        self.upper.try_push(upper).map_err(|error| Error::Allocation(error.why))?;
        self.lower.try_push(lower).map_err(|error| Error::Allocation(error.why))
    }

    fn extend(&mut self, upper: Point, lower: Point) -> Result<bool, Error> using alloc: Alloc<'_> {
        if self.min.0.x == self.min.1.x {
            self.min.1 = lower;
            self.max.1 = upper;
        } else {
            let min = self.min.0.slope(self.min.1);
            let max = self.max.0.slope(self.max.1);
            if self.min.1.slope(upper).cmp(min).is_lt()
                || self.max.1.slope(lower).cmp(max).is_gt()
            {
                return Ok(false);
            }
            if self.max.0.slope(upper).cmp(max).is_lt() {
                self.max = (tangent(&self.lower, &mut self.lower_cursor, upper, Ordering::Less)?, upper);
            }
            if self.min.0.slope(lower).cmp(min).is_gt() {
                self.min = (tangent(&self.upper, &mut self.upper_cursor, lower, Ordering::Greater)?, lower);
            }
        }
        hull_push(&mut self.upper, &mut self.upper_cursor, upper, Ordering::Less)?;
        hull_push(&mut self.lower, &mut self.lower_cursor, lower, Ordering::Greater)?;
        Ok(true)
    }

    fn line(&self, first: Point, epsilon: u16) -> Result<Line, Error> {
        // The minimum feasible slope fixes the intercept at the upper end
        // of its supporting chord. For a negative slope, flattening at that
        // endpoint remains feasible because both rank bounds increase.
        let (anchor, end) = self.min;
        let slope = anchor.slope(end);
        Ok(Line {
            key: first.x,
            anchor: anchor.x,
            run: if slope.rise > 0 { u64::try_from(slope.run).map_err(Error::TooLarge)? } else { 1 },
            rise: u32::try_from(slope.rise.max(0)).map_err(Error::TooLarge)?,
            anchor_rank: u32::try_from(anchor.y - i64::from(epsilon)).map_err(Error::TooLarge)?,
            rank: u32::try_from(first.y).map_err(Error::TooLarge)?,
        })
    }
}

struct Line {
    key: u64,
    anchor: u64,
    run: u64,
    rise: u32,
    anchor_rank: u32,
    rank: u32,
}

fn read_u32(bytes: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(*crate::prefix(bytes.get(at..)?)?))
}

fn u64_at(bytes: &[u8], at: usize) -> Option<u64> {
    Some(u64::from_le_bytes(*crate::prefix(bytes.get(at..)?)?))
}

#[cfg(test)]
fn u32_at(bytes: &[u8], at: usize) -> u32 {
    crate::must_some(read_u32(bytes, at), "test field")
}

fn checksum(bytes: &[u8]) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for &byte in bytes.iter().take(CHECKSUM_AT).chain(bytes.iter().skip(HEADER)) {
        hash = (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3);
    }
    hash
}

impl Line {
    fn read(bytes: &[u8]) -> Option<Self> {
        Some(Self {
            key: u64_at(bytes, 0)?,
            anchor: u64_at(bytes, 8)?,
            run: u64_at(bytes, 16)?,
            rise: read_u32(bytes, 24)?,
            anchor_rank: read_u32(bytes, 28)?,
            rank: read_u32(bytes, 32)?,
        })
    }

    fn write(&self, bytes: &mut Vec<u8>) -> Result<(), Error> using alloc: Alloc<'_> {
        bytes.try_reserve(SEGMENT).map_err(Error::Allocation)?;
        bytes.extend_from_slice(&self.key.to_le_bytes());
        bytes.extend_from_slice(&self.anchor.to_le_bytes());
        bytes.extend_from_slice(&self.run.to_le_bytes());
        bytes.extend_from_slice(&self.rise.to_le_bytes());
        bytes.extend_from_slice(&self.anchor_rank.to_le_bytes());
        bytes.extend_from_slice(&self.rank.to_le_bytes());
        Ok(())
    }

    fn window(&self, key: u64, end: usize, epsilon: u16) -> Range<usize> {
        let eps = usize::from(epsilon);
        let delta = i128::from(key) - i128::from(self.anchor);
        let at = i128::from(self.anchor_rank) + i128::from(epsilon)
            + (delta * i128::from(self.rise)).div_euclid(i128::from(self.run.max(1)));
        let at = at.saturate::<usize>();
        let at = at.max(blaze_int::idx(self.rank)).min(end.saturating_sub(1));
        // Between adjacent keys the monotone prediction is bounded by the
        // predictions at both keys. The predecessor contributes the extra
        // possible insertion rank at the exclusive end of the window.
        at.saturating_sub(eps)..at.saturating_add(eps + 1).min(end)
    }
}

fn fit(
    cone: &mut Cone,
    len: usize,
    mut key_at: impl FnMut(usize, &[u8]) -> Option<u64>,
    epsilon: u16,
    bytes: &mut Vec<u8>,
) -> Result<usize, Error> using alloc: Alloc<'_> {
    let mut first = Point { x: 0, y: 0 };
    let mut previous = 0;
    let mut segments = 0;
    for rank in 0..len {
        let x = key_at(rank, bytes).ok_or(Error::InvalidLayout)?;
        if rank != 0 && x <= previous {
            return Err(Error::Unsorted { index: rank });
        }
        previous = x;
        let point = Point { x, y: i64::try_from(rank).map_err(Error::TooLarge)? };
        let upper = Point { x, y: point.y + i64::from(epsilon) };
        let lower = Point { x, y: point.y - i64::from(epsilon) };
        if rank == 0 || !cone.extend(upper, lower)? {
            if rank != 0 {
                cone.line(first, epsilon)?.write(bytes)?;
                segments += 1;
            }
            cone.reset(upper, lower)?;
            first = point;
        }
    }
    if len != 0 {
        cone.line(first, epsilon)?.write(bytes)?;
        segments += 1;
    }
    Ok(segments)
}

fn stride(count: usize) -> usize {
    // ceil(sqrt(count)), rounded up to a power of two for cheap rank mapping.
    1usize << crate::ceil_ratio_u32(usize::BITS - (count - 1).leading_zeros(), 2)
}

impl<A: Allocator + Clone> RePgm<A> {
    /// Fit strictly increasing keys within the requested integer rank error.
    pub fn build(keys: &[u64], epsilon: u16, alloc: A) -> Result<Self, Error> {
        Self::try_build_by(keys.len(), |i| keys.get(i).copied(), epsilon, alloc)
    }

    #[cfg(test)]
    pub(crate) fn build_by(
        len: usize,
        mut key_at: impl FnMut(usize) -> u64,
        epsilon: u16,
        alloc: A,
    ) -> Result<Self, Error> {
        Self::try_build_by(len, |i| Some(key_at(i)), epsilon, alloc)
    }

    pub(crate) fn try_build_by(
        len: usize,
        key_at: impl FnMut(usize) -> Option<u64>,
        epsilon: u16,
        alloc: A,
    ) -> Result<Self, Error> {
        let erased = Erased::new(&alloc);
        let (bytes, split) = with alloc = erased.handle() {
            Self::encode(len, key_at, epsilon)?
        };
        Ok(Self { bytes, alloc, split, len, epsilon })
    }

    fn encode(
        len: usize,
        mut key_at: impl FnMut(usize) -> Option<u64>,
        epsilon: u16,
    ) -> Result<(Vec<u8>, usize), Error> using alloc: Alloc<'_> {
        let count = u32::try_from(len).map_err(Error::TooLarge)?;
        let mut bytes = match Vec::try_with_capacity(HEADER) {
            Ok(bytes) => bytes,
            Err(error) => return Err(Error::Allocation(error)),
        };
        bytes.extend_from_slice(MAGIC);
        bytes.extend_from_slice(&count.to_le_bytes());
        bytes.extend_from_slice(&epsilon.to_le_bytes());
        bytes.extend_from_slice(&[0; HEADER - 14]);
        let mut cone = Cone::new();
        let mut directory = Vec::new();
        if len != 0 {
            let mut start = HEADER;
            let mut size = fit(&mut cone, len, |i, _| key_at(i), epsilon, &mut bytes)?;
            let mut step = 1;
            loop {
                directory.try_push((
                    u32::try_from(size).map_err(Error::TooLarge)?,
                    u32::try_from(step).map_err(Error::TooLarge)?,
                )).map_err(|error| Error::Allocation(error.why))?;
                if size <= ROOT {
                    break;
                }
                step = stride(size);
                let next = bytes.len();
                size = fit(
                    &mut cone,
                    crate::ceil_ratio(size, step),
                    |i, image| u64_at(image, start + i * step * SEGMENT),
                    epsilon,
                    &mut bytes,
                )?;
                start = next;
            }
        }
        let layers = u16::try_from(directory.len()).map_err(Error::TooLarge)?;
        bytes.get_mut(14..16).ok_or(Error::InvalidHeader)?.copy_from_slice(&layers.to_le_bytes());
        let split = bytes.len();
        bytes.try_reserve(directory.len() * DIRECTORY).map_err(Error::Allocation)?;
        for &(size, step) in directory.iter() {
            bytes.extend_from_slice(&size.to_le_bytes());
            bytes.extend_from_slice(&step.to_le_bytes());
        }
        let integrity = checksum(&bytes);
        bytes.get_mut(CHECKSUM_AT..HEADER).ok_or(Error::InvalidHeader)?.copy_from_slice(&integrity.to_le_bytes());
        Ok((bytes, split))
    }
}

impl<A: Allocator> RePgm<A> {
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn as_view(&self) -> RePgmView<'_> {
        // Construction always writes HEADER bytes before recording the directory split.
        let (body, directory) = self.bytes.split_at(self.split);
        let (_, records) = body.split_at(HEADER);
        RePgmView { records, directory, len: self.len, epsilon: self.epsilon }
    }
}

impl<'a> RePgmView<'a> {
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    pub(crate) fn from_verified_bytes(bytes: &'a [u8]) -> Result<Self, Error> {
        if bytes.len() < HEADER || crate::prefix::<8>(bytes) != Some(MAGIC) {
            return Err(Error::InvalidHeader);
        }
        let len = blaze_int::idx(read_u32(bytes, 8).ok_or(Error::InvalidHeader)?);
        let epsilon = u16::from_le_bytes(*crate::prefix(bytes.get(12..).ok_or(Error::InvalidHeader)?).ok_or(Error::InvalidHeader)?);
        let layers = usize::from(u16::from_le_bytes(*crate::prefix(bytes.get(14..).ok_or(Error::InvalidHeader)?).ok_or(Error::InvalidHeader)?));
        let split = bytes.len().checked_sub(layers * DIRECTORY)
            .filter(|&at| at >= HEADER).ok_or(Error::InvalidLayout)?;
        let (body, directory) = bytes.split_at(split);
        let (_, records) = body.split_at(HEADER);
        Ok(Self { records, directory, len, epsilon })
    }

    /// Validate the checksum, image layout and routing links. The caller supplies the
    /// original keys when querying a deserialized index.
    pub fn from_bytes(bytes: &'a [u8]) -> Result<Self, Error> {
        let view = Self::from_verified_bytes(bytes)?;
        if Some(checksum(bytes)) != u64_at(bytes, CHECKSUM_AT) {
            return Err(Error::InvalidChecksum);
        }
        if (view.len == 0) != (view.height() == 0) {
            return Err(Error::InvalidLayout);
        }
        let mut rest = view.records;
        let mut child = Layer { records: &[] };
        let mut domain = view.len;
        for (i, entry) in view.directory.chunks_exact(DIRECTORY).enumerate() {
            let count = blaze_int::idx(read_u32(entry, 0).ok_or(Error::InvalidLayout)?);
            let step = blaze_int::idx(read_u32(entry, 4).ok_or(Error::InvalidLayout)?);
            if i == 0 {
                if step != 1 {
                    return Err(Error::InvalidLayout);
                }
            } else {
                if child.len() <= ROOT || step != stride(child.len()) {
                    return Err(Error::InvalidLayout);
                }
                domain = crate::ceil_ratio(child.len(), step);
            }
            if count == 0 || count > domain || (i + 1 == view.height() && count > ROOT) {
                return Err(Error::InvalidLayout);
            }
            let size = count.checked_mul(SEGMENT).ok_or(Error::InvalidLayout)?;
            if size > rest.len() {
                return Err(Error::InvalidLayout);
            }
            let (records, tail) = rest.split_at(size);
            let layer = Layer { records };
            for j in 0..count {
                let line = layer.read_line(j).ok_or(Error::InvalidLayout)?;
                let rank = blaze_int::idx(line.rank);
                let end = layer.end(j, domain);
                if (j == 0 && rank != 0) || rank >= end || end > domain
                    || (j + 1 < count && line.key >= layer.key(j + 1).ok_or(Error::InvalidLayout)?)
                    || line.run == 0 || line.anchor < line.key
                    || (j + 1 < count && line.anchor >= layer.key(j + 1).ok_or(Error::InvalidLayout)?)
                    || line.anchor_rank < line.rank || blaze_int::idx(line.anchor_rank) >= end
                    || (i != 0 && (Some(line.key) != child.key(rank * step)
                        || Some(line.anchor) != child.key(blaze_int::idx(line.anchor_rank) * step)))
                {
                    return Err(Error::InvalidLayout);
                }
            }
            child = layer;
            rest = tail;
        }
        if !rest.is_empty() {
            return Err(Error::InvalidLayout);
        }
        Ok(view)
    }

    pub fn height(&self) -> usize {
        self.directory.len() / DIRECTORY
    }

    /// Candidate key rows. The insertion rank may equal the exclusive end.
    /// Width is at most `2 * epsilon + 1`, including for absent keys.
    pub fn predict_range(&self, key: u64) -> Range<usize> {
        // A malformed route cannot exclude any sorted key.
        self.checked_range(key).unwrap_or(0..self.len)
    }

    fn checked_range(&self, key: u64) -> Result<Range<usize>, Error> {
        let mut rest = self.records;
        let mut parent: Option<(Layer<'_>, usize, usize)> = None;
        for entry in self.directory.rchunks_exact(DIRECTORY) {
            let count = blaze_int::idx(read_u32(entry, 0).ok_or(Error::InvalidLayout)?);
            let size = count.checked_mul(SEGMENT).ok_or(Error::InvalidLayout)?;
            let start = rest.len().checked_sub(size).ok_or(Error::InvalidLayout)?;
            let (tail, records) = rest.split_at(start);
            let layer = Layer { records };
            if key < layer.key(0).ok_or(Error::InvalidLayout)? {
                return Ok(0..0);
            }
            let bracket = if let Some((above, index, step)) = parent {
                let end = above.end(index, crate::ceil_ratio(count, step));
                layer.bracket(key, &above.read_line(index).ok_or(Error::InvalidLayout)?, end, step, self.epsilon)
            } else {
                0..count
            };
            let index = upper_bound_by(bracket, |i| layer.key(i).is_some_and(|v| v <= key)).checked_sub(1).ok_or(Error::InvalidLayout)?;
            let line = layer.read_line(index).ok_or(Error::InvalidLayout)?;
            if start == 0 {
                return Ok(line.window(key, layer.end(index, self.len), self.epsilon));
            }
            let step = blaze_int::idx(read_u32(entry, 4).ok_or(Error::InvalidLayout)?);
            if step == 0 {
                return Err(Error::InvalidLayout);
            }
            parent = Some((layer, index, step));
            rest = tail;
        }
        Ok(0..0)
    }

    /// Exact insertion rank in sorted keys. Only a matching model guarantees a narrow search.
    pub fn lower_bound(&self, keys: &[u64], key: u64) -> usize {
        let Range { start, end } = self.predict_range(key);
        // A checksum proves neither that the slope fits nor that this is the indexed slice.
        // Exclude a prefix or suffix only when its boundary proves it cannot contain the rank.
        let start = if start > 0 && keys.get(start - 1).is_some_and(|&v| v < key) { start } else { 0 };
        let end = if keys.get(end).is_some_and(|&v| v >= key) { end } else { keys.len() };
        match keys.get(start..end) {
            Some(window) => start + window.partition_point(|&value| value < key),
            None => keys.partition_point(|&value| value < key),
        }
    }

    /// The number of indexed keys strictly smaller than `key`.
    pub fn rank(&self, keys: &[u64], key: u64) -> usize {
        self.lower_bound(keys, key)
    }

    pub fn get<'v, T>(&self, keys: &[u64], values: &'v [T], key: u64) -> Option<&'v T> {
        let at = self.lower_bound(keys, key);
        if keys.get(at) == Some(&key) { values.get(at) } else { None }
    }
}

#[derive(Clone, Copy)]
struct Layer<'a> {
    records: &'a [u8],
}

impl Layer<'_> {
    fn len(self) -> usize {
        self.records.len() / SEGMENT
    }

    fn key(self, i: usize) -> Option<u64> {
        u64_at(self.records, i.checked_mul(SEGMENT)?)
    }

    fn read_line(self, i: usize) -> Option<Line> {
        Line::read(self.records.get(i.checked_mul(SEGMENT)?..)?)
    }

    #[cfg(test)]
    fn line(self, i: usize) -> Line {
        crate::must_some(self.read_line(i), "test line")
    }

    fn end(self, i: usize, domain: usize) -> usize {
        self.read_line(i + 1).map_or(domain, |next| blaze_int::idx(next.rank))
    }

    fn bracket(self, key: u64, line: &Line, end: usize, step: usize, epsilon: u16) -> Range<usize> {
        let samples = line.window(key.saturating_add(1), end, epsilon);
        let pivot = upper_bound_by(samples, |i| self.key(i.saturating_mul(step)).is_some_and(|v| v <= key)).saturating_sub(1);
        let start = pivot.saturating_mul(step);
        start..start.saturating_add(step).min(self.len())
    }
}

fn upper_bound_by(mut range: Range<usize>, mut before: impl FnMut(usize) -> bool) -> usize {
    while range.start < range.end {
        let mid = range.start + (range.end - range.start) / 2;
        if before(mid) {
            range.start = mid + 1;
        } else {
            range.end = mid;
        }
    }
    range.start
}

#[cfg(test)]
mod tests {
    use super::{
        CHECKSUM_AT, DIRECTORY, Error, HEADER, Layer, RePgm, RePgmView, SEGMENT, Slope,
        checksum, stride, u32_at,
    };
    use crate::must_ok;
    use blaze_mem::{Kept, Tag};
    use blaze_own::cap::Vec;

    fn check(view: RePgmView<'_>, keys: &[u64], values: &[usize], key: u64, epsilon: u16) {
        let (want, expected) = match keys.binary_search(&key) {
            Ok(rank) => (rank, Some(&values[rank])),
            Err(rank) => (rank, None),
        };
        let range = view.predict_range(key);
        assert!(range.len() <= 2 * usize::from(epsilon) + 1);
        assert!(range.start <= want && want <= range.end, "key {key}, rank {want}, window {range:?}");
        if keys.get(want) == Some(&key) {
            assert!(range.contains(&want), "present key {key}, rank {want}, window {range:?}");
        }
        assert_eq!(view.lower_bound(keys, key), want);
        assert_eq!(view.rank(keys, key), want);
        assert_eq!(view.get(keys, values, key), expected);
    }

    fn check_keys(keys: &[u64], epsilon: u16) -> (usize, usize) {
        let owned = must_ok(RePgm::build(keys, epsilon, Kept(Tag::Store)), "build index");
        with alloc = blaze_own::testing::heap().alloc() {
            let mut unaligned = Vec::from_elem(0, 1);
            unaligned.extend_from_slice(owned.as_bytes());
            let view = must_ok(RePgmView::from_bytes(&unaligned[1..]), "borrow unaligned image");
            let mut values = Vec::with_capacity(keys.len());
            values.extend_from_iter(0..keys.len());
            for &key in keys {
                for probe in [key.saturating_sub(1), key, key.saturating_add(1)] {
                    check(view, keys, &values, probe, epsilon);
                }
            }
            for key in [0, 1, u64::MAX - 1, u64::MAX] {
                check(view, keys, &values, key, epsilon);
            }
            for pair in keys.windows(2) {
                check(view, keys, &values, pair[0] + (pair[1] - pair[0]) / 2, epsilon);
            }
            (owned.as_bytes().len(), view.height())
        }
    }

    #[test]
    fn re_pgm_edge_ranks_and_malformed_images() {
        for n in [0u64, 1, 2, 3, 16, 64] {
            with alloc = blaze_own::testing::heap().alloc() {
                let mut keys = Vec::new();
                keys.extend_from_iter((0..n).map(|i| u64::MAX - (n - 1 - i) * 3));
                for epsilon in [0, 1, 8, u16::MAX] {
                    check_keys(&keys, epsilon);
                }
            }
        }
        for epsilon in [0, 1, u16::MAX] {
            check_keys(&[0, 1, 2, 1 << 63, u64::MAX - 1, u64::MAX], epsilon);
        }
        for keys in [[2, 1], [1, 1]] {
            assert!(matches!(
                RePgm::build(&keys, 1, Kept(Tag::Store)),
                Err(Error::Unsorted { index: 1 })
            ));
        }
        let image = must_ok(RePgm::build(&[1, 2, 3, u64::MAX], 0, Kept(Tag::Store)), "build image");
        let bytes = image.as_bytes();
        for n in 0..bytes.len() {
            assert!(RePgmView::from_bytes(&bytes[..n]).is_err());
        }
        with alloc = blaze_own::testing::heap().alloc() {
            let mut corrupted = Vec::from_slice(bytes);
            for i in 0..corrupted.len() {
                corrupted[i] ^= 1;
                assert!(RePgmView::from_bytes(&corrupted).is_err(), "byte {i}");
                corrupted[i] ^= 1;
            }
            for field in [HEADER + 16..HEADER + 24, bytes.len() - 4..bytes.len()] {
                corrupted.copy_from_slice(bytes);
                corrupted[field].fill(0);
                let integrity = checksum(&corrupted);
                corrupted[CHECKSUM_AT..HEADER].copy_from_slice(&integrity.to_le_bytes());
                assert!(matches!(RePgmView::from_bytes(&corrupted), Err(Error::InvalidLayout)));
            }
        }
    }

    #[test]
    fn re_pgm_rejects_corrupted_slope_numerator() {
        let keys = [0, 1, 2];
        let image = must_ok(RePgm::build(&keys, 0, Kept(Tag::Store)), "build index");
        with alloc = blaze_own::testing::heap().alloc() {
            let mut bytes = Vec::from_slice(image.as_bytes());
            let view = must_ok(RePgmView::from_bytes(&bytes), "validate original image");
            assert_eq!(view.lower_bound(&keys, 1), 1);
            let rise = HEADER + 24;
            assert_ne!(u32_at(&bytes, rise), 0);
            bytes[rise..rise + 4].fill(0);
            assert!(matches!(RePgmView::from_bytes(&bytes), Err(Error::InvalidChecksum)));

            let integrity = checksum(&bytes);
            bytes[CHECKSUM_AT..HEADER].copy_from_slice(&integrity.to_le_bytes());
            let flat = must_ok(RePgmView::from_bytes(&bytes), "structurally valid line");
            assert_eq!(flat.get(&keys, &keys, 2), Some(&2));
            assert_eq!(flat.rank(&keys, 3), keys.len());
        }

        let view = image.as_view();
        assert_eq!(view.lower_bound(&keys[..1], 2), 1);
        assert_eq!(view.lower_bound(&[2, 3, 4], 2), 0);
    }

    // Independent feasibility oracle: intersect every pair's slope interval.
    fn feasible(keys: &[u64], epsilon: u16) -> bool {
        let mut min = Slope { rise: 0, run: 1 };
        let mut max: Option<Slope> = None;
        let width = 2 * i128::from(epsilon);
        for (i, &left) in keys.iter().enumerate() {
            for (j, &right) in keys.iter().enumerate().skip(i + 1) {
                let run = i128::from(right - left);
                let rise = blaze_int::Cast::<usize, i128>::widen(j - i);
                let lower = Slope { rise: rise - width, run };
                let upper = Slope { rise: rise + width, run };
                if lower.cmp(min).is_gt() {
                    min = lower;
                }
                if max.map_or(true, |bound| upper.cmp(bound).is_lt()) {
                    max = Some(upper);
                }
            }
        }
        max.map_or(true, |bound| min.cmp(bound).is_le())
    }

    #[test]
    fn re_pgm_greedy_segments_match_pairwise_oracle() {
        let mut state = 17u64;
        for seed in 0..256u16 {
            let mut keys = [0; 64];
            for i in 1..keys.len() {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                keys[i] = keys[i - 1] + 1 + ((state >> 60) << (state >> 57 & 7));
            }
            let epsilon = seed % 5;
            let index = must_ok(RePgm::build(&keys, epsilon, Kept(Tag::Store)), "fit keys");
            let view = must_ok(RePgmView::from_bytes(index.as_bytes()), "validate model");
            let count = blaze_int::idx(u32_at(view.directory, 0));
            let layer = Layer { records: &view.records[..count * SEGMENT] };
            for i in 0..count {
                let start = blaze_int::idx(layer.line(i).rank);
                let end = layer.end(i, keys.len());
                assert!(feasible(&keys[start..end], epsilon));
                if end < keys.len() {
                    assert!(!feasible(&keys[start..=end], epsilon));
                }
            }
            check_keys(&keys, epsilon);
        }
    }

    #[test]
    fn re_pgm_metrics_100k() {
        const N: usize = 100_000;
        const EPSILON: u16 = 16;
        let mut metrics = [(0, 0); 3];
        with alloc = blaze_own::testing::heap().alloc() {
            let count = blaze_int::Cast::<usize, u64>::widen(N);
            let mut uniform = Vec::with_capacity(N);
            uniform.extend_from_iter((0..count).map(|i| 11 + i * 4096));
            let mut skewed = Vec::with_capacity(N);
            skewed.extend_from_iter((0..count).map(|i| {
                must_ok(u64::try_from(u128::from(i).pow(4) / 8), "skewed key") + i + 13
            }));
            let mut clustered = Vec::with_capacity(N);
            let mut key = 17u64;
            for i in 0..count {
                let group = i / 73;
                key += if i % 73 == 0 { 1 << (20 + group % 20) } else { 1 + group % 7 };
                clustered.push(key);
            }
            for (i, keys) in [uniform.as_slice(), skewed.as_slice(), clustered.as_slice()].into_iter().enumerate() {
                let (bytes, height) = check_keys(keys, EPSILON);
                assert!(height >= 1 && height <= 3);
                assert!(bytes < N, "expected at least an eightfold reduction from 8 bytes/key");
                if i != 0 {
                    assert!(height > 1, "exercise sampled routing on nonuniform keys");
                    let index = must_ok(RePgm::build(keys, EPSILON, Kept(Tag::Store)), "fit keys");
                    let view = index.as_view();
                    for entries in view.directory.windows(2 * DIRECTORY).step_by(DIRECTORY) {
                        let child = blaze_int::idx(u32_at(entries, 0));
                        let parent = blaze_int::idx(u32_at(entries, DIRECTORY));
                        let step = blaze_int::idx(u32_at(entries, DIRECTORY + 4));
                        assert_eq!(step, stride(child));
                        assert!(step > 1 && parent <= crate::ceil_ratio(child, step));
                    }
                }
                metrics[i] = (bytes, height);
            }
        }
        let [(u, uh), (s, sh), (c, ch)] = metrics;
        let window_limit = 2 * usize::from(EPSILON) + 1;
        let count = f64::from(must_ok(u32::try_from(N), "key count"));
        let bytes_per_key = |bytes: usize| f64::from(must_ok(u32::try_from(bytes), "index size")) / count;
        std::eprintln!(
            "RE_PGM_METRICS: {N} keys per distribution, window <= {window_limit}; uniform {u} bytes ({:.5} B/key) height={uh}; skewed {s} bytes ({:.5} B/key) height={sh}; clustered {c} bytes ({:.5} B/key) height={ch}",
            bytes_per_key(u),
            bytes_per_key(s),
            bytes_per_key(c),
        );
    }
}
