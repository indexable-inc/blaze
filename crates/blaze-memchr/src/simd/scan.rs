// One set of scan loops, specialized at compile time for native and SWAR chunks.
macro_rules! scanner_api {
    ($hardware:expr) => {
        #[inline]
        fn first_of<const N: usize>(bytes: &[u8], needles: [u8; N]) -> Option<usize> {
            let vectors = needles.map(|needle| ByteChunk::splat(needle));
            let matches = |chunk: ByteChunk| {
                vectors.iter().fold(ByteChunk::splat(0), |mask, &needle| mask.or(chunk.eq(needle)))
            };
            let mut rest = bytes;
            // A combined mask avoids four scalar mask transfers on a NEON miss.
            if matches!(ByteChunk::WIDTH, 16 | 32) {
                while let Some((block, tail)) = rest.split_first_chunk::<64>() {
                    if let Some(lane) = first_in_block(block, matches) {
                        return Some(bytes.len() - rest.len() + lane);
                    }
                    rest = tail;
                }
            }
            while let Some(chunk) = ByteChunk::load_unaligned(rest) {
                if let Some(lane) = matches(chunk).to_mask().first_set() {
                    return Some(bytes.len() - rest.len() + lane);
                }
                rest = rest.get(ByteChunk::WIDTH..)?;
            }
            let base = bytes.len() - rest.len();
            rest.iter().position(|byte| needles.contains(byte)).map(|lane| base + lane)
        }

        #[inline]
        fn first_in_block(
            block: &[u8; 64],
            matches: impl Fn(ByteChunk) -> ByteChunk,
        ) -> Option<usize> {
            let a = matches(ByteChunk::load_unaligned(block)?);
            let b = matches(ByteChunk::load_unaligned(block.get(ByteChunk::WIDTH..)?)?);
            if ByteChunk::WIDTH == 16 {
                let c = matches(ByteChunk::load_unaligned(block.get(32..)?)?);
                let d = matches(ByteChunk::load_unaligned(block.get(48..)?)?);
                if a.or(b).or(c).or(d).to_mask().any() {
                    return a
                        .to_mask()
                        .first_set()
                        .or_else(|| b.to_mask().first_set().map(|lane| lane + 16))
                        .or_else(|| c.to_mask().first_set().map(|lane| lane + 32))
                        .or_else(|| d.to_mask().first_set().map(|lane| lane + 48));
                }
            } else if a.or(b).to_mask().any() {
                return a
                    .to_mask()
                    .first_set()
                    .or_else(|| b.to_mask().first_set().map(|lane| lane + 32));
            }
            None
        }

        #[inline]
        fn last_of<const N: usize>(mut bytes: &[u8], needles: [u8; N]) -> Option<usize> {
            let vectors = needles.map(|needle| ByteChunk::splat(needle));
            while let Some(base) = bytes.len().checked_sub(ByteChunk::WIDTH) {
                let (head, end) = bytes.split_at_checked(base)?;
                let chunk = ByteChunk::load_unaligned(end)?;
                let mask = vectors
                    .iter()
                    .fold(ByteChunk::splat(0), |mask, &needle| mask.or(chunk.eq(needle)));
                if let Some(lane) = mask.to_mask().last_set(ByteChunk::WIDTH) {
                    return Some(base + lane);
                }
                bytes = head;
            }
            bytes.iter().rposition(|byte| needles.contains(byte))
        }

        /// Finds the first occurrence of a byte.
        #[inline]
        pub fn find_byte(bytes: &[u8], b0: u8) -> Option<usize> {
            first_of(bytes, [b0])
        }

        /// Finds the first occurrence of either byte.
        #[inline]
        pub fn find_byte2(bytes: &[u8], b0: u8, b1: u8) -> Option<usize> {
            first_of(bytes, [b0, b1])
        }

        /// Finds the first occurrence of any of the three bytes.
        #[inline]
        pub fn find_byte3(bytes: &[u8], b0: u8, b1: u8, b2: u8) -> Option<usize> {
            first_of(bytes, [b0, b1, b2])
        }

        /// Finds the first occurrence of any of the four bytes.
        #[inline]
        pub fn find_byte4(bytes: &[u8], b0: u8, b1: u8, b2: u8, b3: u8) -> Option<usize> {
            first_of(bytes, [b0, b1, b2, b3])
        }

        /// Finds the last occurrence of a byte.
        #[inline]
        pub fn rfind_byte(bytes: &[u8], b0: u8) -> Option<usize> {
            last_of(bytes, [b0])
        }

        /// Finds the last occurrence of either byte.
        #[inline]
        pub fn rfind_byte2(bytes: &[u8], b0: u8, b1: u8) -> Option<usize> {
            last_of(bytes, [b0, b1])
        }

        /// Finds the last occurrence of any of the three bytes.
        #[inline]
        pub fn rfind_byte3(bytes: &[u8], b0: u8, b1: u8, b2: u8) -> Option<usize> {
            last_of(bytes, [b0, b1, b2])
        }

        #[inline]
        fn scan_run(
            bytes: &[u8],
            vector: impl Fn(ByteChunk) -> ByteChunk,
            scalar: impl Fn(u8) -> bool,
        ) -> usize {
            let mut rest = bytes;
            while let Some(chunk) = ByteChunk::load_unaligned(rest) {
                if let Some(lane) = vector(chunk).to_mask().first_unset(ByteChunk::WIDTH) {
                    return bytes.len() - rest.len() + lane;
                }
                // The load proved the chunk fits.
                let Some(tail) = rest.get(ByteChunk::WIDTH..) else { break };
                rest = tail;
            }
            bytes.len() - rest.len() + rest.iter().take_while(|&&byte| scalar(byte)).count()
        }

        #[inline]
        fn in_range(chunk: ByteChunk, lo: u8, hi: u8) -> ByteChunk {
            chunk.ge(ByteChunk::splat(lo)).and(chunk.le(ByteChunk::splat(hi)))
        }

        /// Skips the ASCII subset of Rust's Pattern_White_Space.
        #[inline]
        pub fn skip_ascii_whitespace(bytes: &[u8]) -> usize {
            scan_run(
                bytes,
                |v| v.eq(ByteChunk::splat(b' ')).or(in_range(v, b'\t', b'\r')),
                |b| matches!(b, b' ' | b'\t'..=b'\r'),
            )
        }

        /// Skips the four whitespace bytes permitted by RFC 8259.
        #[inline]
        pub fn skip_json_whitespace(bytes: &[u8]) -> usize {
            scan_run(
                bytes,
                |v| {
                    v.eq(ByteChunk::splat(b' '))
                        .or(in_range(v, b'\t', b'\n'))
                        .or(v.eq(ByteChunk::splat(b'\r')))
                },
                |b| matches!(b, b' ' | b'\t' | b'\n' | b'\r'),
            )
        }

        /// Scans a run of ASCII letters, digits and underscores.
        #[inline]
        pub fn scan_ascii_ident_continue(bytes: &[u8]) -> usize {
            scan_run(
                bytes,
                |v| {
                    in_range(v.or(ByteChunk::splat(0x20)), b'a', b'z')
                        .or(in_range(v, b'0', b'9'))
                        .or(v.eq(ByteChunk::splat(b'_')))
                },
                |b| b.is_ascii_alphanumeric() || b == b'_',
            )
        }

        /// Scans a run of ASCII digits and underscores.
        #[inline]
        pub fn scan_ascii_digits_or_underscore(bytes: &[u8]) -> usize {
            scan_run(
                bytes,
                |v| in_range(v, b'0', b'9').or(v.eq(ByteChunk::splat(b'_'))),
                |b| b.is_ascii_digit() || b == b'_',
            )
        }

        /// Counts consecutive leading copies of a byte, up to the supplied limit.
        #[inline]
        pub fn count_leading_byte(bytes: &[u8], needle: u8, limit: usize) -> usize {
            let end = limit.min(bytes.len());
            let vector = ByteChunk::splat(needle);
            bytes.get(..end).map_or(0, |prefix| scan_run(prefix, |v| v.eq(vector), |b| b == needle))
        }

        #[inline]
        fn count_lanes<const STATS: bool>(
            mut bytes: &[u8],
            needle: u8,
        ) -> $crate::simd::CountedNewlines {
            let len = bytes.len();
            let vector = ByteChunk::splat(needle);
            let one = ByteChunk::splat(1);
            let mut count = 0;
            while let Some((chunk, tail)) =
                ByteChunk::load_unaligned(bytes).zip(bytes.get(ByteChunk::WIDTH..))
            {
                let mut lanes = chunk.eq(vector).and(one);
                bytes = tail;
                // Including the first chunk, each lane receives at most 255 increments.
                for _ in 1..255 {
                    let Some(chunk) = ByteChunk::load_unaligned(bytes) else { break };
                    let Some(tail) = bytes.get(ByteChunk::WIDTH..) else { break };
                    lanes = lanes.wrapping_add(chunk.eq(vector).and(one));
                    bytes = tail;
                }
                count += lanes.sum_bytes();
            }
            $crate::simd::CountedNewlines {
                count: count + bytes.iter().filter(|&&b| b == needle).count(),
                stats: $crate::simd::ScanCursorStats {
                    vector_chunks: if STATS && $hardware {
                        (len - bytes.len()) / ByteChunk::WIDTH
                    } else {
                        0
                    },
                    tail_bytes: if STATS && $hardware { bytes.len() } else { len },
                },
            }
        }

        /// Counts all occurrences of a byte.
        #[inline]
        pub fn count_byte(bytes: &[u8], needle: u8) -> usize {
            count_lanes::<false>(bytes, needle).count
        }

        /// Counts LF bytes.
        #[inline]
        pub fn count_newlines(bytes: &[u8]) -> usize {
            count_byte(bytes, b'\n')
        }

        /// Counts LF bytes and reports the number of full chunks and trailing bytes.
        #[inline]
        pub fn count_newlines_with_stats(bytes: &[u8]) -> $crate::simd::CountedNewlines {
            count_lanes::<true>(bytes, b'\n')
        }

        /// Visits LF byte offsets in ascending order.
        #[inline]
        pub fn for_each_newline(bytes: &[u8], mut f: impl FnMut(usize)) {
            let needle = ByteChunk::splat(b'\n');
            let mut rest = bytes;
            while let Some(chunk) = ByteChunk::load_unaligned(rest) {
                chunk.eq(needle).to_mask().for_each_set(bytes.len() - rest.len(), &mut f);
                let Some(tail) = rest.get(ByteChunk::WIDTH..) else { break };
                rest = tail;
            }
            let base = bytes.len() - rest.len();
            for (lane, &byte) in rest.iter().enumerate() {
                if byte == b'\n' {
                    f(base + lane);
                }
            }
        }

        /// Visits LF byte offsets in ascending order, stopping at the first error.
        #[inline]
        pub fn try_for_each_newline<E>(
            bytes: &[u8],
            mut f: impl FnMut(usize) -> Result<(), E>,
        ) -> Result<(), E> {
            let needle = ByteChunk::splat(b'\n');
            let mut rest = bytes;
            while let Some(chunk) = ByteChunk::load_unaligned(rest) {
                chunk.eq(needle).to_mask().try_for_each_set(bytes.len() - rest.len(), &mut f)?;
                let Some(tail) = rest.get(ByteChunk::WIDTH..) else { break };
                rest = tail;
            }
            let base = bytes.len() - rest.len();
            for (lane, &byte) in rest.iter().enumerate() {
                if byte == b'\n' {
                    f(base + lane)?;
                }
            }
            Ok(())
        }

        /// Returns the first quote or escape offset, or the input length.
        #[inline]
        pub fn find_string_or_escape(bytes: &[u8], quote: u8) -> usize {
            find_byte2(bytes, quote, b'\\').map_or(bytes.len(), |at| at)
        }

        /// Returns the first quote, backslash, or JSON control byte offset.
        #[inline]
        pub fn find_json_string_special(bytes: &[u8]) -> usize {
            scan_run(
                bytes,
                |v| {
                    v.ge(ByteChunk::splat(0x20))
                        .andnot(v.eq(ByteChunk::splat(b'"')).or(v.eq(ByteChunk::splat(b'\\'))))
                },
                |b| b >= 0x20 && b != b'"' && b != b'\\',
            )
        }

        /// Classifies structural punctuation in up to 64 bytes.
        #[inline]
        pub fn scan_structural_mask(bytes: &[u8]) -> $crate::simd::StructuralMask {
            let mut mask = $crate::simd::StructuralMask {
                braces: 0,
                quotes: 0,
                slashes: 0,
                backslashes: 0,
                newlines: 0,
                any: 0,
            };
            let bytes = bytes.first_chunk::<64>().map_or(bytes, |block| block.as_slice());
            let mut rest = bytes;
            while let Some(chunk) = ByteChunk::load_unaligned(rest) {
                let base = bytes.len() - rest.len();
                let eq = |b| chunk.eq(ByteChunk::splat(b));
                let packed = |lanes: ByteChunk| u64::from(lanes.compact_mask()) << base;
                mask.braces |= packed(eq(b'{').or(eq(b'}')));
                mask.quotes |= packed(eq(b'"').or(eq(b'\'')));
                mask.slashes |= packed(eq(b'/'));
                mask.backslashes |= packed(eq(b'\\'));
                mask.newlines |= packed(eq(b'\n'));
                let Some(tail) = rest.get(ByteChunk::WIDTH..) else { break };
                rest = tail;
            }
            let base = bytes.len() - rest.len();
            for (lane, &byte) in rest.iter().enumerate() {
                let bit = 1u64 << (base + lane);
                match byte {
                    b'{' | b'}' => mask.braces |= bit,
                    b'"' | b'\'' => mask.quotes |= bit,
                    b'/' => mask.slashes |= bit,
                    b'\\' => mask.backslashes |= bit,
                    b'\n' => mask.newlines |= bit,
                    _ => {}
                }
            }
            mask.any = mask.braces | mask.quotes | mask.slashes | mask.backslashes | mask.newlines;
            mask
        }

        /// Visits structural byte offsets and values in ascending order.
        #[inline]
        pub fn for_each_structural(bytes: &[u8], mut f: impl FnMut(usize, u8)) {
            for (index, block) in bytes.chunks(64).enumerate() {
                $crate::simd::ByteMask::new(scan_structural_mask(block).any, 1).for_each_set(
                    0,
                    |lane| {
                        if let Some(&byte) = block.get(lane) {
                            f(index * 64 + lane, byte);
                        }
                    },
                );
            }
        }

        /// Returns whether every byte is ASCII.
        #[inline]
        pub fn is_all_ascii(mut bytes: &[u8]) -> bool {
            if matches!(ByteChunk::WIDTH, 16 | 32) {
                while let Some((block, tail)) = bytes.split_first_chunk::<64>() {
                    let Some(a) = ByteChunk::load_unaligned(block) else { break };
                    let Some(b) = block
                        .get(ByteChunk::WIDTH..)
                        .and_then(|part| ByteChunk::load_unaligned(part))
                    else {
                        break;
                    };
                    let mut joined = a.or(b);
                    if ByteChunk::WIDTH == 16 {
                        let Some(c) =
                            block.get(32..).and_then(|part| ByteChunk::load_unaligned(part))
                        else {
                            break;
                        };
                        let Some(d) =
                            block.get(48..).and_then(|part| ByteChunk::load_unaligned(part))
                        else {
                            break;
                        };
                        joined = joined.or(c).or(d);
                    }
                    if joined.any_non_ascii() {
                        return false;
                    }
                    bytes = tail;
                }
            }
            while let Some(chunk) = ByteChunk::load_unaligned(bytes) {
                if chunk.any_non_ascii() {
                    return false;
                }
                let Some(tail) = bytes.get(ByteChunk::WIDTH..) else { break };
                bytes = tail;
            }
            bytes.iter().all(u8::is_ascii)
        }

        /// Returns the length of the common byte prefix.
        #[inline]
        pub fn common_prefix_len(mut a: &[u8], mut b: &[u8]) -> usize {
            let mut matched = 0;
            while let (Some(x), Some(y)) =
                (ByteChunk::load_unaligned(a), ByteChunk::load_unaligned(b))
            {
                if let Some(lane) = x.eq(y).to_mask().first_unset(ByteChunk::WIDTH) {
                    return matched + lane;
                }
                let (Some(a_tail), Some(b_tail)) =
                    (a.get(ByteChunk::WIDTH..), b.get(ByteChunk::WIDTH..))
                else {
                    break;
                };
                a = a_tail;
                b = b_tail;
                matched += ByteChunk::WIDTH;
            }
            matched + a.iter().zip(b).take_while(|(x, y)| x == y).count()
        }

        /// Returns the length of the common byte suffix.
        #[inline]
        pub fn common_suffix_len(mut a: &[u8], mut b: &[u8]) -> usize {
            let mut matched = 0;
            while a.len().min(b.len()) >= ByteChunk::WIDTH {
                let Some((a_head, a_end)) = a.split_at_checked(a.len() - ByteChunk::WIDTH) else {
                    break;
                };
                let Some((b_head, b_end)) = b.split_at_checked(b.len() - ByteChunk::WIDTH) else {
                    break;
                };
                let (Some(x), Some(y)) =
                    (ByteChunk::load_unaligned(a_end), ByteChunk::load_unaligned(b_end))
                else {
                    break;
                };
                if let Some(lane) = x.eq(y).to_mask().last_unset(ByteChunk::WIDTH) {
                    return matched + ByteChunk::WIDTH - 1 - lane;
                }
                a = a_head;
                b = b_head;
                matched += ByteChunk::WIDTH;
            }
            matched + a.iter().rev().zip(b.iter().rev()).take_while(|(x, y)| x == y).count()
        }
    };
}
