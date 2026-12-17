//! Interning a name made of parts (`target_` and a key, `tool::lint`, `f` and a digit string)
//! without first joining them on the heap.

use crate::Symbol;

/// Parts up to this many bytes in all are joined on the stack.
const STACK: usize = 64;

impl Symbol {
    /// [`Symbol::intern`] of `parts` joined, with no heap allocation when they come to at most
    /// 64 bytes. Reject oversized joins before allocation.
    pub fn intern_concat(parts: &[&str]) -> Symbol {
        // Reject lengths the record cannot represent before allocating the joined text.
        let Some(len) = parts
            .iter()
            .try_fold(0usize, |sum, part| sum.checked_add(part.len()))
            .filter(|&len| crate::typed::fits_record(len))
        else {
            crate::space::capacity_exhausted("concatenated symbol exceeds the record length limit");
        };
        let mut stack = [0u8; STACK];
        if let Some(buf) = stack.get_mut(..len) {
            // The checked sum above equals the flattened byte count. Copy whole
            // UTF-8 strings, falling through to String if validation ever fails.
            for (to, byte) in buf.iter_mut().zip(parts.iter().flat_map(|part| part.bytes())) {
                *to = byte;
            }
            if let Ok(text) = core::str::from_utf8(buf) {
                return Symbol::intern(text);
            }
        }
        // alloc: a name longer than 64 bytes, as the joined copies did
        let mut joined = String::with_capacity(len);
        for part in parts {
            joined.push_str(part);
        }
        Symbol::intern(&joined)
    }
}

#[cfg(test)]
mod tests {
    use crate::Symbol;

    #[test]
    #[should_panic(expected = "concatenated symbol exceeds the record length limit")]
    fn oversized_join_is_rejected_before_allocation() {
        let part = "x".repeat(1 << 16);
        let parts = vec![part.as_str(); 1 << 16];
        Symbol::intern_concat(&parts);
    }

    /// The copies this replaced: the parts joined into a growable buffer, then interned.
    fn joined_reference(parts: &[&str]) -> Symbol {
        let mut text = Vec::new();
        for part in parts {
            text.extend_from_slice(part.as_bytes());
        }
        Symbol::intern(core::str::from_utf8(&text).expect("two names joined"))
    }

    #[test]
    fn same_symbol_as_joining_first() {
        let long = "x".repeat(70);
        let cases: &[&[&str]] = &[
            &[],
            &[""],
            &["target_", "os"],
            &["target_", ""],
            &["clippy", "::", "needless_return"],
            &["rustdoc", "::", "broken_intra_doc_links"],
            &["f", "0"],
            &["f", "18446744073709551615"],
            &["Ünï", "cödé"],
            &[&long],
            &["target_", &long],
            &[&long[..60], "::", "four"],
        ];
        for parts in cases {
            assert_eq!(Symbol::intern_concat(parts), joined_reference(parts), "{parts:?}");
            assert_eq!(Symbol::intern_concat(parts).as_str(), parts.concat());
        }
    }
}
