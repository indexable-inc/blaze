//! Mach-O constants and export trie encoding, independent of native C images.

use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};
use crate::bytes;

/// `BIND_SPECIAL_DYLIB_FLAT_LOOKUP` (-2) in `dyld_chained_import_addend64`'s 16-bit
/// `lib_ordinal` (dyld reads a value above 0xFFF0 as a negative special ordinal): every import is
/// looked up among the libraries the image loads (NATIVE.md 3.5).
pub const FLAT_LOOKUP: u16 = 0xFFFE;

pub(crate) const MH_DYLIB: u32 = 6;
pub(crate) const MH_DYLDLINK: u32 = 0x4;
pub(crate) const MH_TWOLEVEL: u32 = 0x80;
pub(crate) const MH_NO_REEXPORTED_DYLIBS: u32 = 0x10_0000;
pub(crate) const LC_ID_DYLIB: u32 = 0xD;
pub(crate) const LC_DYLD_EXPORTS_TRIE: u32 = 0x8000_0033;
/// `N_SECT | N_EXT`: a defined external symbol.
pub(crate) const N_SECT_EXT: u8 = 0x0E | 0x01;
pub(crate) const EXPORT_KIND_REGULAR: u64 = 0;
#[cfg(feature = "native")]
pub(crate) const EXPORT_KIND_THREAD_LOCAL: u64 = 1;
/// 1.0.0: the image's own versions, and what it asks of every library but libSystem.
pub(crate) const DYLIB_VERSION: u32 = 1 << 16;
const TRIE_PASSES: u32 = 32;

/// One edge of the export trie: `label` (a piece of a name) leads to node `child`.
#[derive(Clone, Copy)]
struct Edge<'n> {
    label: &'n [u8],
    child: u32,
}

/// A node of the export trie: an export's (flags, address) if a name ends here, and its edges.
#[blaze::linear]
struct Node<'n> {
    terminal: Option<(u64, u64)>,
    edges: Vec<Edge<'n>>,
}

impl<'n, 'a> DropWith<Alloc<'a>> for Node<'n> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.edges.drop_with(alloc);
    }
}

/// Failure encoding a Mach-O `LC_DYLD_EXPORTS_TRIE` blob.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum TrieError {
    Shape { what: &'static str, at: u64 },
    TooLarge { what: &'static str, len: u64 },
    Alloc,
}

/// Encodes a Mach-O export trie (`<mach-o/loader.h>`, `LC_DYLD_EXPORTS_TRIE`) over sorted, unique
/// `(name, flags, address)` entries: one home shared by the executable and native dylib writers
/// (Rule #30). Built without recursion: names are inserted in sorted order (each edge list stays
/// in name order), nodes are laid in preorder by an explicit stack, and offsets settle in passes
/// until no ULEB grows.
pub(crate) fn encode_export_trie<'n>(
    entries: &[(&'n [u8], u64, u64)],
) -> Result<Vec<u8>, TrieError> using alloc: Alloc<'_> {
    let mut nodes = LinearGuard::new(Vec::<Node<'n>>::new(), move |v| v.drop_with_alloc_elems(alloc));
    nodes.push(Node { terminal: None, edges: Vec::new() });
    let mut previous: Option<&[u8]> = None;
    for &(name, flags, at) in entries.iter() {
        if name.is_empty() || name.contains(&0) {
            return Err(TrieError::Shape { what: "an export name that is empty or holds a NUL", at });
        }
        if previous.is_some_and(|p| p >= name) {
            return Err(TrieError::Shape { what: "exports not sorted by name, or one name twice", at });
        }
        previous = Some(name);
        let terminal = Some((flags, at));
        let mut node = 0usize;
        let mut rest: &'n [u8] = name;
        loop {
            let found = nodes
                .get(node)
                .and_then(|n| n.edges.iter().position(|e| e.label.first() == rest.first()));
            let Some(k) = found else {
                let leaf = u32::try_from(nodes.len()).map_err(|_| TrieError::TooLarge {
                    what: "export trie node count",
                    len: u64::try_from(nodes.len()).unwrap_or(u64::MAX),
                })?;
                nodes.push(Node { terminal, edges: Vec::new() });
                if node < nodes.len() {
                    nodes.as_mut_slice()[node].edges.push(Edge { label: rest, child: leaf });
                }
                break;
            };
            let Some(edge) = nodes.get(node).and_then(|n| n.edges.get(k)).copied() else {
                return Err(TrieError::Shape { what: "export trie edge index out of bounds", at });
            };
            let common = edge.label.iter().zip(rest.iter()).take_while(|(a, b)| a == b).count();
            if common < edge.label.len() {
                // Split the edge at the common prefix: a new node takes the edge's tail.
                let mid = u32::try_from(nodes.len()).map_err(|_| TrieError::TooLarge {
                    what: "export trie node count",
                    len: u64::try_from(nodes.len()).unwrap_or(u64::MAX),
                })?;
                let mut edges = Vec::<Edge<'n>>::new();
                let tail = edge.label.get(common..).unwrap_or(&[]);
                let head = edge.label.get(..common).unwrap_or(&[]);
                edges.push(Edge { label: tail, child: edge.child });
                nodes.push(Node { terminal: None, edges });
                // The edge above was read from this node, and appending a node preserves both indices.
                nodes.as_mut_slice()[node].edges[k] = Edge { label: head, child: mid };
            }
            rest = rest.get(common..).unwrap_or(&[]);
            let next_child = nodes
                .get(node)
                .and_then(|n| n.edges.get(k))
                .map(|e| e.child)
                .ok_or(TrieError::Shape { what: "export trie child missing", at })?;
            node = usize::try_from(next_child).map_err(|_| TrieError::TooLarge {
                what: "export trie node index",
                len: u64::from(next_child),
            })?;
            if rest.is_empty() {
                if node >= nodes.len() {
                    return Err(TrieError::Shape { what: "export trie node missing", at });
                }
                let cur = &mut nodes.as_mut_slice()[node];
                if cur.terminal.is_some() {
                    return Err(TrieError::Shape { what: "one export name twice", at });
                }
                cur.terminal = terminal;
                break;
            }
        }
    }

    // Preorder, children in name order.
    let mut order = LinearGuard::new(Vec::<u32>::with_capacity(nodes.len()), move |v| v.drop_with(alloc));
    let mut stack = LinearGuard::new(Vec::<u32>::new(), move |v| v.drop_with(alloc));
    stack.push(0);
    while let Some(n) = stack.pop() {
        order.push(n);
        let Ok(n_idx) = usize::try_from(n) else {
            return Err(TrieError::TooLarge { what: "export trie node index", len: u64::from(n) });
        };
        if let Some(cur) = nodes.get(n_idx) {
            for e in cur.edges.iter().rev() {
                stack.push(e.child);
            }
        }
    }
    for node in nodes.iter() {
        if node.edges.len() > usize::from(u8::MAX) {
            return Err(TrieError::TooLarge {
                what: "an export trie node's one-byte child count",
                len: u64::try_from(node.edges.len()).unwrap_or(u64::MAX),
            });
        }
    }
    let info_len = |node: &Node<'_>| node.terminal.map_or(0, |(flags, at)| blaze_leb128::len_u64(flags) as u64 + blaze_leb128::len_u64(at) as u64);
    let mut offset = LinearGuard::new(Vec::<u64>::with_capacity(nodes.len()), move |v| v.drop_with(alloc));
    offset.resize(nodes.len(), 0);
    let mut passes = 0u32;
    let total = loop {
        passes += 1;
        if passes > TRIE_PASSES {
            return Err(TrieError::Shape { what: "the export trie's offsets did not settle", at: 0 });
        }
        let mut at = 0u64;
        let mut changed = false;
        for &n in order.iter() {
            let Ok(n_idx) = usize::try_from(n) else {
                return Err(TrieError::TooLarge { what: "export trie node index", len: u64::from(n) });
            };
            let Some(node) = nodes.get(n_idx) else {
                return Err(TrieError::Shape { what: "export trie node out of bounds", at: 0 });
            };
            if offset.get(n_idx).copied() != Some(at) {
                if let Some(slot) = offset.get_mut(n_idx) {
                    *slot = at;
                }
                changed = true;
            }
            let info = info_len(node);
            at += blaze_leb128::len_u64(info) as u64 + info + 1;
            for e in node.edges.iter() {
                let child_idx = usize::try_from(e.child).map_err(|_| TrieError::TooLarge {
                    what: "export trie child index",
                    len: u64::from(e.child),
                })?;
                let child_off = offset.get(child_idx).copied().unwrap_or(0);
                let label_len = u64::try_from(e.label.len()).unwrap_or(u64::MAX);
                at += label_len + 1 + blaze_leb128::len_u64(child_off) as u64;
            }
        }
        if !changed {
            break at;
        }
    };

    let total_usize = usize::try_from(total).map_err(|_| TrieError::TooLarge { what: "export trie size", len: total })?;
    let mut trie = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    trie.try_reserve(total_usize).map_err(|_| TrieError::Alloc)?;
    for &n in order.iter() {
        let Ok(n_idx) = usize::try_from(n) else {
            return Err(TrieError::TooLarge { what: "export trie node index", len: u64::from(n) });
        };
        let Some(node) = nodes.get(n_idx) else {
            return Err(TrieError::Shape { what: "export trie node out of bounds", at: 0 });
        };
        bytes::uleb(&mut trie, info_len(node));
        if let Some((flags, at)) = node.terminal {
            bytes::uleb(&mut trie, flags);
            bytes::uleb(&mut trie, at);
        }
        let child_count = u8::try_from(node.edges.len()).map_err(|_| TrieError::TooLarge {
            what: "an export trie node's one-byte child count",
            len: u64::try_from(node.edges.len()).unwrap_or(u64::MAX),
        })?;
        trie.push(child_count);
        for e in node.edges.iter() {
            trie.extend_from_slice(e.label);
            trie.push(0);
            let child_idx = usize::try_from(e.child).map_err(|_| TrieError::TooLarge {
                what: "export trie child index",
                len: u64::from(e.child),
            })?;
            let child_off = offset.get(child_idx).copied().unwrap_or(0);
            bytes::uleb(&mut trie, child_off);
        }
    }
    let written = u64::try_from(trie.len()).unwrap_or(u64::MAX);
    if written != total {
        return Err(TrieError::Shape { what: "the export trie's size changed between its measure and its write", at: total });
    }
    Ok(LinearGuard::dismiss(trie))
}

