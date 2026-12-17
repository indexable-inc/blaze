//! An archive's paths in normal form: relative, `/`-separated, no empty, `.` or `..`
//! component, no trailing `/`, UTF-8. A path that cannot be put so is refused, never mended:
//! `..` is refused even where it would stay inside (`a/../b`), as a reader that took it would
//! have to trust the order of the directories it makes.

#![blaze::sans_io]

use blaze_own::{
    Alloc, AllocFailure, DropWith,
    cap::{BTreeMap, Vec},
    planted::Planted,
};

use crate::{
    error::{PathWhy, Why},
    plant::TarPlant,
    read::Tag,
};

/// `raw` in normal form, written to `out` (cleared first). An empty result is the top
/// directory itself, which only a directory entry may name. `plant` is the seam.
pub(crate) fn normalize<E>(
    raw: &[u8],
    most: u32,
    out: &mut Vec<u8>,
    plant: impl Planted<TarPlant>,
    path: fn(PathWhy) -> E,
    failure: fn(AllocFailure) -> E,
) -> Result<(), E> using alloc: Alloc<'_> {
    out.clear();
    path_length(raw, most).map_err(path)?;
    syntax(raw).map_err(path)?;
    out.try_reserve(raw.len()).map_err(failure)?;
    for part in raw.split(|&b| b == b'/') {
        match part {
            b"" | b"." => {}
            b".." if !plant.has(TarPlant::ParentUnchecked) => return Err(path(PathWhy::Parent)),
            part => {
                if !out.is_empty() {
                    out.push(b'/');
                }
                out.extend_from_slice(part);
            }
        }
    }
    Ok(())
}

pub(crate) fn path_length(bytes: &[u8], most: u32) -> Result<(), PathWhy> {
    match u32::try_from(bytes.len()) {
        Ok(len) if len <= most => Ok(()),
        Ok(len) => Err(PathWhy::TooLong { len, most }),
        Err(_) => Err(PathWhy::TooLong { len: u32::MAX, most }),
    }
}

/// What any path or target may not hold.
pub(crate) fn syntax(raw: &[u8]) -> Result<(), PathWhy> {
    // A caller may strip an archive's top directory. Reject drive prefixes
    // at component boundaries, even after dots or a stripped directory.
    if raw.first() == Some(&b'/')
        || raw.split(|&b| b == b'/').any(|p| matches!(p, [drive, b':', ..] if drive.is_ascii_alphabetic()))
    {
        return Err(PathWhy::Absolute);
    }
    if raw.contains(&0) {
        return Err(PathWhy::Nul);
    }
    if raw.contains(&b'\\') {
        return Err(PathWhy::Backslash);
    }
    if raw.contains(&b'\n') {
        return Err(PathWhy::Newline);
    }
    if raw.split(|&b| b == b'/').any(|part| part.eq_ignore_ascii_case(b".git")) {
        return Err(PathWhy::Repository);
    }
    core::str::from_utf8(raw).map(|_| ()).map_err(PathWhy::NotUtf8)
}

/// A component trie. Each edge owns just one name, so a deep path never copies all
/// its prefixes. Each component takes at most two ordered lookups, independent of link count
/// except for the logarithmic tree height.
pub(crate) struct Paths {
    edges: BTreeMap<(usize, Vec<u8>), usize>,
    nodes: Vec<Node>,
    key: (usize, Vec<u8>),
}

struct Node {
    parent: usize,
    role: Role,
    /// The node for the ASCII-lowercase spelling of the whole path. Its
    /// alias_role guards symlink traversals, never exact hard-link lookup.
    alias: usize,
    alias_role: AliasRole,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AliasRole {
    Vacant,
    Occupied,
    TargetParent,
    Symlink,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    Vacant,
    /// Required by an entry or a link target, but no explicit directory header yet.
    Parent,
    TargetParent,
    Directory,
    File,
    Symlink,
}

impl Paths {
    pub(crate) fn new() -> Self {
        Self { edges: BTreeMap::new(), nodes: Vec::new(), key: (0, Vec::new()) }
    }

    pub(crate) fn release(&mut self) using alloc: Alloc<'_> {
        // Map teardown runs ordinary drop glue, so release the linear keys first.
        while let Some(((_, name), _)) = self.edges.pop_first() {
            name.drop_with(alloc);
        }
        blaze_own::replace_linear(&mut self.edges, BTreeMap::new()).drop_with(alloc);
        self.nodes.clear_and_free();
        self.key.1.clear_and_free();
    }

    fn node(&self, id: usize) -> Result<&Node, Why> {
        self.nodes.get(id).ok_or(Why::PathConflict)
    }

    fn node_mut(&mut self, id: usize) -> Result<&mut Node, Why> {
        self.nodes.get_mut(id).ok_or(Why::PathConflict)
    }

    fn child(&mut self, parent: usize, name: &[u8]) -> Result<usize, Why> using alloc: Alloc<'_> {
        let folded_parent = self.node(parent)?.alias;
        let alias = self.intern(folded_parent, name, None)?;
        if parent == folded_parent && !name.iter().any(u8::is_ascii_uppercase) {
            return Ok(alias);
        }
        self.intern(parent, name, Some(alias))
    }

    fn intern(&mut self, parent: usize, name: &[u8], alias: Option<usize>) -> Result<usize, Why> using alloc: Alloc<'_> {
        self.key.0 = parent;
        self.key.1.clear();
        self.key.1.try_extend_from_slice(name).map_err(Why::Alloc)?;
        if alias.is_none() {
            self.key.1.make_ascii_lowercase();
        }
        if let Some(&id) = self.edges.get(&self.key) {
            return Ok(id);
        }
        let id = self.nodes.len();
        self.nodes.try_reserve(1).map_err(Why::Alloc)?;
        let key = blaze_own::replace_linear(&mut self.key, (0, Vec::new()));
        match self.edges.try_insert(key, id) {
            Ok(None) => {}
            Ok(Some(_)) => return Err(Why::PathConflict),
            Err(refused) => {
                let (key, _) = refused.value;
                let (_, empty) = blaze_own::replace_linear(&mut self.key, key);
                empty.drop_with(alloc);
                return Err(Why::Alloc(refused.why));
            }
        }
        self.nodes.push(Node {
            parent,
            role: Role::Vacant,
            alias: alias.unwrap_or(id),
            alias_role: AliasRole::Vacant,
        });
        Ok(id)
    }

    fn directory(&mut self, id: usize, needed: Role, plant: impl Planted<TarPlant>) -> Result<(), Why> {
        let alias = self.node(id)?.alias;
        let folded = &mut self.node_mut(alias)?.alias_role;
        match *folded {
            AliasRole::Symlink if !plant.has(TarPlant::ThroughLinkUnchecked) => return Err(Why::ThroughLink),
            AliasRole::Vacant | AliasRole::Occupied => {
                *folded = if needed == Role::TargetParent { AliasRole::TargetParent } else { AliasRole::Occupied };
            }
            AliasRole::Symlink | AliasRole::TargetParent => {}
        }
        let role = &mut self.node_mut(id)?.role;
        match *role {
            Role::File => return Err(Why::PathConflict),
            Role::Vacant | Role::Parent => *role = needed,
            Role::Symlink | Role::Directory | Role::TargetParent => {}
        }
        Ok(())
    }

    fn walk(&mut self, path: &[u8], plant: impl Planted<TarPlant>) -> Result<usize, Why> using alloc: Alloc<'_> {
        let mut id = 0;
        for part in path.split(|&b| b == b'/') {
            self.directory(id, Role::Parent, plant)?;
            id = self.child(id, part)?;
        }
        let alias = self.node(id)?.alias;
        if self.node(alias)?.alias_role == AliasRole::Symlink && !plant.has(TarPlant::ThroughLinkUnchecked) {
            return Err(Why::ThroughLink);
        }
        Ok(id)
    }

    pub(crate) fn record(
        &mut self,
        path: &[u8],
        tag: Tag,
        target: &[u8],
        resolved: &mut Vec<u8>,
        most: u32,
        plant: impl Planted<TarPlant>,
    ) -> Result<(), Why> using alloc: Alloc<'_> {
        if self.nodes.is_empty() {
            self.nodes.try_push(Node { parent: 0, role: Role::Directory, alias: 0, alias_role: AliasRole::Occupied })
                .map_err(|e| Why::Alloc(e.why))?;
        }
        let id = self.walk(path, plant)?;
        let node = self.node(id)?;
        match node.role {
            Role::Vacant => {}
            Role::Parent | Role::TargetParent if tag == Tag::Dir => {}
            Role::TargetParent if tag == Tag::Symlink => return Err(Why::UnderTarget),
            Role::Parent | Role::TargetParent => return Err(Why::PathConflict),
            Role::Directory | Role::File | Role::Symlink => return Err(Why::Duplicate),
        }
        let alias = node.alias;
        let folded = &mut self.node_mut(alias)?.alias_role;
        if tag == Tag::Symlink {
            match *folded {
                AliasRole::Vacant => *folded = AliasRole::Symlink,
                AliasRole::TargetParent => return Err(Why::UnderTarget),
                AliasRole::Occupied | AliasRole::Symlink => return Err(Why::PathConflict),
            }
        } else if *folded == AliasRole::Vacant {
            // Different spellings of ordinary files remain distinct. Only
            // symlinks must be excluded from this entire alias class.
            *folded = AliasRole::Occupied;
        }
        // Record the link before walking its own target, so even self-traversal is checked.
        let role = match tag {
            Tag::Dir => Role::Directory,
            Tag::File => Role::File,
            Tag::Symlink => Role::Symlink,
            Tag::HardLink => {
                normalize(target, most, resolved, plant, Why::Target, Why::Alloc)?;
                if resolved.is_empty() {
                    return Err(Why::Target(PathWhy::Empty));
                }
                if target.ends_with(b"/") || target.ends_with(b"/.") {
                    return Err(Why::Target(PathWhy::NotNormal));
                }
                let source = self.walk(resolved, plant)?;
                if self.node(source)?.role != Role::File {
                    return Err(Why::HardLinkTarget);
                }
                Role::File
            }
        };
        let node = self.node_mut(id)?;
        node.role = role;
        if tag == Tag::Symlink {
            let parent = node.parent;
            self.resolve(parent, path, target, most, resolved, plant)?;
        }
        Ok(())
    }

    fn resolve(
        &mut self,
        mut id: usize,
        link: &[u8],
        target: &[u8],
        most: u32,
        out: &mut Vec<u8>,
        plant: impl Planted<TarPlant>,
    ) -> Result<(), Why> using alloc: Alloc<'_> {
        out.clear();
        if target.is_empty() {
            return Err(Why::Target(PathWhy::Empty));
        }
        path_length(target, most).map_err(Why::Target)?;
        syntax(target).map_err(Why::Target)?;
        let space = link.len().checked_add(target.len()).ok_or(Why::Alloc(AllocFailure::CapacityOverflow {
            what: "resolved tar link", len: link.len(), additional: target.len(),
        }))?;
        out.try_reserve(space).map_err(Why::Alloc)?;
        if let Some(slash) = link.iter().rposition(|&b| b == b'/') {
            out.extend_from_slice(link.get(..slash).ok_or(Why::TargetEscapes)?);
        }
        let mut parts = target.split(|&b| b == b'/').peekable();
        while let Some(part) = parts.next() {
            match part {
                b"" | b"." => {}
                b".." => return Err(Why::TargetEscapes),
                part => {
                    id = self.child(id, part)?;
                    if parts.peek().is_some() {
                        self.directory(id, Role::TargetParent, plant)?;
                    }
                    if !out.is_empty() {
                        out.push(b'/');
                    }
                    out.extend_from_slice(part);
                }
            }
        }
        path_length(out, most).map_err(Why::Target)
    }
}
