//! A key-value store (packages/runtime/std.md, "The rest of the set", `Kv`): get, put,
//! delete and list by a typed [`Key`], values as bytes in the caller's allocator. Made from a
//! [`Dir`] ([`Kv::beneath`]) and never reaching further than it: a lower capability makes the
//! higher one. It is what a host with no files may offer in their place.
//!
//! Rights are the directory's: a `Kv<ReadOnly>` gets and lists, a `Kv<ReadWrite>` also puts
//! and deletes, and [`Kv::read_only`] narrows.
//!
//! **Durability is said at every put and delete**, as for files ([`blaze_runtime::fs`]): each has an
//! `_unsynced` form that never waits for the device, a `_synced` form that does, and a form
//! that takes a [`Durable`] and picks one at run time. There is no default.
//!
//! | call | after a crash the key holds |
//! |---|---|
//! | `put_synced` returned | exactly the value |
//! | `put_unsynced` returned | what it held durably before, or any prefix of the value |
//! | `delete_synced` returned | nothing |
//! | `delete_unsynced` returned | nothing, or what it held |
//!
//! A reader always sees a key's old value or its new, never a part, crash or no crash
//! between: a put replaces all at once.
//!
//! **Provider.** Real, over [`Dir`]: a key is a file of its name beneath the store's
//! directory, a put is a [`Dir::publish`] of the value's bytes (a temporary file beside the
//! key, renamed over it; its name starts with a `.`, which no key does, so one left by a
//! crash is never listed), and a delete is a remove. A host that offers a store directly (a
//! wasm worker's) would be a second provider; none exists yet.

#![cfg_attr(not(test), no_std)]
#![deny(unsafe_code)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(
    allocator_ext,
    atomic_internals,
    auto_traits,
    coerce_unsized,
    const_cmp,
    const_trait_impl,
    contracts,
    core_intrinsics,
    custom_inner_attributes,
    default_field_values,
    fn_static,
    freeze,
    generic_atomic,
    intrinsics,
    macro_attr,
    marker_trait_attr,
    negative_impls,
    portable_simd,
    register_tool,
    rustc_attrs,
    specialization,
    thread_local,
    type_info,
    unsize
)]
#![allow(
    internal_features,
    reason = "`core_intrinsics` for the one reflection intrinsic `own::raw` asks directly \
              (`type_id_vtable`, of an unsized type); `atomic_internals` for the bound of \
              `Atomic<T>` (`AtomicPrimitive`), which `own`'s one `Owns` impl for every atomic \
              has to name; `rustc_attrs` for `#[rustc_comptime]` on `own`'s walk, which calls \
              reflection's compile-time-only functions and so is compile-time-only itself"
)]
#![allow(
    incomplete_features,
    reason = "`contracts`: nightly's `#[core::contracts::ensures]`, the one contract form both \
              builders read"
)]
#![register_tool(blaze)]

pub mod blobs;
pub mod cache;
#[cfg(test)]
mod tests;

use core::fmt;

use blaze_mem::Frame;
use blaze_own::{FixedString, Vec};

use blaze_runtime::{
    Stopped,
    cx::Cx,
    fs::{Content, Dir, Durable, FsError, FsKind, ReadOnly, ReadWrite, Rights, Unsynced},
    mem::Bytes,
    path::Path,
};

/// The most bytes in a key.
pub const KEY_MOST: usize = 128;

/// A key: 1 to [`KEY_MOST`] bytes of letters, digits, `-`, `_` and `.`, not starting with a
/// `.`. So a key is one file's name as it is written, with no encoding between them.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)] // clone: a refcount
pub struct Key(Path);

/// What [`Key::new`] refused.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub struct KeyError {
    /// The refused key, inline: its first [`KEY_MOST`] bytes, cut at a character's boundary
    /// (a key is never longer, so only a [`KeyWhy::TooLong`] one is cut; `len` says by how
    /// much).
    pub key: FixedString<KEY_MOST>,
    /// The refused key's length in bytes.
    pub len: usize,
    pub why: KeyWhy,
}

impl KeyError {
    /// `raw` refused for `why`, its start kept inline: no allocation.
    #[blaze::pure]
    #[blaze::nopanic(trusted = "str::get(..cut) returns Option and core::str::is_char_boundary's internal check never panics")]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn of(raw: &str, why: KeyWhy) -> KeyError {
        let mut cut = raw.len().min(KEY_MOST);
        while !raw.is_char_boundary(cut) {
            cut = cut.saturating_sub(1);
        }
        let mut key = FixedString::new();
        // It fits: `cut` is at most `KEY_MOST`, the string's room.
        if let Some(prefix) = raw.get(..cut) {
            let _fits = key.try_push_str(prefix);
        }
        KeyError { key, len: raw.len(), why }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KeyWhy {
    Empty,
    /// More than [`KEY_MOST`] bytes.
    TooLong,
    /// It starts with a `.`.
    Hidden,
    /// A byte that is no letter, digit, `-`, `_` or `.`.
    BadByte,
}

impl KeyWhy {
    const fn says(self) -> &'static str {
        match self {
            KeyWhy::Empty => "is empty",
            KeyWhy::TooLong => "is longer than 128 bytes",
            KeyWhy::Hidden => "starts with a `.`",
            KeyWhy::BadByte => "holds a byte that is no letter, digit, `-`, `_` or `.`",
        }
    }
}

impl fmt::Display for KeyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.len > self.key.len() {
            true => write!(f, "key {:?}.. ({} bytes) {}", self.key.as_str(), self.len, self.why.says()),
            false => write!(f, "key {:?} {}", self.key.as_str(), self.why.says()),
        }
    }
}

impl core::error::Error for KeyError {}

/// Why `raw` is no key, if it is not.
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
pub const fn refused(raw: &str) -> Option<KeyWhy> {
    let bytes = raw.as_bytes();
    if bytes.is_empty() {
        return Some(KeyWhy::Empty);
    }
    if bytes.len() > KEY_MOST {
        return Some(KeyWhy::TooLong);
    }
    if bytes[0] == b'.' {
        return Some(KeyWhy::Hidden);
    }
    let mut at = 0;
    while at < bytes.len() {
        if !(bytes[at].is_ascii_alphanumeric() || bytes[at] == b'-' || bytes[at] == b'_' || bytes[at] == b'.') {
            return Some(KeyWhy::BadByte);
        }
        at += 1;
    }
    None
}

impl Key {
    /// `raw` as a key, or why it is none.
    ///
    /// The contract: a key is 1 to [`KEY_MOST`] bytes.
    #[core::contracts::ensures(|r: &Result<Key, KeyError>| match r {
        Ok(key) => !key.as_str().is_empty() && key.as_str().len() <= KEY_MOST,
        Err(_) => true,
    })]
    #[blaze::pure]
    #[blaze::nonblocking]
    pub fn new(raw: &str) -> Result<Key, KeyError> {
        if let Some(why) = refused(raw) {
            return Err(KeyError::of(raw, why));
        }
        Ok(Key(Path::new(raw).expect("a key is one part of a relative path")))
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }

    /// The file a key is, beneath its store's directory.
    fn path(&self) -> &Path {
        &self.0
    }
}

impl fmt::Display for Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl fmt::Debug for Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Key({:?})", self.as_str())
    }
}

impl TryFrom<&str> for Key {
    type Error = KeyError;

    #[blaze::pure]
    #[blaze::nonblocking]
    fn try_from(raw: &str) -> Result<Key, KeyError> {
        Key::new(raw)
    }
}

/// What a store call was.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KvOp {
    Get,
    Has,
    Put,
    Delete,
    List,
}

/// A store call that failed: the call, the key (none for a list) and the file call under it,
/// which names the file and how it failed.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub struct KvError {
    pub op: KvOp,
    pub key: Option<Key>,
    pub under: FsError,
}

impl fmt::Display for KvError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.key {
            Some(key) => write!(f, "bstd::kv {:?} of key {key}: {}", self.op, self.under),
            None => write!(f, "bstd::kv {:?} of the store: {}", self.op, self.under),
        }
    }
}

impl core::error::Error for KvError {}

impl KvError {
    /// The stop, if the wait under it stopped.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn stopped(&self) -> Option<&Stopped> {
        self.under.stopped()
    }
}

/// A key-value store beneath a directory: from [`Kv::beneath`].
pub struct Kv<#[blaze::linear] P: Rights> {
    dir: Dir<P>,
    #[cfg(test)]
    pub(crate) unsynced: bool,
}

impl<#[blaze::linear] P: Rights> Clone for Kv<P> {
    fn clone(&self) -> Kv<P> {
        // clone: authority held, copied: refcounts.
        Kv {
            dir: self.dir.clone(),
            #[cfg(test)]
            unsynced: self.unsynced,
        }
    }
}

impl<#[blaze::linear] P: Rights> fmt::Debug for Kv<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Kv({:?})", self.dir)
    }
}

impl<#[blaze::linear] P: Rights> Kv<P> {
    /// The store whose keys are the files of `dir`, with `dir`'s rights.
    pub fn beneath(dir: &Dir<P>) -> Kv<P> {
        // clone: authority held, copied: refcounts.
        Kv {
            dir: dir.clone(),
            #[cfg(test)]
            unsynced: false,
        }
    }

    /// The same store, read only.
    pub fn read_only(&self) -> Kv<ReadOnly> {
        Kv {
            dir: self.dir.read_only(),
            #[cfg(test)]
            unsynced: self.unsynced,
        }
    }

    fn refuse(op: KvOp, key: Option<&Key>, under: FsError) -> KvError {
        // clone: an error's name of its key, a refcount.
        KvError { op, key: key.cloned(), under }
    }

    /// The value of `key` added to `into`: how many bytes, or `None` when the store has no
    /// such key (then `into` is as it was).
    pub fn get(&self, cx: &Cx, key: &Key, into: &mut Bytes<'_>) -> Result<Option<usize>, KvError> {
        match self.dir.read_all(cx, key.path(), into) {
            Ok(read) => Ok(Some(read)),
            Err(error) if error.kind == FsKind::NotFound => Ok(None),
            Err(error) => Err(Self::refuse(KvOp::Get, Some(key), error)),
        }
    }

    /// Whether the store has `key`.
    pub fn has(&self, cx: &Cx, key: &Key) -> Result<bool, KvError> {
        match self.dir.stat(cx, key.path()) {
            Ok(found) => Ok(found.is_some_and(|meta| !meta.dir)),
            Err(error) => Err(Self::refuse(KvOp::Has, Some(key), error)),
        }
    }

    /// Every key of the store, sorted, in `frame`. A file beneath the directory that is no
    /// key's (in a directory of its own, or with a name no [`Key`] has) is not the store's
    /// and is not listed. A key is one part of a path, so the store's own folder is listed one
    /// level ([`blaze_runtime::fs::Dir::own_entries_if_there`]), never at depth: a folder beneath it is skipped
    /// unread.
    pub fn list<'a>(&self, cx: &Cx, frame: &'a Frame) -> Result<Vec<Key, &'a Frame>, KvError> {
        let listed = self.dir.own_entries_if_there(cx).map_err(|error| Self::refuse(KvOp::List, None, error))?;
        let mut keys = Vec::new_in(frame);
        let Some(entries) = listed else { return Ok(keys) };
        for (name, kind) in entries.iter() {
            if kind == blaze_runtime::fs::EntryKind::Dir {
                continue;
            }
            let Ok(key) = Key::new(name) else { continue };
            keys.try_reserve(1).map_err(|_| {
                let stopped = Stopped::OutOfMemory { arena: "bstd::kv list", asked: size_of::<Key>() };
                // clone: an error's name of the store's directory, a refcount.
                let under = FsError { op: blaze_runtime::fs::FsOp::List, path: self.dir.name().clone(), kind: FsKind::Stopped(stopped) };
                Self::refuse(KvOp::List, None, under)
            })?;
            keys.push(key);
        }
        Ok(keys)
    }
}

impl Kv<ReadWrite> {
    /// `key` made to hold `value`, as durably as `durable` says: [`Kv::put_unsynced`],
    /// ordering barrier ([`Durable::Barrier`]), or [`Kv::put_synced`], chosen at run time.
    pub fn put(&self, cx: &Cx, key: &Key, value: &[u8], durable: Durable) -> Result<(), KvError> {
        match durable {
            Durable::No => self.put_unsynced(cx, key, value, Unsynced::No),
            Durable::Started => self.put_unsynced(cx, key, value, Unsynced::Started),
            Durable::Barrier => self
                .dir
                .publish_barrier(cx, key.path(), Content::bytes(value))
                .map(|_| ())
                .map_err(|error| Self::refuse(KvOp::Put, Some(key), error)),
            Durable::Yes => self.put_synced(cx, key, value),
        }
    }

    /// `key` made to hold `value`, all at once for a reader, with nothing synced: it never
    /// waits for the device. After a crash the key holds what it held durably before, or any
    /// prefix of `value`.
    pub fn put_unsynced(&self, cx: &Cx, key: &Key, value: &[u8], unsynced: Unsynced) -> Result<(), KvError> {
        match self.dir.publish_unsynced(cx, key.path(), Content::bytes(value), unsynced) {
            Ok(_) => Ok(()),
            Err(error) => Err(Self::refuse(KvOp::Put, Some(key), error)),
        }
    }

    /// `key` made to hold `value`, durably and all at once: once this returns, a crash keeps
    /// it; before, a crash keeps the old value or the new, never a part. It waits for the
    /// device.
    pub fn put_synced(&self, cx: &Cx, key: &Key, value: &[u8]) -> Result<(), KvError> {
        #[cfg(test)]
        if self.unsynced {
            return self.put_unsynced(cx, key, value, Unsynced::No);
        }
        self.dir.publish_synced(cx, key.path(), Content::bytes(value))
            .map(|_| ())
            .map_err(|error| Self::refuse(KvOp::Put, Some(key), error))
    }

    /// `key` gone from the store, as durably as `durable` says; gone already is done.
    /// [`Kv::delete_unsynced`] or [`Kv::delete_synced`], chosen at run time.
    pub fn delete(&self, cx: &Cx, key: &Key, durable: Durable) -> Result<(), KvError> {
        match durable {
            Durable::No | Durable::Barrier => self.delete_unsynced(cx, key, Unsynced::No),
            Durable::Started => self.delete_unsynced(cx, key, Unsynced::Started),
            Durable::Yes => self.delete_synced(cx, key),
        }
    }

    /// `key` gone from the store, with nothing synced: a crash may bring it back.
    pub fn delete_unsynced(&self, cx: &Cx, key: &Key, unsynced: Unsynced) -> Result<(), KvError> {
        self.dir
            .remove_unsynced(cx, key.path(), unsynced)
            .map_err(|error| Self::refuse(KvOp::Delete, Some(key), error))
    }

    /// `key` gone from the store, and a crash keeps it gone. It waits for the device.
    pub fn delete_synced(&self, cx: &Cx, key: &Key) -> Result<(), KvError> {
        self.dir.remove_synced(cx, key.path()).map_err(|error| Self::refuse(KvOp::Delete, Some(key), error))
    }
}
