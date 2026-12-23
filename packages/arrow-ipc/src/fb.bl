//! Flatbuffers, the few forms Arrow's messages use: tables of scalars and offsets, vectors of
//! offsets and of structs, strings.
//!
//! [`Builder`] writes back to front as flatbuffers does (a child before its parent, so every
//! offset points forward), into a buffer kept reversed: a position is a distance from the end,
//! and [`Builder::try_finish`] turns it around once. [`Tab`] reads a table in place, every offset
//! and length held to the buffer.

use core::alloc::Allocator;

use blaze_int::Int;
use blaze_own::{Erased, cap, replace_linear};

use crate::IpcError;

/// A table's fields, by slot, as they are added.
pub(crate) struct TableStart {
    start: usize,
    /// Each slot's field's position; 0 where the table has none.
    slots: [usize; 8],
    top: usize,
}

pub(crate) struct Builder<A: Allocator> {
    /// The bytes so far, last byte first.
    rev: cap::Vec<u8>,
    storage: A,
    error: Option<IpcError>,
}

impl<A: Allocator> Drop for Builder<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.rev, cap::Vec::new()).drop_with_fn(&self.storage, drop);
    }
}

impl<A: Allocator> Builder<A> {
    pub(crate) fn new_in(alloc: A) -> Builder<A> {
        Builder { rev: cap::Vec::new(), storage: alloc, error: None }
    }

    /// Zeros until `extra` more bytes leave the position a multiple of `align`.
    fn pad(&mut self, align: usize, extra: usize) {
        let erased = Erased::new(&self.storage);
        with alloc = erased.handle() {
            while (self.rev.len() + extra) % align != 0 {
                self.rev.push(0);
            }
        }
    }

    /// `bytes`, in their order, before what is there.
    fn raw(&mut self, bytes: &[u8]) {
        let erased = Erased::new(&self.storage);
        with alloc = erased.handle() {
            self.rev.extend_from_iter(bytes.iter().rev().copied());
        }
    }

    /// A scalar of `N` bytes, aligned to `N`: its position.
    fn scalar<const N: usize>(&mut self, le: [u8; N]) -> usize {
        self.pad(N, 0);
        self.raw(&le);
        self.rev.len()
    }

    /// An offset to what is at `target`: its position.
    fn uoffset(&mut self, target: usize) -> usize {
        self.pad(4, 0);
        let at = self.rev.len() + 4;
        let distance = u32::try_from(at - target).unwrap_or(u32::MAX);
        self.raw(&distance.to_le_bytes());
        at
    }

    fn length(&mut self, len: usize) -> usize {
        self.scalar(u32::try_from(len).unwrap_or(u32::MAX).to_le_bytes())
    }

    pub(crate) fn string(&mut self, text: &str) -> usize {
        self.pad(4, text.len() + 1);
        self.raw(&[0]);
        self.raw(text.as_bytes());
        self.length(text.len())
    }

    /// A vector of offsets to `targets`.
    pub(crate) fn offsets(&mut self, targets: &[usize]) -> usize {
        self.pad(4, 4 * targets.len());
        for target in targets.iter().rev() {
            self.uoffset(*target);
        }
        self.length(targets.len())
    }

    /// A vector of `count` structs of 8-aligned fields, `bytes` in their order.
    pub(crate) fn structs(&mut self, bytes: &[u8], count: usize) -> usize {
        self.pad(8, bytes.len());
        self.raw(bytes);
        self.length(count)
    }

    pub(crate) fn start(&self) -> TableStart {
        TableStart { start: self.rev.len(), slots: [0; 8], top: 0 }
    }

    fn slot(&mut self, table: &mut TableStart, slot: usize, at: usize) {
        let Some(field) = table.slots.get_mut(slot) else {
            self.error = Some(IpcError::Flatbuffer { what: "table slot out of range", at });
            return;
        };
        *field = at;
        table.top = table.top.max(slot + 1);
    }

    pub(crate) fn u8(&mut self, table: &mut TableStart, slot: usize, value: u8) {
        let at = self.scalar([value]);
        self.slot(table, slot, at);
    }

    pub(crate) fn bool(&mut self, table: &mut TableStart, slot: usize, value: bool) {
        self.u8(table, slot, u8::from(value));
    }

    pub(crate) fn i16(&mut self, table: &mut TableStart, slot: usize, value: i16) {
        let at = self.scalar(value.to_le_bytes());
        self.slot(table, slot, at);
    }

    pub(crate) fn i32(&mut self, table: &mut TableStart, slot: usize, value: i32) {
        let at = self.scalar(value.to_le_bytes());
        self.slot(table, slot, at);
    }

    pub(crate) fn i64(&mut self, table: &mut TableStart, slot: usize, value: i64) {
        let at = self.scalar(value.to_le_bytes());
        self.slot(table, slot, at);
    }

    pub(crate) fn offset(&mut self, table: &mut TableStart, slot: usize, target: usize) {
        let at = self.uoffset(target);
        self.slot(table, slot, at);
    }

    /// The table of the fields added since `table` began, and its vtable before it: its
    /// position.
    pub(crate) fn end(&mut self, table: TableStart) -> usize {
        self.pad(4, 0);
        // The vtable immediately precedes the table, so its length is the back offset.
        let back = u16::try_from(4 + 2 * table.top).unwrap_or(u16::MAX);
        self.raw(&i32::from(back).to_le_bytes());
        let at = self.rev.len();
        for &field in table.slots.iter().take(table.top).rev() {
            let offset = if field == 0 { 0 } else { at - field };
            self.raw(&u16::try_from(offset).unwrap_or(u16::MAX).to_le_bytes());
        }
        self.raw(&u16::try_from(at - table.start).unwrap_or(u16::MAX).to_le_bytes());
        self.raw(&back.to_le_bytes());
        at
    }

    /// The buffer, `root` its root table, its length a multiple of 8.
    pub(crate) fn try_finish(&mut self, root: usize) -> Result<&[u8], IpcError> {
        if let Some(error) = self.error {
            return Err(error);
        }
        self.pad(8, 4);
        self.uoffset(root);
        self.rev.as_mut_slice().reverse();
        Ok(self.rev.as_slice())
    }
}

/// `bytes[at..at + N]`, or why not.
fn take<const N: usize>(bytes: &[u8], at: usize) -> Result<[u8; N], IpcError> {
    let end = at.checked_add(N).ok_or(IpcError::Flatbuffer { what: "an offset past the buffer", at })?;
    let bad = IpcError::Flatbuffer { what: "a field past the buffer", at };
    let field = bytes.get(at..end).ok_or(bad)?;
    let Ok(value) = field.try_into() else { return Err(bad) };
    Ok(value)
}

fn u32_at(bytes: &[u8], at: usize) -> Result<usize, IpcError> {
    Ok(u32::from_le_bytes(take(bytes, at)?).widen_to::<usize>())
}

/// References can share a target, but it must follow the entire containing object.
fn follow(bytes: &[u8], at: usize, container_end: usize) -> Result<usize, IpcError> {
    let distance = u32_at(bytes, at)?;
    if distance < 4 || distance % 4 != 0 {
        return Err(IpcError::Flatbuffer { what: "an invalid forward offset", at });
    }
    at.checked_add(distance)
        .filter(|target| *target >= container_end && *target <= bytes.len() - 4)
        .ok_or(IpcError::Flatbuffer { what: "an offset inside its container or past the buffer", at })
}

/// A table read in place.
#[derive(Clone, Copy)]
pub(crate) struct Tab<'a> {
    bytes: &'a [u8],
    at: usize,
    vtable: usize,
    vtable_len: usize,
    object_len: usize,
    depth: u8,
}

impl<'a> Tab<'a> {
    /// The root table of a buffer.
    pub(crate) fn root(bytes: &'a [u8]) -> Result<Tab<'a>, IpcError> {
        Tab::at(bytes, follow(bytes, 0, 4)?, 1)
    }

    fn at(bytes: &'a [u8], at: usize, depth: u8) -> Result<Tab<'a>, IpcError> {
        // Message → schema → list → item → dictionary → index type fits in six.
        if depth > 8 {
            return Err(IpcError::Flatbuffer { what: "too many nested tables", at });
        }
        // Shared vtables can lie after the object, so the displacement is signed.
        let back = i32::from_le_bytes(take(bytes, at)?);
        let distance = back.unsigned_abs().widen_to::<usize>();
        let vtable = if back < 0 { at.checked_add(distance) } else { at.checked_sub(distance) };
        let vtable = vtable.ok_or(IpcError::Flatbuffer { what: "a vtable outside the buffer", at })?;
        let vtable_len = usize::from(u16::from_le_bytes(take(bytes, vtable)?));
        if vtable < 4 || vtable % 2 != 0 || vtable_len < 4 || vtable_len % 2 != 0 || vtable_len > bytes.len() - vtable {
            return Err(IpcError::Flatbuffer { what: "an invalid vtable extent", at: vtable });
        }
        let object_len = usize::from(u16::from_le_bytes(take(bytes, vtable + 2)?));
        if object_len < 4 || object_len > bytes.len() - at || (vtable < at + object_len && at < vtable + vtable_len) {
            return Err(IpcError::Flatbuffer { what: "an invalid table extent", at });
        }
        Ok(Tab { bytes, at, vtable, vtable_len, object_len, depth })
    }

    /// Where slot `slot`'s field is, when the table has it.
    fn slot(&self, slot: usize, width: usize) -> Result<Option<usize>, IpcError> {
        if slot >= (self.vtable_len - 4) / 2 {
            return Ok(None);
        }
        let entry = 4 + 2 * slot;
        let offset = usize::from(u16::from_le_bytes(take(self.bytes, self.vtable + entry)?));
        if offset == 0 {
            return Ok(None);
        }
        if offset < 4 || offset.checked_add(width).map_or(true, |end| end > self.object_len) || (self.at + offset) % width != 0 {
            return Err(IpcError::Flatbuffer { what: "an invalid field offset", at: self.vtable + entry });
        }
        Ok(Some(self.at + offset))
    }

    pub(crate) fn u8(&self, slot: usize, default: u8) -> Result<u8, IpcError> {
        Ok(match self.slot(slot, 1)? {
            Some(at) => u8::from_le_bytes(take(self.bytes, at)?),
            None => default,
        })
    }

    pub(crate) fn bool(&self, slot: usize) -> Result<bool, IpcError> {
        Ok(self.u8(slot, 0)? != 0)
    }

    pub(crate) fn i16(&self, slot: usize, default: i16) -> Result<i16, IpcError> {
        Ok(match self.slot(slot, 2)? {
            Some(at) => i16::from_le_bytes(take(self.bytes, at)?),
            None => default,
        })
    }

    pub(crate) fn i32(&self, slot: usize, default: i32) -> Result<i32, IpcError> {
        Ok(match self.slot(slot, 4)? {
            Some(at) => i32::from_le_bytes(take(self.bytes, at)?),
            None => default,
        })
    }

    pub(crate) fn i64(&self, slot: usize, default: i64) -> Result<i64, IpcError> {
        Ok(match self.slot(slot, 8)? {
            Some(at) => i64::from_le_bytes(take(self.bytes, at)?),
            None => default,
        })
    }

    pub(crate) fn table(&self, slot: usize) -> Result<Option<Tab<'a>>, IpcError> {
        match self.slot(slot, 4)? {
            Some(at) => Ok(Some(Tab::at(self.bytes, follow(self.bytes, at, self.at + self.object_len)?, self.depth + 1)?)),
            None => Ok(None),
        }
    }

    pub(crate) fn byte_len(&self) -> usize {
        self.bytes.len()
    }

    #[cfg(test)]
    pub(crate) fn string(&self, slot: usize) -> Result<Option<&'a str>, IpcError> {
        self.bounded_string(slot, &mut self.byte_len())
    }

    pub(crate) fn bounded_string(&self, slot: usize, remaining: &mut usize) -> Result<Option<&'a str>, IpcError> {
        let Some((start, text)) = self.vector(slot, 1)? else { return Ok(None) };
        *remaining = remaining.checked_sub(text.len())
            .ok_or(IpcError::Flatbuffer { what: "schema string expansion limit exceeded", at: start })?;
        let end = start + text.len(); // vector checked the entire range.
        if self.bytes.get(end) != Some(&0) {
            return Err(IpcError::Flatbuffer { what: "a string without a NUL terminator", at: end });
        }
        let Ok(text) = core::str::from_utf8(text) else {
            return Err(IpcError::Flatbuffer { what: "a string that is not UTF-8", at: start });
        };
        Ok(Some(text))
    }

    /// Slot `slot`'s vector of elements of `size` bytes, with its starting offset.
    fn vector(&self, slot: usize, size: usize) -> Result<Option<(usize, &'a [u8])>, IpcError> {
        let Some(at) = self.slot(slot, 4)? else { return Ok(None) };
        let at = follow(self.bytes, at, self.at + self.object_len)?;
        let len = u32_at(self.bytes, at)?;
        let start = at + 4;
        let data = len.checked_mul(size)
            .filter(|_| size != 0)
            .and_then(|n| self.bytes.get(start..)?.get(..n))
            .ok_or(IpcError::Flatbuffer { what: "a vector past the buffer", at })?;
        Ok(Some((start, data)))
    }

    /// Slot `slot`'s vector of tables: how many, each read by [`Tab::nth`].
    pub(crate) fn tables(&self, slot: usize) -> Result<Tables<'a>, IpcError> {
        let (start, data) = self.vector(slot, 4)?.unwrap_or((0, &[]));
        let len = data.len() / 4;
        Ok(Tables { bytes: self.bytes, start, len, depth: self.depth })
    }

    /// Arrow nodes, buffers, variadic counts and file blocks contain 8-aligned i64s.
    pub(crate) fn structs(&self, slot: usize, size: usize) -> Result<&'a [u8], IpcError> {
        Ok(match self.vector(slot, size)? {
            Some((at, data)) if !data.is_empty() && at % 8 != 0 => {
                return Err(IpcError::Flatbuffer { what: "an unaligned struct vector", at });
            }
            Some((_, data)) => data,
            None => &[],
        })
    }
}

/// A vector of tables.
#[derive(Clone, Copy)]
pub(crate) struct Tables<'a> {
    bytes: &'a [u8],
    start: usize,
    len: usize,
    depth: u8,
}

impl<'a> Tables<'a> {
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    pub(crate) fn nth(&self, i: usize) -> Result<Tab<'a>, IpcError> {
        if i >= self.len {
            return Err(IpcError::Flatbuffer { what: "an index outside the table vector", at: self.start });
        }
        // vector checked start + 4 * len before constructing Tables.
        let target = follow(self.bytes, self.start + 4 * i, self.start + 4 * self.len)?;
        Tab::at(self.bytes, target, self.depth + 1)
    }
}

/// A little-endian `i64` of a struct's bytes at `at`.
pub(crate) fn i64_of(bytes: &[u8], at: usize) -> Result<i64, IpcError> {
    Ok(i64::from_le_bytes(take(bytes, at)?))
}

/// A little-endian `i32` of a struct's bytes at `at`.
pub(crate) fn i32_of(bytes: &[u8], at: usize) -> Result<i32, IpcError> {
    Ok(i32::from_le_bytes(take(bytes, at)?))
}
