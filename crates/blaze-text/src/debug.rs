//! A debug form for every type, in place of `{:?}` and `#[derive(Debug)]`: read from the type
//! by compile-time reflection (`core::mem::type_info`), with no derive and no bound.
//!
//! How it works. For each type the walk reaches, a constant [`Form`] is computed at compile
//! time from the type's reflection: a leaf (integer, float, `bool`, `char`, string, address),
//! a reference, an array, or parts (a struct's or tuple's fields, each
//! with its name, its offset and the vtable of [`Reflect`] for its type, found from its
//! `TypeId`). At run time one non-generic interpreter ([`walk`]) reads the value through that
//! form; a field is written by calling its type's own `Reflect` through the vtable, so the
//! field's type is known again there and its own form is read. A type supplies its own form by
//! implementing [`DebugForm`], found from its `TypeId` before reflection is asked of anything
//! else, so the fields of a type with its own form are never read.
//!
//! What is refused at compile time, naming the type: a union, a closure, a `dyn` other than
//! through [`DebugForm`], `f16` and `f128`, and a field whose type is not sized. Each such
//! type, or one holding it, implements [`DebugForm`]. Because the pinned nightly's reflection
//! gives `core::num::NonZero<T>` no size (blocking reflected walks of `Option<NonZero<T>>`),
//! `blaze-text` supplies explicit [`DebugForm`] impls for primitive nonzero integers.
//!
//! Enums use a typed match (Option and Result), a custom form, or core Debug.
//! Reflection has no discriminant-to-variant mapping. Type names cannot establish
//! type identity, so never use them to select an active enum payload.
//! Unaligned packed fields, UnsafeCell and ManuallyDrop contents are opaque.
//!
//! Layout. Structs, tuples, lists, sets and maps are written by the builders below
//! ([`DebugStruct`], [`DebugTuple`], [`DebugList`], [`DebugMap`]), the walk's and every own
//! form's alike, so one place holds `core::fmt::builders`' layout. A sink that is
//! [`Put::pretty`] gets `{:#?}`'s: each field on its own line through `Indent`, as `core`'s
//! `PadAdapter`, and an address with every hex digit, as `{:#p}`.
//!
//! Strings and characters are escaped exactly as `{:?}` escapes them, non-ASCII included
//! (`char::escape_debug`: non-printable and grapheme-extending characters as `\u{..}`).
//!
//! The pinned nightly's reflection `info()` panics the compiler
//! on every tuple (crates/blaze-std/src/own/raw.rs says where), so a tuple is known by its
//! name (`(`) and never asked of `info()`. References use typed reborrows.

use core::alloc::Allocator;
use core::any::TypeId;
use core::marker::PhantomData;
use core::mem::type_info::{self, TypeKind};
use core::ops::{Bound, Range, RangeBounds, RangeInclusive};
use core::ptr::{self, DynMetadata, NonNull};

use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Arc, BTreeMap, BTreeSet, Box, FixedString, Rc, String, Vec, VecDeque};

use crate::plant::TextPlant;
use crate::put::{Count, Put};
use crate::write::Writes;

/// A type's own debug form, used in place of the one reflection reads: for a type whose
/// fields are not what a reader should see (a collection, a smart pointer, an enum with set
/// discriminants).
pub trait DebugForm {
    fn debug_form(&self, out: &mut dyn Put);
}

/// Every sized type's debug form, as a vtable the walk finds from a field's `TypeId`. The walk
/// crosses these vtables, so its plant is a value ([`TextPlant`]), not a type: one argument
/// and one compare a named field, where the shipped walk passes [`TextPlant::None`].
trait Reflect {
    fn reflect(&self, out: &mut dyn Put, plant: TextPlant);
}

impl<T> Reflect for T {
    #[inline]
    fn reflect(&self, out: &mut dyn Put, plant: TextPlant) {
        sized(self, out, plant);
    }
}

// Keep references and arrays typed while visiting their elements.
trait Indirect {
    fn visit(&self, out: &mut dyn Put, plant: TextPlant);
}

impl<T> Indirect for &T {
    fn visit(&self, out: &mut dyn Put, plant: TextPlant) {
        sized(*self, out, plant);
    }
}

impl<T> Indirect for &mut T {
    fn visit(&self, out: &mut dyn Put, plant: TextPlant) {
        sized(&**self, out, plant);
    }
}

impl Indirect for &str {
    fn visit(&self, out: &mut dyn Put, _: TextPlant) {
        str_debug(self, out);
    }
}

impl Indirect for &mut str {
    fn visit(&self, out: &mut dyn Put, _: TextPlant) {
        str_debug(self, out);
    }
}

impl<T> Indirect for &[T] {
    fn visit(&self, out: &mut dyn Put, plant: TextPlant) {
        let mut list = DebugList::new(out, b'[', b']');
        for item in *self {
            list.entry_with(|o| sized(item, o, plant));
        }
        list.finish();
    }
}

impl<T> Indirect for &mut [T] {
    fn visit(&self, out: &mut dyn Put, plant: TextPlant) {
        (&**self).visit(out, plant);
    }
}

impl<T, const N: usize> Indirect for [T; N] {
    fn visit(&self, out: &mut dyn Put, plant: TextPlant) {
        self.as_slice().visit(out, plant);
    }
}

/// `x` in `{:?}`'s layout.
#[inline]
pub(crate) fn debug<T: ?Sized>(x: &T, out: &mut dyn Put) {
    debug_planted(x, out, NoPlant);
}

/// [`debug`] with a control's plant: [`TextPlant::DebugFieldNameLost`] writes every named
/// field as `field`. A type's own [`DebugForm`] calls [`debug`], so the plant reaches the
/// fields reflection reads, not those inside a type's own form.
#[inline]
pub(crate) fn debug_planted<T: ?Sized>(x: &T, out: &mut dyn Put, plant: impl Planted<TextPlant>) {
    let plant = match plant.has(TextPlant::DebugFieldNameLost) {
        true => TextPlant::DebugFieldNameLost,
        false => TextPlant::None,
    };
    // A reference is sized whatever it points at, and its form follows it.
    sized::<&T>(&x, out, plant);
}

// Carry the depth through dynamic dispatch, including callbacks into DebugForm.
struct Nested<'a> {
    inner: &'a mut dyn Put,
    depth: usize,
}

impl Put for Nested<'_> {
    fn put_count(&mut self, count: Count, newlines: usize, ends_line: bool) -> bool {
        self.inner.put_count(count, newlines, ends_line)
    }

    fn debug_depth(&self) -> usize {
        self.depth
    }

    fn pretty(&self) -> bool {
        self.inner.pretty()
    }

    fn put_str(&mut self, text: &str) {
        self.inner.put_str(text);
    }

    fn put_byte(&mut self, byte: u8) {
        self.inner.put_byte(byte);
    }

    fn reserve(&mut self, additional: usize) {
        self.inner.reserve(additional);
    }
}

/// A sized value's form: its own [`DebugForm`], else the one reflection reads.
fn sized<T>(x: &T, out: &mut dyn Put, plant: TextPlant) {
    let depth = out.debug_depth();
    if depth >= 64 {
        out.put_str("<debug depth limit>");
        return;
    }
    let out = &mut Nested { inner: out, depth: depth + 1 };
    // One constant per type, its own form found first: a type with one is never reflected on,
    // so a field reflection cannot read (`NonNull`'s pattern type in a `Vec`) is never asked.
    let form: Form = const { form::<T>() };
    let at: *const T = x;
    // SAFETY: the form was read from T's own reflection; x is live and aligned.
    unsafe { walk(form, at.cast::<u8>(), out, plant) }
}

/// A field: its name (a tuple's is its index), its offset in its parent, and its type's
/// [`Reflect`].
#[derive(Clone, Copy)]
struct Field {
    align: usize,
    name: &'static str,
    offset: usize,
    write: DynMetadata<dyn Reflect>,
}

/// A struct's name and fields; `named` when written `{ a: .. }`.
#[derive(Clone, Copy)]
struct Parts {
    align: usize,
    name: &'static str,
    fields: &'static [Field],
    named: bool,
}

/// What a type is, as the walk reads it.
#[derive(Clone, Copy)]
enum Form {
    /// The type's own [`DebugForm`].
    Own(DynMetadata<dyn DebugForm>),
    /// The concrete type's `core::fmt::Debug` implementation.
    CoreDebug(DynMetadata<dyn core::fmt::Debug>),
    Bool,
    Char,
    Unsigned(usize),
    Signed(usize),
    Float(usize),
    Indirect(DynMetadata<dyn Indirect>),
    /// A function pointer with the size of a data pointer.
    Address,
    Tuple(&'static [Field]),
    Struct(Parts),
}

/// # Safety
///
/// SAFETY: `at` must come from an aligned shared borrow of the exact type
/// described by `form`, valid through all callbacks made by the walk.
unsafe fn walk(form: Form, at: *const u8, out: &mut dyn Put, plant: TextPlant) {
    // SAFETY: the caller pairs this borrow with its own reflected layout.
    // Each vtable belongs to this type, primitive reads match its kind and
    // width, and tuple offsets select live fields within the same allocation.
    unsafe {
        match form {
            Form::Own(own) => {
                let value: &dyn DebugForm = &*ptr::from_raw_parts::<dyn DebugForm>(at.cast::<()>(), own);
                value.debug_form(out);
            }
            Form::CoreDebug(dbg) => {
                let value: &dyn core::fmt::Debug = &*ptr::from_raw_parts::<dyn core::fmt::Debug>(at.cast::<()>(), dbg);
                let pretty = out.pretty();
                crate::adapt::put_debug(out, value, pretty);
            }
            Form::Bool => _ = out.bool(at.cast::<bool>().read()),
            Form::Char => char_debug(at.cast::<char>().read(), out),
            Form::Unsigned(1) => _ = out.int(at.read()),
            Form::Unsigned(2) => _ = out.int(at.cast::<u16>().read()),
            Form::Unsigned(4) => _ = out.int(at.cast::<u32>().read()),
            Form::Unsigned(8) => _ = out.int(at.cast::<u64>().read()),
            Form::Unsigned(16) => _ = out.int(at.cast::<u128>().read()),
            Form::Signed(1) => _ = out.int(at.cast::<i8>().read()),
            Form::Signed(2) => _ = out.int(at.cast::<i16>().read()),
            Form::Signed(4) => _ = out.int(at.cast::<i32>().read()),
            Form::Signed(8) => _ = out.int(at.cast::<i64>().read()),
            Form::Signed(16) => _ = out.int(at.cast::<i128>().read()),
            Form::Float(4) => _ = out.float_debug(at.cast::<f32>().read()),
            Form::Float(8) => _ = out.float_debug(at.cast::<f64>().read()),
            Form::Float(_) | Form::Signed(_) | Form::Unsigned(_) => panic!("unsupported numeric width"),
            Form::Indirect(write) => {
                let value = &*ptr::from_raw_parts::<dyn Indirect>(at.cast::<()>(), write);
                value.visit(out, plant);
            }
            Form::Address => address(at.cast::<*const ()>().read_unaligned(), out),
            // `()`: `core` writes it as the text `()`, not as a tuple of nothing.
            Form::Tuple([]) => out.put_str("()"),
            Form::Tuple(fields) => {
                let mut tuple = DebugTuple::new(out, "");
                for f in fields {
                    // The field's offset in a live tuple, per the caller.
                    tuple.field_with(|o| field(at.add(f.offset), f, o, plant));
                }
                tuple.finish();
            }
            Form::Struct(parts) => self::parts(at, parts, out, plant),
        }
    }
}

/// `Name`, `Name(a, b)` or `Name { x: a, y: b }` (or their pretty forms).
///
/// # Safety
///
/// SAFETY: `at` points at a live shared value with these exact reflected parts.
unsafe fn parts(at: *const u8, parts: Parts, out: &mut dyn Put, plant: TextPlant) {
    if parts.fields.is_empty() {
        out.put_str(parts.name);
        return;
    }
    // A packed field may happen to be aligned on one pass and not the next.
    // Use the layout guarantee so Count and the actual writer agree.
    let emit = |f: &Field, o: &mut dyn Put| {
        let align = f.align;
        if parts.align < align || f.offset % align != 0 {
            o.put_str("<unaligned>");
        } else {
            // SAFETY: the reflected field lies in this live value and is aligned.
            unsafe { field(at.add(f.offset), f, o, plant) };
        }
    };
    match parts.named {
        true => {
            let mut form = DebugStruct::new(out, parts.name);
            for f in parts.fields {
                form.field_with(field_name(f.name, plant), |o| emit(f, o));
            }
            form.finish();
        }
        false => {
            let mut form = DebugTuple::new(out, parts.name);
            for f in parts.fields {
                form.field_with(|o| emit(f, o));
            }
            form.finish();
        }
    }
}

/// An address as `{:?}` writes a pointer: `0x` and its hex; in `{:#?}`, every hex digit of a
/// `usize` (`{:#p}`'s zero padding, which the alternate flag turns on).
fn address(ptr: *const (), out: &mut dyn Put) {
    let pretty = out.pretty();
    crate::adapt::put_debug(out, &ptr, pretty);
}

/// The name a field is written with: its own, or `field` under the control's plant.
#[inline(always)]
fn field_name(name: &'static str, plant: TextPlant) -> &'static str {
    match plant.has(TextPlant::DebugFieldNameLost) {
        true => "field",
        false => name,
    }
}

/// One value through its type's [`Reflect`].
///
/// # Safety
///
/// SAFETY: `at` points at a live, possibly packed shared field of the type
/// `write` is for, valid throughout the call.
unsafe fn field(at: *const u8, write: DynMetadata<dyn Reflect>, out: &mut dyn Put, plant: TextPlant) {
    if at.align_offset(write.align_of()) != 0 {
        out.put_str("<unaligned>");
        return;
    }
    // SAFETY: alignment checked above; `write` is that type's vtable for `Reflect`.
    let value: &dyn Reflect = unsafe { &*ptr::from_raw_parts::<dyn Reflect>(at.cast::<()>(), f.write) };
    value.reflect(out, plant);
}

/// A `char` as `{:?}` writes it: `'a'`, `'\''`, `'"'`, `'\n'`, `'\u{1b}'`, `'\u{301}'`.
fn char_debug(c: char, out: &mut dyn Put) {
    out.put_byte(b'\'');
    match c {
        // `{:?}` of a `char` leaves the double quote alone and escapes the single one.
        '"' => out.put_byte(b'"'),
        _ => escape_char(c, out),
    }
    out.put_byte(b'\'');
}

/// Text as `{:?}` writes it: in double quotes, `"` and `\` and control characters escaped, and
/// every character `char::escape_debug` escapes (non-printable, grapheme-extending) as
/// `\u{..}`; the single quote is left alone. Plain printable ASCII is copied in runs.
pub(crate) fn str_debug(text: &str, out: &mut dyn Put) {
    out.put_byte(b'"');
    let mut start = 0;
    for (i, c) in text.char_indices() {
        let plain = match c {
            '"' | '\\' => false,
            ' '..='~' => true,
            _ if c.is_ascii() => false,
            _ => c.escape_debug().len() == 1,
        };
        if plain {
            continue;
        }
        out.put_str(&text[start..i]);
        escape_char(c, out);
        start = i + c.len_utf8();
    }
    out.put_str(&text[start..]);
    out.put_byte(b'"');
}

/// `c` as `char::escape_debug` gives it.
fn escape_char(c: char, out: &mut dyn Put) {
    for piece in c.escape_debug() {
        out.char(piece);
    }
}

// What runs at compile time: reading a type's form from its reflection.

/// `T`'s form.
#[rustc_comptime]
fn form<T>() -> Form {
    let id = type_info::of::<T>();
    let name = core::intrinsics::reflection::type_name::<T>();
    if let Some(own) = id.trait_info_of::<dyn DebugForm>() {
        return Form::Own(own.get_vtable());
    }
    // A tuple is never asked of `info()` (the module says why); its name starts with `(`.
    if name.as_bytes()[0] == b'(' {
        return Form::Tuple(fields_of(id, 0, name));
    }
    form_of(id, name, align_of::<T>())
}

/// The form of the sized type `id`, not a tuple.
#[rustc_comptime]
fn form_of(id: TypeId, name: &'static str, align: usize) -> Form {
    let size = match id.size() {
        Some(size) => size,
        None => refuse(name, "is not sized"),
    };
    // TypeKind is non-exhaustive. Only recognized layouts can be read directly.
    let kind = &id.info().kind;
    if let TypeKind::Bool = kind {
        return Form::Bool;
    }
    if let TypeKind::Char = kind {
        return Form::Char;
    }
    if let TypeKind::Int = kind {
        return if id.is_signed() { Form::Signed(size) } else { Form::Unsigned(size) };
    }
    if let TypeKind::Float = kind {
        if size == 4 || size == 8 {
            return Form::Float(size);
        }
        refuse(name, "is a float of a width blaze-text writes no debug form for");
    }
    if let TypeKind::Reference | TypeKind::Array = kind {
        return match id.trait_info_of::<dyn Indirect>() {
            Some(write) => Form::Indirect(write.get_vtable()),
            None => refuse(name, "has no typed reference or array traversal"),
        };
    }
    if let TypeKind::FnPtr = kind {
        if size != size_of::<*const ()>() {
            refuse(name, "has a function address wider or narrower than a data pointer");
        }
        return Form::Address;
    }
    if let TypeKind::Struct = kind {
        let fields = fields_of(id, 0, name);
        return Form::Struct(Parts { align, name: short_name(name), fields, named: named(fields) });
    }
    // Raw pointers reach core's Debug impl for every PointeeSized target,
    // preserving wide metadata without assuming a pointer layout.
    if let Some(dbg) = id.trait_info_of::<dyn core::fmt::Debug>() {
        return Form::CoreDebug(dbg.get_vtable());
    }
    if let TypeKind::Enum = kind {
        refuse_enum(id, name);
    }
    if starts_with(name, "pattern_type!(usize is ") {
        return Form::Unsigned(size);
    }
    refuse(name, "is a union, a closure, a `dyn` or another type reflection gives no fields for")
}

#[rustc_comptime]
fn starts_with(name: &str, prefix: &str) -> bool {
    let (name, prefix) = (name.as_bytes(), prefix.as_bytes());
    if name.len() < prefix.len() {
        return false;
    }
    let mut i = 0;
    while i < prefix.len() {
        if name[i] != prefix[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Stops the build at an enum whose variants the walk cannot read, naming it and the one line
/// that gives it its own form.
#[rustc_comptime]
fn refuse_enum(id: TypeId, name: &'static str) -> ! {
    let count = id.variants();
    let mut fieldless = true;
    let mut i = 0;
    while i < count {
        if id.fields(i) > 0 {
            fieldless = false;
        }
        i += 1;
    }
    let why = "blaze-text: no debug form for the enum `";
    let cannot = "`: reflection names no variant's discriminant, so which variant a value is cannot be read from it (blaze-text's debug module says why); give it its own form: ";
    if !fieldless || count == 0 {
        panic!("{}", join(&[why, name, cannot, "`impl blaze_text::DebugForm for ", short_name(name), " { .. }`"]));
    }
    // `blaze_text::debug_variants!(Name { A, B, C });`
    let Some(variant_pieces) = count.checked_mul(2) else { panic!("enum too large") };
    let Some(room) = variant_pieces.checked_add(6) else { panic!("enum too large") };
    let mut pieces = Table::new(room);
    pieces.push(why);
    pieces.push(name);
    pieces.push(cannot);
    pieces.push("`blaze_text::debug_variants!(");
    pieces.push(short_name(name));
    let mut i = 0;
    while i < count {
        pieces.push(if i == 0 { " { " } else { ", " });
        pieces.push(id.variant(i).name());
        i += 1;
    }
    pieces.push(" });`");
    panic!("{}", join(pieces.keep()))
}

/// The vtable of [`Reflect`] for the sized type `id`, reached from the type `name`.
#[rustc_comptime]
fn reflect_of(id: TypeId, name: &'static str) -> DynMetadata<dyn Reflect> {
    match id.trait_info_of::<dyn Reflect>() {
        Some(found) => found.get_vtable(),
        None => refuse(name, "holds a value of a type that is not sized"),
    }
}

/// Whether the fields are written `{ name: .. }`: a tuple's and a tuple struct's are named by
/// their index.
#[rustc_comptime]
fn named(fields: &[Field]) -> bool {
    !fields.is_empty() && !is_index_const(fields[0].name)
}

#[rustc_comptime]
fn is_index_const(name: &str) -> bool {
    let bytes = name.as_bytes();
    if bytes.is_empty() {
        return false;
    }
    let mut i = 0;
    while i < bytes.len() {
        if !bytes[i].is_ascii_digit() {
            return false;
        }
        i += 1;
    }
    true
}

/// The fields of `id`'s variant `variant`, as a slice kept in the binary.
#[rustc_comptime]
fn fields_of(id: TypeId, variant: usize, parent: &'static str) -> &'static [Field] {
    let count = id.fields(variant);
    if count == 0 {
        return &[];
    }
    let mut fields = Table::new(count);
    let mut i = 0;
    while i < count {
        let field = id.field(variant, i);
        let write = reflect_of(field.type_id(), parent);
        fields.push(Field { name: field.name(), offset: field.offset(), align: write.align_of(), write });
        i += 1;
    }
    fields.keep()
}

/// Unique compile-time storage. Only the initialized prefix may be published.
struct Table<T> {
    at: *mut T,
    capacity: usize,
    len: usize,
}

impl<T: Copy + 'static> Table<T> {
    #[rustc_comptime]
    fn new(capacity: usize) -> Self {
        let Some(bytes) = size_of::<T>().checked_mul(capacity) else {
            panic!("debug table size overflow");
        };
        assert!(bytes != 0 && bytes <= usize::from_ne_bytes(isize::MAX.to_ne_bytes()), "invalid debug table size");
        // SAFETY: the nonempty allocation fits in isize, and T supplies its alignment.
        let at = unsafe { core::intrinsics::const_allocate(bytes, align_of::<T>()).cast::<T>() };
        assert!(!at.is_null(), "debug table allocation failed");
        Self { at, capacity, len: 0 }
    }

    #[rustc_comptime]
    fn push(&mut self, item: T) {
        assert!(self.len < self.capacity, "debug table full");
        // SAFETY: this table owns the allocation. The checked next slot lies
        // within it, is aligned for T, and has never been exposed by reference.
        unsafe { self.at.add(self.len).write(item) };
        self.len += 1;
    }

    #[rustc_comptime]
    fn keep(self) -> &'static [T] {
        // SAFETY: push initializes every element below len. Consuming the only
        // writer freezes the allocation, and every element has a static lifetime.
        unsafe {
            let kept = core::intrinsics::const_make_global(self.at.cast::<u8>()).cast::<T>();
            core::slice::from_raw_parts(kept, self.len)
        }
    }
}

/// A type's name as `#[derive(Debug)]` writes it: no path, no generic arguments.
#[rustc_comptime]
fn short_name(name: &'static str) -> &'static str {
    let bytes = name.as_bytes();
    let mut end = 0;
    while end < bytes.len() && bytes[end] != b'<' {
        end += 1;
    }
    let mut start = end;
    while start > 0 && bytes[start - 1] != b':' {
        start -= 1;
    }
    let (_, tail) = bytes.split_at(start);
    let (short, _) = tail.split_at(end - start);
    match core::str::from_utf8(short) {
        Ok(short) => short,
        Err(_) => name,
    }
}

// The builders: `core::fmt::builders`' layouts, plain and pretty, byte for byte. Plain is
// `Name { a: 1, b: 2 }`, `Name(1, 2)`, `[1, 2]`, `{1, 2}`, `{k: v}`; pretty (the sink's
// [`Put::pretty`], `{:#?}`) puts each field on its own line, four spaces deeper, each ended by
// `,`. A field is written through [`Indent`], which indents every line it starts, so a nested
// form indents again, as `core`'s `PadAdapter` does.

/// A sink indenting each line by four spaces, written lazily before a line's first byte (so a
/// field's text that ends in a line feed leaves the next line unindented until it is written).
/// It is pretty, as everything inside a pretty form is.
struct Indent<'a> {
    inner: &'a mut dyn Put,
    on_newline: bool,
}

impl<'a> Indent<'a> {
    #[inline]
    fn new(inner: &'a mut dyn Put) -> Indent<'a> {
        Indent { inner, on_newline: true }
    }
}

impl Put for Indent<'_> {
    fn put_count(&mut self, mut count: Count, newlines: usize, ends_line: bool) -> bool {
        if count.bytes == 0 {
            return true;
        }
        // A final newline leaves its indentation for the next nonempty run.
        let lines = newlines.saturating_sub(usize::from(ends_line))
            .saturating_add(usize::from(self.on_newline));
        let spaces = lines.saturating_mul(4);
        count.bytes = count.bytes.saturating_add(spaces);
        count.chars = count.chars.saturating_add(spaces);
        if !self.inner.put_count(count, newlines, ends_line) {
            return false;
        }
        self.on_newline = ends_line;
        true
    }

    fn put_str(&mut self, text: &str) {
        for line in text.split_inclusive('\n') {
            if self.on_newline {
                self.inner.put_str("    ");
            }
            self.on_newline = line.ends_with('\n');
            self.inner.put_str(line);
        }
    }

    fn put_byte(&mut self, byte: u8) {
        if self.on_newline {
            self.inner.put_str("    ");
        }
        self.on_newline = byte == b'\n';
        self.inner.put_byte(byte);
    }

    #[inline]
    fn reserve(&mut self, additional: usize) {
        self.inner.reserve(additional);
    }

    fn debug_depth(&self) -> usize {
        self.inner.debug_depth()
    }

    #[inline]
    fn pretty(&self) -> bool {
        true
    }
}

#[cfg(test)]
#[test]
fn repeated_newlines_leave_indent_pending() {
    let mut count = Count::new();
    Indent::new(&mut count).repeat('\n', 2).repeat('中', 0).repeat('é', 3);
    let expected = "    \n    \n    ééé";
    assert_eq!((count.bytes, count.chars), (expected.len(), expected.chars().count()));
}

/// The sink of [`Writes::debug_pretty`] and a `{:#?}` bridge: what it wraps, made pretty.
pub(crate) struct Pretty<'a> {
    pub(crate) inner: &'a mut dyn Put,
}

impl Put for Pretty<'_> {
    fn put_count(&mut self, count: Count, newlines: usize, ends_line: bool) -> bool {
        self.inner.put_count(count, newlines, ends_line)
    }

    #[inline]
    fn put_str(&mut self, text: &str) {
        self.inner.put_str(text);
    }

    #[inline]
    fn put_byte(&mut self, byte: u8) {
        self.inner.put_byte(byte);
    }

    #[inline]
    fn reserve(&mut self, additional: usize) {
        self.inner.reserve(additional);
    }

    fn debug_depth(&self) -> usize {
        self.inner.debug_depth()
    }

    #[inline]
    fn pretty(&self) -> bool {
        true
    }
}

#[derive(Default)]
struct Column {
    count: Count,
    newlines: usize,
    ends_line: bool,
}

impl Put for Column {
    fn put_str(&mut self, text: &str) {
        if !text.is_empty() {
            self.count.put_str(text);
            self.newlines = self.newlines.saturating_add(text.bytes().filter(|&b| b == b'\n').count());
            self.ends_line = text.ends_with('\n');
        }
    }

    fn put_count(&mut self, count: Count, newlines: usize, ends_line: bool) -> bool {
        if count.bytes != 0 {
            self.newlines = self.newlines.saturating_add(newlines);
            self.ends_line = ends_line;
        }
        self.count.put_count(count, newlines, ends_line)
    }
}

/// Keep the current reflection depth and layout when measuring a padded value.
/// Counting sinks already have the whole column's size, so replaying nested
/// columns would double the work at every level.
pub(crate) fn column_padding<P: Put + ?Sized, T: crate::Show + ?Sized>(
    out: &mut P, value: &T, width: usize, trailing_pad: bool,
) -> Option<usize> {
    let mut column = Column::default();
    let mut sink = Nested { inner: &mut column, depth: out.debug_depth() };
    if out.pretty() {
        value.show(&mut Pretty { inner: &mut sink });
    } else {
        value.show(&mut sink);
    }
    let Column { mut count, newlines, ends_line } = column;
    let pad = width.saturating_sub(count.chars);
    let ends_line = ends_line && !(trailing_pad && pad != 0);
    count.chars = count.chars.max(width);
    count.bytes = count.bytes.saturating_add(pad);
    if out.put_count(count, newlines, ends_line) { None } else { Some(pad) }
}

/// `Name { a: 1, b: 2 }`, from [`Writes::debug_struct`]:
/// `out.debug_struct("Pair", |s| s.field("a", &self.a).field("b", &self.b))`. With no field
/// it is `Name`; [`DebugStruct::non_exhaustive`] ends it `, .. }` (` { .. }` with none).
pub struct DebugStruct<'o> {
    out: &'o mut dyn Put,
    pretty: bool,
    fields: bool,
    exhaustive: bool,
}

impl<'o> DebugStruct<'o> {
    pub(crate) fn new(out: &'o mut dyn Put, name: &str) -> DebugStruct<'o> {
        out.put_str(name);
        DebugStruct { pretty: out.pretty(), out, fields: false, exhaustive: true }
    }

    /// A field, written in its debug form.
    #[inline]
    pub fn field<T: ?Sized>(&mut self, name: &str, value: &T) -> &mut Self {
        self.field_with(name, |o| debug(value, o))
    }

    /// A field written by `write` (a [`crate::Show`], a writer chain).
    pub fn field_with(&mut self, name: &str, write: impl FnOnce(&mut dyn Put)) -> &mut Self {
        match self.pretty {
            true => {
                if !self.fields {
                    self.out.put_str(" {\n");
                }
                let mut pad = Indent::new(&mut *self.out);
                pad.put_str(name);
                pad.put_str(": ");
                write(&mut pad);
                pad.put_str(",\n");
            }
            false => {
                self.out.put_str(if self.fields { ", " } else { " { " });
                self.out.put_str(name);
                self.out.put_str(": ");
                write(&mut *self.out);
            }
        }
        self.fields = true;
        self
    }

    /// Ends it with `..`: there are fields not shown (`finish_non_exhaustive`).
    #[inline]
    pub fn non_exhaustive(&mut self) -> &mut Self {
        self.exhaustive = false;
        self
    }

    pub(crate) fn finish(&mut self) {
        match (self.exhaustive, self.fields, self.pretty) {
            (true, false, _) => {}
            (true, true, true) => self.out.put_byte(b'}'),
            (true, true, false) => self.out.put_str(" }"),
            (false, false, _) => self.out.put_str(" { .. }"),
            (false, true, true) => {
                Indent::new(&mut *self.out).put_str("..\n");
                self.out.put_byte(b'}');
            }
            (false, true, false) => self.out.put_str(", .. }"),
        }
    }
}

/// `Name(1, 2)`, from [`Writes::debug_tuple`]: `out.debug_tuple("Id", |t| t.field(&self.0))`.
/// With no field it is `Name`; a tuple's own form is the name `""`, so one field is `(1,)`.
/// [`DebugTuple::non_exhaustive`] ends it `, ..)` (`(..)` with none).
pub struct DebugTuple<'o> {
    out: &'o mut dyn Put,
    pretty: bool,
    fields: usize,
    empty_name: bool,
    exhaustive: bool,
}

impl<'o> DebugTuple<'o> {
    pub(crate) fn new(out: &'o mut dyn Put, name: &str) -> DebugTuple<'o> {
        out.put_str(name);
        DebugTuple { pretty: out.pretty(), out, fields: 0, empty_name: name.is_empty(), exhaustive: true }
    }

    /// A field, written in its debug form.
    #[inline]
    pub fn field<T: ?Sized>(&mut self, value: &T) -> &mut Self {
        self.field_with(|o| debug(value, o))
    }

    /// A field written by `write`.
    pub fn field_with(&mut self, write: impl FnOnce(&mut dyn Put)) -> &mut Self {
        match self.pretty {
            true => {
                if self.fields == 0 {
                    self.out.put_str("(\n");
                }
                let mut pad = Indent::new(&mut *self.out);
                write(&mut pad);
                pad.put_str(",\n");
            }
            false => {
                self.out.put_str(if self.fields == 0 { "(" } else { ", " });
                write(&mut *self.out);
            }
        }
        self.fields += 1;
        self
    }

    /// Ends it with `..`: there are fields not shown.
    #[inline]
    pub fn non_exhaustive(&mut self) -> &mut Self {
        self.exhaustive = false;
        self
    }

    pub(crate) fn finish(&mut self) {
        match (self.exhaustive, self.fields, self.pretty) {
            (true, 0, _) => {}
            (true, n, pretty) => {
                if n == 1 && self.empty_name && !pretty {
                    self.out.put_byte(b',');
                }
                self.out.put_byte(b')');
            }
            (false, 0, _) => self.out.put_str("(..)"),
            (false, _, true) => {
                Indent::new(&mut *self.out).put_str("..\n");
                self.out.put_byte(b')');
            }
            (false, _, false) => self.out.put_str(", ..)"),
        }
    }
}

/// `[1, 2]` from [`Writes::debug_list`] or `{1, 2}` from [`Writes::debug_set`]:
/// `out.debug_list(|l| l.entries(self.iter()))`. [`DebugList::non_exhaustive`] ends it `, ..]`
/// (`..]` with none).
pub struct DebugList<'o> {
    out: &'o mut dyn Put,
    pretty: bool,
    fields: bool,
    exhaustive: bool,
    close: u8,
}

impl<'o> DebugList<'o> {
    /// `open` and `close` are `[` and `]`, or `{` and `}`.
    pub(crate) fn new(out: &'o mut dyn Put, open: u8, close: u8) -> DebugList<'o> {
        out.put_byte(open);
        DebugList { pretty: out.pretty(), out, fields: false, exhaustive: true, close }
    }

    /// An entry, written in its debug form.
    #[inline]
    pub fn entry<T: ?Sized>(&mut self, value: &T) -> &mut Self {
        self.entry_with(|o| debug(value, o))
    }

    /// Every item, each an entry.
    pub fn entries<'a, T: ?Sized + 'a>(&mut self, items: impl IntoIterator<Item = &'a T>) -> &mut Self {
        for item in items {
            self.entry(item);
        }
        self
    }

    /// An entry written by `write`.
    pub fn entry_with(&mut self, write: impl FnOnce(&mut dyn Put)) -> &mut Self {
        match self.pretty {
            true => {
                if !self.fields {
                    self.out.put_byte(b'\n');
                }
                let mut pad = Indent::new(&mut *self.out);
                write(&mut pad);
                pad.put_str(",\n");
            }
            false => {
                if self.fields {
                    self.out.put_str(", ");
                }
                write(&mut *self.out);
            }
        }
        self.fields = true;
        self
    }

    /// Ends it with `..`: there are entries not shown.
    #[inline]
    pub fn non_exhaustive(&mut self) -> &mut Self {
        self.exhaustive = false;
        self
    }

    pub(crate) fn finish(&mut self) {
        etc(&mut *self.out, self.exhaustive, self.fields, self.pretty);
        self.out.put_byte(self.close);
    }
}

/// A list's, a set's or a map's `..` before its close, when it is not exhaustive.
fn etc(out: &mut dyn Put, exhaustive: bool, fields: bool, pretty: bool) {
    match (exhaustive, fields, pretty) {
        (true, _, _) => {}
        (false, false, _) => out.put_str(".."),
        (false, true, true) => Indent::new(out).put_str("..\n"),
        (false, true, false) => out.put_str(", .."),
    }
}

/// `{k: v, k: v}`, from [`Writes::debug_map`]: `out.debug_map(|m| m.entries(self.iter()))`.
/// [`DebugMap::non_exhaustive`] ends it `, ..}` (`..}` with none).
pub struct DebugMap<'o> {
    out: &'o mut dyn Put,
    pretty: bool,
    fields: bool,
    exhaustive: bool,
}

impl<'o> DebugMap<'o> {
    pub(crate) fn new(out: &'o mut dyn Put) -> DebugMap<'o> {
        out.put_byte(b'{');
        DebugMap { pretty: out.pretty(), out, fields: false, exhaustive: true }
    }

    /// An entry, its key and value in their debug forms.
    #[inline]
    pub fn entry<K: ?Sized, V: ?Sized>(&mut self, key: &K, value: &V) -> &mut Self {
        self.entry_with(|o| debug(key, o), |o| debug(value, o))
    }

    /// Every pair, each an entry.
    pub fn entries<'a, K: ?Sized + 'a, V: ?Sized + 'a>(&mut self, pairs: impl IntoIterator<Item = (&'a K, &'a V)>) -> &mut Self {
        for (k, v) in pairs {
            self.entry(k, v);
        }
        self
    }

    /// An entry whose key and value `key` and `value` write. Pretty, both go through one
    /// indenting sink, as `core`'s key and value share one `PadAdapter` state: a key ending in a
    /// line feed leaves its value's first line indented.
    pub fn entry_with(&mut self, key: impl FnOnce(&mut dyn Put), value: impl FnOnce(&mut dyn Put)) -> &mut Self {
        match self.pretty {
            true => {
                if !self.fields {
                    self.out.put_byte(b'\n');
                }
                let mut pad = Indent::new(&mut *self.out);
                key(&mut pad);
                pad.put_str(": ");
                value(&mut pad);
                pad.put_str(",\n");
            }
            false => {
                if self.fields {
                    self.out.put_str(", ");
                }
                key(&mut *self.out);
                self.out.put_str(": ");
                value(&mut *self.out);
            }
        }
        self.fields = true;
        self
    }

    /// Ends it with `..`: there are entries not shown.
    #[inline]
    pub fn non_exhaustive(&mut self) -> &mut Self {
        self.exhaustive = false;
        self
    }

    pub(crate) fn finish(&mut self) {
        etc(&mut *self.out, self.exhaustive, self.fields, self.pretty);
        self.out.put_byte(b'}');
    }
}

// Own forms: types whose fields are not what a reader should see.

/// `[a, b]`.
fn seq<'a, T: 'a>(items: impl Iterator<Item = &'a T>, out: &mut dyn Put) {
    DebugList::new(out, b'[', b']').entries(items).finish();
}

/// `{a, b}`.
fn set<'a, T: 'a>(items: impl Iterator<Item = &'a T>, out: &mut dyn Put) {
    DebugList::new(out, b'{', b'}').entries(items).finish();
}

/// `{k: v, k: v}`.
fn map<'a, K: 'a, V: 'a>(entries: impl Iterator<Item = (&'a K, &'a V)>, out: &mut dyn Put) {
    DebugMap::new(out).entries(entries).finish();
}

impl<A: Allocator> DebugForm for String<A> {
    fn debug_form(&self, out: &mut dyn Put) {
        str_debug(self.as_str(), out);
    }
}

impl<const N: usize> DebugForm for FixedString<N> {
    fn debug_form(&self, out: &mut dyn Put) {
        str_debug(self.as_str(), out);
    }
}

impl<T, A: Allocator> DebugForm for Vec<T, A> {
    fn debug_form(&self, out: &mut dyn Put) {
        seq(self.as_slice().iter(), out);
    }
}

impl<T> DebugForm for blaze_own::cap::Vec<T> {
    fn debug_form(&self, out: &mut dyn Put) {
        seq(self.as_slice().iter(), out);
    }
}

impl<T, A: Allocator> DebugForm for VecDeque<T, A> {
    fn debug_form(&self, out: &mut dyn Put) {
        seq(self.iter(), out);
    }
}

impl<T: ?Sized, A: Allocator> DebugForm for Box<T, A> {
    fn debug_form(&self, out: &mut dyn Put) {
        out.debug(&**self);
    }
}

impl<T: ?Sized, A: Allocator> DebugForm for Arc<T, A> {
    fn debug_form(&self, out: &mut dyn Put) {
        out.debug(&**self);
    }
}

impl<T: ?Sized, A: Allocator> DebugForm for Rc<T, A> {
    fn debug_form(&self, out: &mut dyn Put) {
        out.debug(&**self);
    }
}

impl<K, V, A: Allocator> DebugForm for BTreeMap<K, V, A> {
    fn debug_form(&self, out: &mut dyn Put) {
        map(self.iter(), out);
    }
}

impl<T, A: Allocator> DebugForm for BTreeSet<T, A> {
    fn debug_form(&self, out: &mut dyn Put) {
        set(self.iter(), out);
    }
}

/// `PhantomData<u32>`, as `{:?}` writes it.
impl<T: ?Sized> DebugForm for PhantomData<T> {
    fn debug_form(&self, out: &mut dyn Put) {
        out.str("PhantomData<").str(core::any::type_name::<T>()).put_byte(b'>');
    }
}

/// A fieldless enum's debug form from its variant list, in one line:
/// `blaze_text::debug_variants!(Color { Red, Green, Blue });`. It is an exhaustive `match`, so
/// a variant left out or misnamed does not build, and set discriminants (`Red = 1`) cannot
/// make it name the wrong one. The build's refusal of an enum prints this line for it.
#[macro_export]
macro_rules! debug_variants {
    ($ty:ty { $($variant:ident),+ $(,)? }) => {
        impl $crate::DebugForm for $ty {
            fn debug_form(&self, out: &mut dyn $crate::Put) {
                $crate::Put::put_str(out, match self {
                    $(Self::$variant => ::core::stringify!($variant),)+
                });
            }
        }
    };
}

impl DebugForm for core::cmp::Ordering {
    fn debug_form(&self, out: &mut dyn Put) {
        out.put_str(match self {
            Self::Less => "Less",
            Self::Equal => "Equal",
            Self::Greater => "Greater",
        });
    }
}

/// `3..7`, as `{:?}` writes a range.
impl<T> DebugForm for Range<T> {
    fn debug_form(&self, out: &mut dyn Put) {
        out.debug(&self.start).str("..").debug(&self.end);
    }
}

/// `3..=7`.
impl<T> DebugForm for RangeInclusive<T> {
    fn debug_form(&self, out: &mut dyn Put) {
        out.debug(self.start()).str("..=").debug(self.end());
        // An exhausted iterator exposes an excluded end even for equal endpoints.
        if let Bound::Excluded(_) = RangeBounds::<T>::end_bound(self) {
            out.put_str(" (exhausted)");
        }
    }
}

/// Let core preserve the metadata of wide pointers as well as the address.
impl<T: ?Sized> DebugForm for NonNull<T> {
    fn debug_form(&self, out: &mut dyn Put) {
        let pretty = out.pretty();
        crate::adapt::put_debug(out, self, pretty);
    }
}

// Neither wrapper promises a live, shareable inner value to a reflective reader.
impl<T> DebugForm for core::cell::UnsafeCell<T> {
    fn debug_form(&self, out: &mut dyn Put) {
        out.put_str("UnsafeCell { .. }");
    }
}

impl<T> DebugForm for core::mem::ManuallyDrop<T> {
    fn debug_form(&self, out: &mut dyn Put) {
        out.put_str("ManuallyDrop { .. }");
    }
}

impl<T> DebugForm for Option<T> {
    fn debug_form(&self, out: &mut dyn Put) {
        match self {
            Some(x) => _ = out.debug_tuple("Some", |t| t.field_with(|o| sized(x, o, TextPlant::None))),
            None => out.put_str("None"),
        }
    }
}

impl<T, E> DebugForm for Result<T, E> {
    fn debug_form(&self, out: &mut dyn Put) {
        match self {
            Ok(x) => _ = out.debug_tuple("Ok", |t| t.field_with(|o| sized(x, o, TextPlant::None))),
            Err(e) => _ = out.debug_tuple("Err", |t| t.field_with(|o| sized(e, o, TextPlant::None))),
        }
    }
}

/// Stops the build: `name` has no debug form blaze-text can read.
#[rustc_comptime]
fn refuse(name: &'static str, why: &'static str) -> ! {
    panic!("{}", join(&["blaze-text: no debug form for `", name, "`: it ", why, "; implement `blaze_text::DebugForm` for it"]))
}

/// The pieces as one string, at compile time.
#[rustc_comptime]
fn join(pieces: &[&str]) -> &'static str {
    let mut len = 0usize;
    let mut i = 0;
    while i < pieces.len() {
        let Some(next) = len.checked_add(pieces[i].len()) else {
            panic!("debug message length overflow");
        };
        len = next;
        i += 1;
    }
    if len == 0 {
        return "";
    }
    let mut message = Table::new(len);
    let mut i = 0;
    while i < pieces.len() {
        let bytes = pieces[i].as_bytes();
        let mut j = 0;
        while j < bytes.len() {
            message.push(bytes[j]);
            j += 1;
        }
        i += 1;
    }
    match core::str::from_utf8(message.keep()) {
        Ok(text) => text,
        Err(_) => "blaze-text: no debug form",
    }
}
