//! A debug form for every type, in place of `{:?}` and `#[derive(Debug)]`: read from the type
//! by compile-time reflection (`core::mem::type_info`), with no derive and no bound.
//!
//! How it works. For each type the walk reaches, a constant [`Form`] is computed at compile
//! time from the type's reflection: a leaf (integer, float, `bool`, `char`, string, address),
//! a reference, an array, or parts (a struct's, a tuple's or each enum variant's fields, each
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
//! `blaze-text` supplies explicit [`DebugForm`] impls for `NonZero<T>` and `Option<NonZero<T>>`
//! across all primitive integer types.
//!
//! Enums. A value gives its discriminant (`discriminant_value`), not its variant's index, and
//! reflection on the pinned nightly (and upstream, 5fb8a16f5f) names no variant's
//! discriminant, so which variant a value is can be read only where index and discriminant
//! are known to be equal. That is proved for `core::option::Option` and
//! `core::result::Result` (their definitions in the pinned `core` set no discriminant, and the
//! name `core::..` can be no other crate's), and nothing else ([`reads_variants`]). Every other
//! enum stops the build with a message naming it and the line that gives it its own form:
//! [`crate::debug_variants!`] for a fieldless enum (an exhaustive `match`, so it is right by
//! construction), else an `impl DebugForm`. What the compiler fork needs to lift this: a
//! compile-time intrinsic `type_id_variant_discriminant(TypeId, usize) -> u128` (the bits of
//! `AdtDef::discriminant_for_variant`, beside `type_id_variant_name` in
//! rustc_const_eval/src/const_eval/machine.rs), so the walk maps a discriminant to its index.
//! A `#[repr(packed)]` struct implements [`DebugForm`]: its fields are not aligned, and the
//! walk reads a field in place.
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
//! Two traps of the pinned nightly, kept clear of. Reflection's `info()` panics the compiler
//! on every tuple (crates/blaze-std/src/own/raw.rs says where), so a tuple is known by its
//! name (`(`) and never asked of `info()`. And a reference's pointee is asked its size before
//! its kind, so a pointee that is a tuple is never asked of `info()` either.

use core::alloc::Allocator;
use core::any::TypeId;
use core::marker::PhantomData;
use core::mem::type_info::{self, TypeKind};
use core::ops::{Range, RangeInclusive};
use core::ptr::{self, DynMetadata, NonNull};

use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Arc, BTreeMap, BTreeSet, Box, FixedString, Rc, String, Vec, VecDeque};

use crate::plant::TextPlant;
use crate::put::Put;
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

/// A sized value's form: its own [`DebugForm`], else the one reflection reads.
fn sized<T>(x: &T, out: &mut dyn Put, plant: TextPlant) {
    // One constant per type, its own form found first: a type with one is never reflected on,
    // so a field reflection cannot read (`NonNull`'s pattern type in a `Vec`) is never asked.
    let form: Form = const { form::<T>() };
    let variant = match form {
        Form::Enum { .. } => variant_index(x),
        _ => 0,
    };
    // SAFETY: `form` was read from `T`'s own reflection, and `x` is a live, aligned `T`.
    unsafe { walk(form, ptr::from_ref(x).cast::<u8>(), variant, out, plant) }
}

/// The index of `x`'s variant: its discriminant, read at the discriminant's own width.
fn variant_index<T>(x: &T) -> u128 {
    let discriminant = core::intrinsics::discriminant_value(x);
    let at = ptr::from_ref(&discriminant).cast::<u8>();
    // SAFETY: `at` points at the discriminant, of the size matched, which is an integer of
    // that width.
    unsafe {
        match size_of_val(&discriminant) {
            1 => u128::from(at.read()),
            2 => u128::from(at.cast::<u16>().read()),
            4 => u128::from(at.cast::<u32>().read()),
            8 => u128::from(at.cast::<u64>().read()),
            16 => at.cast::<u128>().read(),
            _ => unreachable!("a discriminant is an integer of 1, 2, 4, 8 or 16 bytes"),
        }
    }
}

/// A field: its name (a tuple's is its index), its offset in its parent, and its type's
/// [`Reflect`].
#[derive(Clone, Copy)]
struct Field {
    name: &'static str,
    offset: usize,
    write: DynMetadata<dyn Reflect>,
}

/// A struct's or a variant's name and fields; `named` when written `{ a: .. }`.
#[derive(Clone, Copy)]
struct Parts {
    name: &'static str,
    fields: &'static [Field],
    named: bool,
}

/// What a type is, as the walk reads it.
#[derive(Clone, Copy)]
enum Form {
    /// The type's own [`DebugForm`].
    Own(DynMetadata<dyn DebugForm>),
    /// A type's `core::fmt::Debug` impl when reflection cannot read its variants/fields.
    CoreDebug(DynMetadata<dyn core::fmt::Debug>),
    Bool,
    Char,
    Unsigned(usize),
    Signed(usize),
    Float(usize),
    /// `&str` or `&mut str`.
    Str,
    /// `&[E]` or `&mut [E]`.
    Slice { element: DynMetadata<dyn Reflect>, stride: usize },
    /// `[E; len]`.
    Array { element: DynMetadata<dyn Reflect>, stride: usize, len: usize },
    /// `&U` or `&mut U`, `U` sized.
    To(DynMetadata<dyn Reflect>),
    /// A raw pointer or a function pointer: written as its address, as `{:?}` does.
    Address,
    Tuple(&'static [Field]),
    Struct(Parts),
    Enum { type_name: &'static str, variants: &'static [Parts] },
}

/// # Safety
///
/// `at` points at a live value whose type `form` was read from; for an enum, `variant` is the
/// value's discriminant.
unsafe fn walk(form: Form, at: *const u8, variant: u128, out: &mut dyn Put, plant: TextPlant) {
    // SAFETY (every read below): the form says what type is at `at`, and it is aligned for it.
    unsafe {
        match form {
            Form::Own(own) => {
                let value: &dyn DebugForm = &*ptr::from_raw_parts::<dyn DebugForm>(at.cast::<()>(), own);
                value.debug_form(out);
            }
            Form::CoreDebug(dbg) => {
                use core::fmt::Write as _;
                struct PutFmt<'a>(&'a mut dyn Put);
                impl core::fmt::Write for PutFmt<'_> {
                    fn write_str(&mut self, s: &str) -> core::fmt::Result {
                        self.0.put_str(s);
                        Ok(())
                    }
                }
                let value: &dyn core::fmt::Debug = &*ptr::from_raw_parts::<dyn core::fmt::Debug>(at.cast::<()>(), dbg);
                let pretty = out.pretty();
                let mut sink = PutFmt(out);
                let _ = if pretty { write!(sink, "{value:#?}") } else { write!(sink, "{value:?}") };
            }
            Form::Bool =>_ = out.bool(at.cast::<bool>().read()),
            Form::Char => char_debug(at.cast::<char>().read(), out),
            Form::Unsigned(1) => _ = out.int(at.read()),
            Form::Unsigned(2) => _ = out.int(at.cast::<u16>().read()),
            Form::Unsigned(4) => _ = out.int(at.cast::<u32>().read()),
            Form::Unsigned(8) => _ = out.int(at.cast::<u64>().read()),
            Form::Unsigned(_) => _ = out.int(at.cast::<u128>().read()),
            Form::Signed(1) => _ = out.int(at.cast::<i8>().read()),
            Form::Signed(2) => _ = out.int(at.cast::<i16>().read()),
            Form::Signed(4) => _ = out.int(at.cast::<i32>().read()),
            Form::Signed(8) => _ = out.int(at.cast::<i64>().read()),
            Form::Signed(_) => _ = out.int(at.cast::<i128>().read()),
            Form::Float(4) => _ = out.float_debug(at.cast::<f32>().read()),
            Form::Float(_) => _ = out.float_debug(at.cast::<f64>().read()),
            Form::Str => str_debug(&*at.cast::<*const str>().read(), out),
            Form::Slice { element, stride } => {
                let slice = at.cast::<*const [u8]>().read();
                elements(slice.cast::<u8>(), slice.len(), stride, element, out, plant);
            }
            Form::Array { element, stride, len } => elements(at, len, stride, element, out, plant),
            Form::To(write) => field(at.cast::<*const u8>().read(), write, out, plant),
            Form::Address => address(at.cast::<usize>().read(), out),
            // `()`: `core` writes it as the text `()`, not as a tuple of nothing.
            Form::Tuple([]) => out.put_str("()"),
            Form::Tuple(fields) => {
                let mut tuple = DebugTuple::new(out, "");
                for f in fields {
                    // The field's offset in a live tuple, per the caller.
                    tuple.field_with(|o| field(at.add(f.offset), f.write, o, plant));
                }
                tuple.finish();
            }
            Form::Struct(parts) => self::parts(at, parts, out, plant),
            Form::Enum { type_name, variants } => match usize::try_from(variant).ok().and_then(|i| variants.get(i)) {
                Some(parts) => self::parts(at, *parts, out, plant),
                _ => panic!(
                    "blaze-text: a `{type_name}` has discriminant {variant}, which names no variant by index: an enum with \
                     discriminants set by hand implements `blaze_text::DebugForm`"
                ),
            },
        }
    }
}

/// `[a, b]` from `len` elements `stride` bytes apart.
///
/// # Safety
///
/// `at` points at `len` live values of the type `write` is for, `stride` bytes apart.
unsafe fn elements(
    at: *const u8,
    len: usize,
    stride: usize,
    write: DynMetadata<dyn Reflect>,
    out: &mut dyn Put,
    plant: TextPlant,
) {
    let mut list = DebugList::new(out, b'[', b']');
    for i in 0..len {
        // SAFETY: element `i` of `len`, per the caller.
        list.entry_with(|o| unsafe { field(at.add(i * stride), write, o, plant) });
    }
    list.finish();
}

/// `Name`, `Name(a, b)` or `Name { x: a, y: b }` (or their pretty forms).
///
/// # Safety
///
/// `at` points at a live value with these parts.
unsafe fn parts(at: *const u8, parts: Parts, out: &mut dyn Put, plant: TextPlant) {
    if parts.fields.is_empty() {
        out.put_str(parts.name);
        return;
    }
    match parts.named {
        true => {
            let mut form = DebugStruct::new(out, parts.name);
            for f in parts.fields {
                // SAFETY: the field's offset in a live value, per the caller.
                form.field_with(field_name(f.name, plant), |o| unsafe { field(at.add(f.offset), f.write, o, plant) });
            }
            form.finish();
        }
        false => {
            let mut form = DebugTuple::new(out, parts.name);
            for f in parts.fields {
                // SAFETY: the field's offset in a live value, per the caller.
                form.field_with(|o| unsafe { field(at.add(f.offset), f.write, o, plant) });
            }
            form.finish();
        }
    }
}

/// An address as `{:?}` writes a pointer: `0x` and its hex; in `{:#?}`, every hex digit of a
/// `usize` (`{:#p}`'s zero padding, which the alternate flag turns on).
fn address(addr: usize, out: &mut dyn Put) {
    out.put_str("0x");
    match out.pretty() {
        true => _ = out.hex_full(addr),
        false => _ = out.hex(addr),
    }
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
/// `at` points at a live, aligned value of the type `write` is for.
unsafe fn field(at: *const u8, write: DynMetadata<dyn Reflect>, out: &mut dyn Put, plant: TextPlant) {
    // SAFETY: per the caller; `write` is that type's vtable for `Reflect`.
    let value: &dyn Reflect = unsafe { &*ptr::from_raw_parts::<dyn Reflect>(at.cast::<()>(), write) };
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
    form_of(id, name)
}

/// The form of the sized type `id`, not a tuple.
#[rustc_comptime]
fn form_of(id: TypeId, name: &'static str) -> Form {
    let size = match id.size() {
        Some(size) => size,
        None => refuse(name, "is not sized"),
    };
    match id.info().kind {
        TypeKind::Bool => Form::Bool,
        TypeKind::Char => Form::Char,
        TypeKind::Int if id.is_signed() => Form::Signed(size),
        TypeKind::Int => Form::Unsigned(size),
        TypeKind::Float if size == 4 || size == 8 => Form::Float(size),
        TypeKind::Float => refuse(name, "is a float of a width blaze-text writes no debug form for"),
        TypeKind::Reference => match id.points_to() {
            Some(pointee) => pointee_form(pointee, name),
            None => refuse(name, "is a reference reflection names no pointee for"),
        },
        TypeKind::Pointer | TypeKind::FnPtr => Form::Address,
        TypeKind::Array => match id.element_ty() {
            Some(element) => {
                let len = id.array_len();
                Form::Array { element: reflect_of(element, name), stride: if len == 0 { 0 } else { size / len }, len }
            }
            None => refuse(name, "is an array reflection names no element type for"),
        },
        TypeKind::Struct => {
            let fields = fields_of(id, 0, name);
            Form::Struct(Parts { name: short_name(name), fields, named: named(fields) })
        }
        TypeKind::Enum if reads_variants(name) => {
            let count = id.variants();
            Form::Enum { type_name: name, variants: variants_of(id, count, name) }
        }
        TypeKind::Enum => match id.trait_info_of::<dyn core::fmt::Debug>() {
            Some(dbg) => Form::CoreDebug(dbg.get_vtable()),
            None => refuse_enum(id, name),
        },
        _ => match id.trait_info_of::<dyn core::fmt::Debug>() {
            Some(dbg) => Form::CoreDebug(dbg.get_vtable()),
            None if starts_with(name, "pattern_type!(usize is ") => Form::Unsigned(size),
            None => refuse(name, "is a union, a closure, a `dyn` or another type reflection gives no fields for"),
        },
    }
}

/// Whether the enum named `name` is one whose variant indexes are proved equal to its
/// discriminants: `core`'s `Option` and `Result`, whose definitions in the pinned `core` set
/// no discriminant by hand. No other enum: reflection names no variant's discriminant, so for
/// any other the index a value's discriminant names cannot be shown to be its variant's.
#[rustc_comptime]
pub(crate) fn reads_variants(name: &str) -> bool {
    starts_with(name, "core::option::Option<") || starts_with(name, "core::result::Result<")
}

/// Whether `T` is an enum the walk reads, for the tests.
#[cfg(test)]
#[rustc_comptime]
pub(crate) fn walks_enum<T>() -> bool {
    reads_variants(core::intrinsics::reflection::type_name::<T>())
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
    let room = 2 * count + 6;
    let pieces = allocate::<&str>(room);
    let mut n = 0;
    n = push(pieces, room, n, why);
    n = push(pieces, room, n, name);
    n = push(pieces, room, n, cannot);
    n = push(pieces, room, n, "`blaze_text::debug_variants!(");
    n = push(pieces, room, n, short_name(name));
    let mut i = 0;
    while i < count {
        n = push(pieces, room, n, if i == 0 { " { " } else { ", " });
        n = push(pieces, room, n, id.variant(i).name());
        i += 1;
    }
    n = push(pieces, room, n, " });`");
    panic!("{}", join(keep(pieces, n)))
}

/// `piece` at `pieces[n]`, of `room`; the next `n`.
#[rustc_comptime]
fn push(pieces: *mut &'static str, room: usize, n: usize, piece: &'static str) -> usize {
    assert!(n < room, "blaze-text: the refusal's pieces outgrew their room");
    // SAFETY: `n < room`, the room `pieces` was allocated with.
    unsafe { pieces.add(n).write(piece) };
    n + 1
}

/// The form of a reference to `pointee`.
#[rustc_comptime]
fn pointee_form(pointee: TypeId, name: &'static str) -> Form {
    // A sized pointee (perhaps a tuple, so asked its size first) is written by its own form.
    if pointee.size().is_some() {
        return Form::To(reflect_of(pointee, name));
    }
    match pointee.info().kind {
        TypeKind::Str(_) => Form::Str,
        TypeKind::Slice => match pointee.element_ty() {
            Some(element) => match element.size() {
                Some(stride) => Form::Slice { element: reflect_of(element, name), stride },
                None => refuse(name, "is a slice of unsized elements"),
            },
            None => refuse(name, "is a slice reflection names no element type for"),
        },
        _ => refuse(name, "points at a `dyn` or another unsized type: implement `blaze_text::DebugForm` for it"),
    }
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
    let at = allocate::<Field>(count);
    let mut i = 0;
    while i < count {
        let field = id.field(variant, i);
        let name = field.name();
        // SAFETY: `at` holds `count` fields' room; `i < count`.
        unsafe { at.add(i).write(Field { name, offset: field.offset(), write: reflect_of(field.type_id(), parent) }) };
        i += 1;
    }
    keep(at, count)
}

/// Each variant's name and fields.
#[rustc_comptime]
fn variants_of(id: TypeId, count: usize, name: &'static str) -> &'static [Parts] {
    if count == 0 {
        return &[];
    }
    let at = allocate::<Parts>(count);
    let mut i = 0;
    while i < count {
        let fields = fields_of(id, i, name);
        // SAFETY: `at` holds `count` variants' room; `i < count`.
        unsafe { at.add(i).write(Parts { name: id.variant(i).name(), fields, named: named(fields) }) };
        i += 1;
    }
    keep(at, count)
}

/// Room for `count` values in the compile-time heap.
#[rustc_comptime]
fn allocate<T>(count: usize) -> *mut T {
    // SAFETY: a fresh compile-time allocation of `count` values' size at their alignment.
    unsafe { core::intrinsics::const_allocate(size_of::<T>() * count, align_of::<T>()).cast::<T>() }
}

/// The `count` values written at `at`, kept in the binary as a slice.
#[rustc_comptime]
fn keep<T>(at: *mut T, count: usize) -> &'static [T] {
    // SAFETY: `at` is a compile-time allocation from `allocate`, its `count` values all
    // written; made global, it is immutable and lives for the program.
    unsafe {
        let kept = core::intrinsics::const_make_global(at.cast::<u8>()).cast::<T>();
        core::slice::from_raw_parts(kept, count)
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

    #[inline]
    fn pretty(&self) -> bool {
        true
    }
}

/// The sink of [`Writes::debug_pretty`] and a `{:#?}` bridge: what it wraps, made pretty.
pub(crate) struct Pretty<'a> {
    pub(crate) inner: &'a mut dyn Put,
}

impl Put for Pretty<'_> {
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

    #[inline]
    fn pretty(&self) -> bool {
        true
    }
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

debug_variants!(core::cmp::Ordering { Less, Equal, Greater });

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
    }
}

/// The address, as `{:?}` writes it.
impl<T: ?Sized> DebugForm for NonNull<T> {
    fn debug_form(&self, out: &mut dyn Put) {
        address(self.as_ptr().addr(), out);
    }
}

macro_rules! impl_nonzero_debug_form {
    ($($int:ty),+ $(,)?) => {
        $(
            impl DebugForm for core::num::NonZero<$int> {
                fn debug_form(&self, out: &mut dyn Put) {
                    let _ = out.int(self.get());
                }
            }

            impl DebugForm for Option<core::num::NonZero<$int>> {
                fn debug_form(&self, out: &mut dyn Put) {
                    match self {
                        Some(v) => {
                            let val = v.get();
                            let _ = out.debug_tuple("Some", |t| t.field(&val));
                        }
                        None => out.put_str("None"),
                    }
                }
            }
        )+
    };
}

impl_nonzero_debug_form!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize);

/// Stops the build: `name` has no debug form blaze-text can read.
#[rustc_comptime]
fn refuse(name: &'static str, why: &'static str) -> ! {
    panic!("{}", join(&["blaze-text: no debug form for `", name, "`: it ", why, "; implement `blaze_text::DebugForm` for it"]))
}

/// The pieces as one string, at compile time.
#[rustc_comptime]
fn join(pieces: &[&str]) -> &'static str {
    let mut len = 0;
    let mut i = 0;
    while i < pieces.len() {
        len += pieces[i].len();
        i += 1;
    }
    let at = allocate::<u8>(len);
    let mut filled = 0;
    let mut i = 0;
    while i < pieces.len() {
        let bytes = pieces[i].as_bytes();
        let mut j = 0;
        while j < bytes.len() {
            // SAFETY: `filled < len`, the sum of the pieces' lengths.
            unsafe { at.add(filled).write(bytes[j]) };
            filled += 1;
            j += 1;
        }
        i += 1;
    }
    match core::str::from_utf8(keep(at, len)) {
        Ok(text) => text,
        Err(_) => "blaze-text: no debug form",
    }
}
