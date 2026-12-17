//! A declaration record to Rust text: the form the expansion pipeline takes (it lexes the text,
//! `blaze_expand::tokens::lex`), deterministic (the record's order, nothing else), with every
//! declaration it leaves out, or renders only in part, as a [`Finding`].
//!
//! The choices, and why:
//! - `pub mod NAME { .. }` with the lints of C's naming allowed inside it: C names are kept as
//!   written, so a reader searches the header and the Rust for one name.
//! - Functions and data in `unsafe extern "ABI" { .. }` blocks, one a calling convention, each
//!   item `pub unsafe fn` / `pub unsafe static`: a call into C is unsafe, and the block says so.
//!   `#[link_name]` where the symbol is not the name; `"\u{1}"` before a literal symbol (an asm
//!   label), which no platform prefix is added to. `#[link(name = ..)]` from `link`.
//! - Every C scalar by its `::core::ffi` name (`c_long`, not `i64`), and every Rust primitive by
//!   `::core::primitive` (a header's `typedef int bool;` would otherwise shadow `bool`); a
//!   static assert per scalar kind that `core`'s size is the record's, so a record for one target
//!   cannot compile silently for another.
//! - A struct or union as `#[repr(C)]` (with `packed(N)` or `align(N)` where the front end's
//!   layout needs them), its fields at the front end's offsets (explicit `__pad_N` bytes where
//!   `repr(C)` alone would place a field earlier), and a static assert of its size, its alignment
//!   and each field's offset. A layout `repr(C)` cannot reproduce is the record's bytes,
//!   `__bytes: [u8; SIZE]` at its alignment, and a finding.
//! - A bitfield as its storage unit (`__bitfield_N`, the unsigned integer of the unit's size)
//!   and two accessors (`x()`, `set_x()`), with the target's bit order.
//! - An enum as `#[repr(transparent)] pub struct E(pub UNDERLYING)` with an associated const a
//!   constant: C's enums are integers (any value is a valid `E`), which a Rust `enum` is not.
//!   An anonymous enum's constants are module constants of its underlying type.
//! - An opaque (declared, never defined) struct as a zero-sized struct with a private field
//!   and a `PhantomData<(*mut u8, PhantomPinned)>`: it cannot be built, moved out of a pointer,
//!   sent or shared, only pointed at.
//! - A pointer to a function as `Option<unsafe extern "ABI" fn(..) -> R>`: C's function
//!   pointers are nullable, and `Option` of a fn pointer is a pointer.
//! - A keyword as a raw identifier (`r#type`); a name not even a raw identifier can spell is a
//!   finding ([`Unexpressed::ReservedName`]): a declaration is dropped, a field renamed
//!   `__field_N` and a parameter written `_`.
//! - C++ parts of the record (namespaces, overloads, methods, bases, a relocation fact other
//!   than trivially copyable, references, may-throw) are not rendered yet: each a finding of
//!   its own cause (`Cpp*`), never a silent skip.
//! - What the import's own unit holds ([`UnitKey`]) in `unsafe extern` blocks of their own, with
//!   no `#[link]` (the unit is the import's, not the library's), each item bound to the unit's
//!   symbol for it by `#[link_name]`: a function the headers define with internal or inline
//!   linkage as a normal `pub unsafe fn` (its thunk); a header-local variable as
//!   `pub safe fn NAME() -> *mut T`, its address (no `static mut`: the variable's one
//!   instance is the unit's, and a raw pointer is the one honest handle on data that C code
//!   writes behind Rust's back); a `macro_fn` as a `pub unsafe fn` (its wrapper).
//! - A macro naming a variable's address (`#define Py_None (&_Py_NoneStruct)`) as a safe
//!   `pub fn NAME() -> *mut T`: a raw pointer to a static is safe to make, and a function, not
//!   a `const`, because a static's address is not a constant on every target (an extern
//!   static's is a relocation, and Rust refuses a `const` that reads one).
//! - A macro naming a table's slot (`#define PyArray_Type (*(PyTypeObject *)PyArray_API[2])`)
//!   becomes a `pub unsafe fn`. Data slots return the macro's pointer type or a null
//!   pointer if the table is missing. Callable slots return `Some(result)` or `None`
//!   if the table or entry is missing. Only the header vouches for each entry's type.

use blaze_hash::cap::Set;
use blaze_own::{Alloc, DropWith, LinearGuard, replace_linear};
use blaze_own::cap::{String, Vec};

use crate::finding::Finding;
use crate::grammar::{MacroType, Request};
use crate::key::UnitKey;
use crate::model::{
    Conv, DeclKind, FloatKind, FnAttrs, FnRow, IntKind, Linkage, MOST_DEPTH, MacroRow, MethodKind, Quals,
    RecordKind, Relocation, TypeRow, Unexpressed, VarAttrs, VarRow, join, tag, value,
};
use crate::view::{DeclsView, ViewError};
use crate::{NONE, at, narrow};

/// Why a record cannot be rendered at all (a declaration that cannot is a finding instead).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum RenderError {
    View(ViewError),
    MissingRow { table: &'static str, index: usize },
    /// More declarations than a row index holds.
    TooLarge,
    /// A declaration that rendered when its dependencies settled failed on the final pass: a
    /// bug of this module, named by its table and row.
    Unsettled { kind: DeclKind, row: u32, cause: Unexpressed },
    /// A `macro_fn` of the request that cannot be what it asks for, by its index in the
    /// request's (sorted) `macro_fns`: the program asked for it by name, so it is refused, not
    /// left out as a finding.
    MacroFn { index: u32, fault: MacroFnFault },
}

/// Why a `macro_fn` is refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MacroFnFault {
    /// A manually constructed request refers outside its parameter column.
    InvalidParameters,
    /// The headers have no function-like macro of the name.
    NoSuchMacro,
    /// The macro is one no function has the meaning of ([`Unexpressed::MacroIsFragment`],
    /// [`Unexpressed::MacroPastesOrAssigns`]), by the front end's cause.
    NotAFunction(Unexpressed),
    /// The headers declare a function of the name: it is the macro's meaning, and it renders.
    IsAFunction,
    /// The named type is not a `core::ffi` scalar or a type the module renders (by value, one
    /// whose layout is exact): `part` is the parameter's index, [`NONE`] for the result.
    UnknownType { part: u32 },
    InvalidSpelling { part: u32, cause: Unexpressed },
    /// The rendering has no unit to ask for the wrapper in (see [`UnitKey`]).
    NoUnit,
    /// Another rendered declaration has the name.
    NameClash,
}

/// A rendered module and its findings.
pub struct Rendered<'a> {
    alloc: Alloc<'a>,
    pub rust: String,
    pub findings: Vec<Finding>,
}

impl Drop for Rendered<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.rust, String::new()).drop_with(self.alloc);
        with alloc = self.alloc {
            self.findings.clear_and_free();
        }
    }
}

// The formatter calls fmt::Write without an allocation capability. Lend it
// the capability only for the duration of this write.
fn append(out: &mut String, args: core::fmt::Arguments<'_>) using alloc: Alloc<'_> {
    struct Sink<'s, 'a>(&'s mut String, Alloc<'a>);

    impl core::fmt::Write for Sink<'_, '_> {
        fn write_str(&mut self, text: &str) -> core::fmt::Result {
            with alloc = self.1 { self.0.push_str(text); }
            Ok(())
        }
    }

    blaze_own::text::format_into(&mut Sink(out, alloc), args);
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Status {
    Keep,
    Drop(Unexpressed),
}

/// A rendering failure inside a declaration: the cause, and the part (field or parameter)
/// it is at, [`NONE`] for the whole.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Fail {
    cause: Unexpressed,
    part: u32,
}

fn fail(cause: Unexpressed) -> Fail {
    Fail { cause, part: NONE }
}

const STRICT: &[&str] = &[
    "as", "break", "const", "continue", "else", "enum", "extern", "false", "fn", "for", "if", "impl", "in", "let",
    "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "static", "struct", "trait", "true", "type",
    "unsafe", "use", "where", "while", "async", "await", "dyn", "abstract", "become", "box", "do", "final", "macro",
    "override", "priv", "typeof", "unsized", "virtual", "yield", "try", "gen",
];

const UNSPELLABLE: &[&str] = &["self", "Self", "super", "crate", "_"];

fn unspellable(name: &str) -> bool {
    // GNU C permits '$' in names. It can occur in a link_name string, never a Rust identifier.
    UNSPELLABLE.contains(&name) || name.contains('$')
}

/// `name` as a Rust identifier into `out`: raw for a keyword, refused for a name no identifier
/// spells.
fn ident(out: &mut String, name: &str) -> Result<(), Fail> using alloc: Alloc<'_> {
    if unspellable(name) {
        return Err(fail(Unexpressed::ReservedName));
    }
    if STRICT.contains(&name) {
        out.push_str("r#");
    }
    out.push_str(name);
    Ok(())
}

/// The unsigned primitive of a storage unit's size.
fn unsigned_of(size: u32, offset: u32, pack: u32) -> Option<(&'static str, &'static str, u32)> {
    let align = if pack == 0 { size } else { size.min(pack) };
    if align == 0 || offset % align != 0 {
        return None;
    }
    match size {
        1 => Some(("u8", "i8", 8)),
        2 => Some(("u16", "i16", 16)),
        4 => Some(("u32", "i32", 32)),
        8 => Some(("u64", "i64", 64)),
        16 => Some(("u128", "i128", 128)),
        _ => None,
    }
}

fn c_int_name(kind: IntKind) -> &'static str {
    match kind {
        IntKind::Char => "::core::ffi::c_char",
        IntKind::SChar => "::core::ffi::c_schar",
        IntKind::UChar => "::core::ffi::c_uchar",
        IntKind::Short => "::core::ffi::c_short",
        IntKind::UShort => "::core::ffi::c_ushort",
        IntKind::Int => "::core::ffi::c_int",
        IntKind::UInt => "::core::ffi::c_uint",
        IntKind::Long => "::core::ffi::c_long",
        IntKind::ULong => "::core::ffi::c_ulong",
        IntKind::LongLong => "::core::ffi::c_longlong",
        IntKind::ULongLong => "::core::ffi::c_ulonglong",
        IntKind::Int128 => "::core::primitive::i128",
        IntKind::UInt128 => "::core::primitive::u128",
    }
}

/// Rust spelling and index into the ABI assertions for each supported scalar.
fn scalar_name(row: TypeRow) -> Result<(&'static str, usize), Fail> {
    match row.kind {
        tag::BOOL => Ok(("::core::primitive::bool", 0)),
        tag::INT => {
            let kind = IntKind::from_byte(row.extra).ok_or_else(|| fail(Unexpressed::NotAValue))?;
            Ok((c_int_name(kind), 1 + usize::from(kind.byte())))
        }
        tag::FLOAT => {
            let kind = FloatKind::from_byte(row.extra).ok_or_else(|| fail(Unexpressed::NotAValue))?;
            let name = match (kind, row.a) {
                (FloatKind::Float, 4) => "::core::primitive::f32",
                (FloatKind::Double | FloatKind::LongDouble, 8) => "::core::primitive::f64",
                (FloatKind::Float16, _) => return Err(fail(Unexpressed::Float16)),
                (FloatKind::Float128, _) => return Err(fail(Unexpressed::Float128)),
                (FloatKind::Float | FloatKind::Double | FloatKind::LongDouble, _) => return Err(fail(Unexpressed::LongDouble)),
            };
            Ok((name, 1 + IntKind::ALL.len() + usize::from(kind.byte())))
        }
        _ => Err(fail(Unexpressed::NotAValue)),
    }
}

fn abi_name(conv: Conv) -> Result<&'static str, Fail> {
    match conv {
        Conv::C => Ok("C"),
        Conv::Win64 => Ok("win64"),
        Conv::SysV64 => Ok("sysv64"),
        Conv::Stdcall => Ok("stdcall"),
        Conv::Fastcall => Ok("fastcall"),
        Conv::Thiscall => Ok("thiscall"),
        Conv::Aapcs => Ok("aapcs"),
        Conv::Vectorcall => Err(fail(Unexpressed::UnstableConvention)),
    }
}

/// How a record is written.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Form {
    /// Declared, never defined.
    Opaque,
    /// Its fields, as the front end laid them out; `exact` when no byte was added that the C
    /// type does not have (so passing it by value is classified as C classifies it).
    Fields { exact: bool, contains_aligned: bool },
    /// Its bytes alone.
    Bytes,
}

/// What is known of a type's layout: size and alignment in bytes, and exactness for calls.
type Layout = Option<(u64, u64, bool)>;

struct R<'v, 'r> {
    v: DeclsView<'v>,
    request: &'r Request<'r>,
    rec: Vec<Status>,
    form: Vec<Form>,
    /// A record's rendered name: its own, the typedef's that names it, else `__anon_N`.
    rec_name: Vec<u32>,
    first_anon: usize,
    enums: Vec<Status>,
    /// An enum's rendered name (its own or its typedef's); [`NONE`]: rendered as its integer.
    enum_name: Vec<u32>,
    typedefs: Vec<Status>,
    /// A typedef that only repeats its record's or enum's name (`typedef struct s s;`).
    alias: Vec<bool>,
    fns: Vec<Status>,
    vars: Vec<Status>,
    macros: Vec<Status>,
    findings: Vec<Finding>,
    /// The import's unit, which local functions, header-local variables and `macro_fn`s are
    /// bound to; `None`: there is none, and each is a finding (a `macro_fn` an error).
    unit: Option<UnitKey>,
}

impl<'a> DropWith<Alloc<'a>> for R<'_, '_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.rec.drop_with(alloc);
        self.form.drop_with(alloc);
        self.rec_name.drop_with(alloc);
        self.enums.drop_with(alloc);
        self.enum_name.drop_with(alloc);
        self.typedefs.drop_with(alloc);
        self.alias.drop_with(alloc);
        self.fns.drop_with(alloc);
        self.vars.drop_with(alloc);
        self.macros.drop_with(alloc);
        self.findings.drop_with(alloc);
    }
}

fn dependency<T: Copy>(rows: &[T], index: usize) -> Result<T, Fail> {
    rows.get(index).copied().ok_or_else(|| fail(Unexpressed::DependsOnDropped))
}

impl<'v, 'r> R<'v, 'r> {
    // Only render constructs R. It opens canonical bytes before allocating
    // each status column to match its table. All cross-table indices below
    // come from these checked rows or from iterating their own table.
    fn ty(&self, k: u32) -> Result<TypeRow, Fail> {
        dependency(self.v.types, at(k))
    }

    /// `k` with typedefs looked through.
    fn resolve(&self, mut k: u32) -> Result<u32, Fail> {
        for _ in 0..=MOST_DEPTH {
            let row = self.ty(k)?;
            match row.kind {
                tag::TYPEDEF => k = dependency(self.v.typedefs, at(row.a))?.ty,
                _ => return Ok(k),
            }
        }
        Err(fail(Unexpressed::NotAValue))
    }

    /// Array qualification follows the element through every dimension, stopping
    /// at a pointer's own qualifiers even when its pointee is const.
    fn is_const(&self, mut k: u32) -> Result<bool, Fail> {
        for _ in 0..=MOST_DEPTH {
            let row = self.ty(k)?;
            if row.quals & Quals::CONST.0 != 0 {
                return Ok(true);
            }
            match row.kind {
                tag::TYPEDEF => k = dependency(self.v.typedefs, at(row.a))?.ty,
                tag::ARRAY | tag::VA_LIST => k = row.a,
                _ => return Ok(false),
            }
        }
        Err(fail(Unexpressed::NotAValue))
    }

    /// Rust object sizes must fit the target's isize, even on a wider host.
    fn max_object_size(&self) -> u64 {
        let bits = u32::from(self.v.abi.pointer_size) * 8;
        u64::MAX >> 65u32.saturating_sub(bits)
    }

    fn layout(&self, k: u32, depth: u32) -> Layout {
        if depth > MOST_DEPTH {
            return None;
        }
        let row = *self.v.types.get(at(k))?;
        let abi = self.v.abi;
        match row.kind {
            tag::BOOL | tag::INT | tag::FLOAT => Some((u64::from(row.a), u64::from(row.b), true)),
            tag::POINTER | tag::REFERENCE => Some((u64::from(abi.pointer_size), u64::from(abi.pointer_align), true)),
            tag::ARRAY => {
                let (size, align, exact) = self.layout(row.a, depth + 1)?;
                match row.flags & tag::INCOMPLETE {
                    0 => {
                        let len = join(row.b, row.c);
                        Some((size.checked_mul(len)?, align, exact && len != 0))
                    }
                    _ => Some((0, align, false)),
                }
            }
            tag::RECORD => {
                let r = self.v.records.get(at(row.a))?;
                let exact = matches!(self.form.get(at(row.a))?, Form::Fields { exact: true, .. });
                (r.complete == 1).then_some((r.size, u64::from(r.align), exact))
            }
            tag::ENUM => match self.v.enums.get(at(row.a))?.underlying {
                NONE => None,
                u => self.layout(u, depth + 1),
            },
            tag::TYPEDEF => self.layout(self.v.typedefs.get(at(row.a))?.ty, depth + 1),
            tag::VA_LIST => self.layout(row.a, depth + 1),
            tag::UNEXPRESSIBLE => (row.a > 0 && row.b > 0).then_some((u64::from(row.a), u64::from(row.b), false)),
            _ => None,
        }
    }

    fn rec_ident(&self, out: &mut String, k: u32) -> Result<(), Fail> using alloc: Alloc<'_> {
        match dependency(&self.rec_name, at(k))? {
            NONE => {
                append(out, core::format_args!("__anon_{}", at(k) - self.first_anon));
                Ok(())
            }
            name => ident(out, self.v.name(name)),
        }
    }

    /// Whether the module renders a type named `name` (a record, an enum or a typedef), usable
    /// as a parameter or result by value when `by_value` (a record then of exact layout).
    fn renders_type(&self, name: &str, by_value: bool) -> bool {
        let named = |n: u32| n != NONE && self.v.name(n) == name;
        let record = self.rec_name.iter().zip(self.rec.iter()).zip(self.form.iter()).any(|((&n, &status), form)| {
            named(n) && status == Status::Keep && (!by_value || matches!(form, Form::Fields { exact: true, .. }))
        });
        let enumeration = self.enum_name.iter().zip(self.enums.iter()).zip(self.v.enums.iter()).any(|((&n, &status), e)| {
            named(n) && status == Status::Keep && (!by_value || e.underlying != NONE)
        });
        let typedef = self.v.typedefs.iter().zip(self.typedefs.iter()).zip(self.alias.iter()).any(|((t, &status), &alias)| {
            named(t.name) && status == Status::Keep && !alias
                && (!by_value || (self.resolve(t.ty).and_then(|id| self.ty(id)).is_ok_and(|row| row.kind != tag::ARRAY)
                    && self.layout(t.ty, 0).is_some_and(|(_, _, exact)| exact)))
        });
        record || enumeration || typedef
    }

    /// The text of type `k` into `out`. `by_value`: the type is a value here (a field, a
    /// parameter, a result, data), not a pointee; `call`: a parameter or result of a function,
    /// where a record's ABI must be exact.
    fn type_text(&self, out: &mut String, k: u32, by_value: bool, call: bool, depth: u32) -> Result<(), Fail> using alloc: Alloc<'_> {
        if depth > MOST_DEPTH {
            return Err(fail(Unexpressed::NotAValue));
        }
        let row = self.ty(k)?;
        match row.kind {
            tag::VOID => match by_value {
                true => Err(fail(Unexpressed::NotAValue)),
                false => {
                    out.push_str("::core::ffi::c_void");
                    Ok(())
                }
            },
            tag::BOOL | tag::INT | tag::FLOAT => {
                out.push_str(scalar_name(row)?.0);
                Ok(())
            }
            tag::POINTER => {
                let target = self.resolve(row.a)?;
                if self.ty(target)?.kind == tag::FUNCTION {
                    out.push_str("::core::option::Option<");
                    self.fn_pointer(out, target, depth + 1)?;
                    out.push_str(">");
                    return Ok(());
                }
                out.push_str(if self.is_const(row.a)? { "*const " } else { "*mut " });
                self.type_text(out, row.a, false, false, depth + 1)
            }
            tag::REFERENCE => Err(fail(Unexpressed::CppReference)),
            tag::ARRAY => {
                if call {
                    // C adjusts array parameters to pointers and never returns arrays.
                    return Err(fail(Unexpressed::NotAValue));
                }
                let len = join(row.b, row.c);
                if len > self.max_object_size().saturating_mul(2).saturating_add(1)
                    || !self.layout(k, depth).is_some_and(|(size, _, _)| size <= self.max_object_size())
                {
                    return Err(fail(Unexpressed::LayoutNotReproduced));
                }
                out.push_str("[");
                self.type_text(out, row.a, true, call, depth + 1)?;
                match row.flags & tag::INCOMPLETE {
                    0 => append(out, core::format_args!("; {len}]")),
                    _ => out.push_str("; 0]"),
                }
                Ok(())
            }
            tag::FUNCTION => Err(fail(Unexpressed::FunctionTypedef)),
            tag::RECORD => {
                if dependency(&self.rec, at(row.a))? != Status::Keep {
                    return Err(fail(Unexpressed::DependsOnDropped));
                }
                match (dependency(&self.form, at(row.a))?, by_value, call) {
                    (Form::Opaque, true, _) => return Err(fail(Unexpressed::IncompleteByValue)),
                    (Form::Bytes | Form::Fields { exact: false, .. }, true, true) => {
                        return Err(fail(Unexpressed::ByValueNotExact));
                    }
                    (Form::Opaque, false, _)
                    | (Form::Fields { exact: true, .. }, _, _)
                    | (Form::Bytes | Form::Fields { exact: false, .. }, false, _)
                    | (Form::Bytes | Form::Fields { exact: false, .. }, true, false) => {}
                }
                self.rec_ident(out, row.a)
            }
            tag::ENUM => {
                if dependency(&self.enums, at(row.a))? != Status::Keep {
                    return Err(fail(Unexpressed::DependsOnDropped));
                }
                let e = dependency(self.v.enums, at(row.a))?;
                match (dependency(&self.enum_name, at(row.a))?, e.underlying) {
                    (NONE, NONE) => Err(fail(Unexpressed::IncompleteByValue)),
                    (_, NONE) if by_value => Err(fail(Unexpressed::IncompleteByValue)),
                    (NONE, u) => self.type_text(out, u, by_value, call, depth + 1),
                    (name, _) => ident(out, self.v.name(name)),
                }
            }
            tag::TYPEDEF => {
                let alias = dependency(&self.alias, at(row.a))?;
                if dependency(&self.typedefs, at(row.a))? != Status::Keep && !alias {
                    return Err(fail(Unexpressed::DependsOnDropped));
                }
                // The checks a typedef's target needs here, by value or in a call.
                let target = dependency(self.v.typedefs, at(row.a))?;
                let mut scratch = crate::scoped(String::new());
                self.type_text(&mut scratch, target.ty, by_value, call, depth + 1)?;
                match alias {
                    true => out.push_str(scratch.as_str()),
                    false => ident(out, self.v.name(target.name))?,
                }
                Ok(())
            }
            tag::VA_LIST => self.type_text(out, row.a, by_value, call, depth + 1),
            tag::UNEXPRESSIBLE => Err(fail(Unexpressed::from_byte(row.extra).unwrap_or(Unexpressed::NotAValue))),
            _ => Err(fail(Unexpressed::NotAValue)),
        }
    }

    /// `unsafe extern "ABI" fn(..) -> R` for function type `k`.
    fn fn_pointer(&self, out: &mut String, k: u32, depth: u32) -> Result<(), Fail> using alloc: Alloc<'_> {
        let row = self.ty(k)?;
        if row.flags & tag::PROTOTYPED == 0 {
            return Err(fail(Unexpressed::Unprototyped));
        }
        let conv = Conv::from_byte(row.extra).ok_or_else(|| fail(Unexpressed::CallingConvention))?;
        let variadic = row.flags & tag::VARIADIC != 0;
        if variadic && conv != Conv::C {
            return Err(fail(Unexpressed::VariadicConvention));
        }
        append(out, core::format_args!("unsafe extern \"{}\" fn(", abi_name(conv)?));
        for (j, param) in self.v.params_of(&row).iter().enumerate() {
            if j > 0 {
                out.push_str(", ");
            }
            self.type_text(out, *param, true, true, depth + 1)
                .map_err(|f| Fail { cause: f.cause, part: narrow(j).unwrap_or(NONE) })?;
        }
        if variadic {
            out.push_str(if row.c == 0 { "..." } else { ", ..." });
        }
        out.push_str(")");
        self.result(out, row.a, false, depth)
    }

    /// Preserve non-void results even for diverging functions. An aggregate
    /// result can require a hidden pointer that shifts the explicit arguments.
    fn result(&self, out: &mut String, k: u32, noreturn: bool, depth: u32) -> Result<(), Fail> using alloc: Alloc<'_> {
        if self.ty(self.resolve(k)?)?.kind == tag::VOID {
            if noreturn {
                out.push_str(" -> !");
            }
            return Ok(());
        }
        out.push_str(" -> ");
        self.type_text(out, k, true, true, depth + 1)
    }

    fn header_finding(&mut self, kind: DeclKind, name: u32, ns: u32, header: u32, start: u32, len: u32, f: Fail) using alloc: Alloc<'_> {
        self.findings.push(Finding { kind, name, ns, cause: f.cause, header, at: start, len, part: f.part });
    }

    // ------------------------------------------------------------------- records

    /// The fields of record `k` into `out`, its asserts into `asserts`, its accessors into
    /// `accessors`; the findings of its parts into `parts`. The record's form is decided here.
    fn record_body(
        &self,
        k: u32,
        out: &mut String,
        asserts: &mut String,
        accessors: &mut String,
        parts: &mut Vec<Fail>,
    ) -> Result<Form, Fail> using alloc: Alloc<'_> {
        let r = dependency(self.v.records, at(k))?;
        if r.complete == 0 {
            return Ok(Form::Opaque);
        }
        let align = u64::from(r.align);
        // Rust limits both repr(align) and repr(packed) to 2^29.
        if !align.is_power_of_two() || align > (1 << 29) || r.size % align != 0 || r.size > self.max_object_size()
            || (r.pack != 0 && (!r.pack.is_power_of_two() || r.pack > (1 << 29)))
        {
            return Err(fail(Unexpressed::LayoutNotReproduced));
        }
        let union = r.kind == RecordKind::Union.byte();
        let little = self.v.abi.little_endian == 1;
        let pack = u64::from(r.pack);
        // Empty aggregates and bitfield storage have target-specific call
        // classification that size and offsets alone cannot establish.
        let mut exact = r.size != 0;
        let mut contains_aligned = false;
        let mut cur = 0u64;
        let mut max_align = 1u64;
        let mut name = crate::scoped(String::new());
        self.rec_ident(&mut name, k)?;
        let fields = self.v.fields_of(&r);
        let units = self.v.units_of(&r);
        let storage = |index: u32| -> Option<(usize, crate::model::UnitRow)> {
            let u = at(index.checked_sub(r.units_start)?);
            Some((u, *units.get(u)?))
        };
        // Slots in offset order: each plain field, and each unit (once, at its first bitfield).
        let mut pad = 0usize;
        let mut unit_done = crate::scoped(Vec::<bool>::new());
        unit_done.resize(units.len(), false);
        let mut ok = true;
        for (j, field) in fields.iter().enumerate() {
            let part = narrow(j).unwrap_or(NONE);
            exact &= field.bitfield == 0;
            let (want, size, align, text) = match field.bitfield {
                // The following field's recorded offset already includes the barrier.
                1 if field.width == 0 => continue,
                1 => {
                    let (u, unit) = storage(field.unit).ok_or(Fail { cause: Unexpressed::BitfieldWindow, part })?;
                    let done = unit_done.get_mut(u).ok_or(Fail { cause: Unexpressed::BitfieldWindow, part })?;
                    if *done {
                        continue;
                    }
                    *done = true;
                    let mut text = crate::scoped(String::new());
                    let align = match unsigned_of(unit.size, unit.offset, r.pack) {
                        Some((prim, _, _)) => {
                            append(&mut text, core::format_args!("::core::primitive::{prim}"));
                            u64::from(unit.size)
                        }
                        None => {
                            append(&mut text, core::format_args!("[::core::primitive::u8; {}]", unit.size));
                            exact = false;
                            1
                        }
                    };
                    let mut field_name = crate::scoped(String::new());
                    append(&mut field_name, core::format_args!("__bitfield_{u}"));
                    (u64::from(unit.offset), u64::from(unit.size), align, (field_name, text))
                }
                _ => {
                    // Follow by-value containment only. Rust forbids even
                    // transitively aligned records inside packed records.
                    let mut member = self.ty(self.resolve(field.ty)?)?;
                    for _ in 0..MOST_DEPTH {
                        if member.kind != tag::ARRAY && member.kind != tag::VA_LIST {
                            break;
                        }
                        member = self.ty(self.resolve(member.a)?)?;
                    }
                    if member.kind == tag::ARRAY || member.kind == tag::VA_LIST {
                        ok = false;
                        break;
                    }
                    if member.kind == tag::RECORD {
                        contains_aligned |= match dependency(&self.form, at(member.a))? {
                            Form::Fields { contains_aligned, .. } => contains_aligned,
                            Form::Bytes => dependency(self.v.records, at(member.a))?.align > 1,
                            Form::Opaque => false,
                        };
                        if pack != 0 && contains_aligned {
                            ok = false;
                            break;
                        }
                    }
                    let mut field_name = crate::scoped(String::new());
                    match field.name {
                        NONE => append(&mut field_name, core::format_args!("__anon_{j}")),
                        n => {
                            if ident(&mut field_name, self.v.name(n)).is_err() {
                                field_name.clear();
                                append(&mut field_name, core::format_args!("__field_{j}"));
                                parts.push(Fail { cause: Unexpressed::ReservedName, part });
                            }
                        }
                    }
                    let layout = self.layout(field.ty, 0);
                    let mut text = crate::scoped(String::new());
                    let (size, align) = match (self.type_text(&mut text, field.ty, true, false, 0), layout) {
                        (Ok(()), Some((size, align, field_exact))) => {
                            exact &= field_exact;
                            (size, align)
                        }
                        (Err(f), Some((size, _, _))) if size <= r.size => {
                            text.clear();
                            append(&mut text, core::format_args!("[::core::primitive::u8; {size}]"));
                            parts.push(Fail { cause: f.cause, part });
                            exact = false;
                            (size, 1)
                        }
                        (Err(_), Some(_)) => {
                            ok = false;
                            break;
                        }
                        (Ok(()) | Err(_), None) => {
                            parts.push(Fail { cause: Unexpressed::LayoutNotReproduced, part });
                            ok = false;
                            break;
                        }
                    };
                    let offset_bits = field.offset_bits;
                    if offset_bits % 8 != 0 {
                        ok = false;
                        break;
                    }
                    (offset_bits / 8, size, align, (field_name, text))
                }
            };
            let eff = if pack > 0 { align.min(pack) } else { align };
            if !eff.is_power_of_two() || want > r.size || size > r.size - want {
                ok = false;
                break;
            }
            max_align = max_align.max(eff);
            if union {
                if want != 0 {
                    ok = false;
                    break;
                }
                cur = cur.max(size);
            } else {
                if cur > want || want % eff != 0 {
                    ok = false;
                    break;
                }
                // The first aligned offset at or after cur is less than eff
                // bytes away. Comparing gaps avoids overflowing a round-up.
                if want - cur >= eff {
                    append(out, core::format_args!("    __pad_{pad}: [::core::primitive::u8; {}],\n", want - cur));
                    pad += 1;
                    exact = false;
                }
                cur = want + size;
            }
            append(out, core::format_args!("    pub {}: {},\n", text.0.as_str(), text.1.as_str()));
            // A union's members are all at zero: nothing to assert.
            if field.bitfield == 0 && !union {
                append(asserts, core::format_args!(
                    "    ::core::assert!(::core::mem::offset_of!({}, {}) == {});\n",
                    name.as_str(),
                    text.0.as_str(),
                    want
                ));
            }
        }
        if ok {
            let natural_align = if pack > 0 { max_align.min(pack) } else { max_align };
            // More alignment than the fields give is `align(N)`, which `packed` cannot carry.
            if (align > natural_align && pack > 0) || align < natural_align {
                ok = false;
            }
            if ok && r.size - cur >= align {
                // A union's padding is one more member, the whole size.
                let len = if union { r.size } else { r.size - cur };
                append(out, core::format_args!("    __pad_{pad}: [::core::primitive::u8; {len}],\n"));
                exact = false;
            }
        }
        // Rust unions need a member, even when C only supplied alignment barriers.
        if !ok || (union && out.as_str().is_empty()) {
            out.clear();
            asserts.clear();
            accessors.clear();
            parts.push(Fail { cause: Unexpressed::LayoutNotReproduced, part: NONE });
            append(out, core::format_args!("    __bytes: [::core::primitive::u8; {}],\n", r.size));
            return Ok(Form::Bytes);
        }
        // Bitfield accessors.
        for (j, field) in fields.iter().enumerate() {
            if field.bitfield == 0 || field.name == NONE || field.width == 0 {
                continue;
            }
            let part = narrow(j).unwrap_or(NONE);
            // Both the getter and the read-modify-write setter read the storage
            // unit. Another union member may have left part of it uninitialized.
            if union {
                parts.push(Fail { cause: Unexpressed::Bitfield, part });
                continue;
            }
            let (u, unit) = storage(field.unit).ok_or(Fail { cause: Unexpressed::BitfieldWindow, part })?;
            let Some((prim, signed_prim, bits)) = unsigned_of(unit.size, unit.offset, r.pack) else {
                parts.push(Fail { cause: Unexpressed::BitfieldWindow, part });
                continue;
            };
            let width = u64::from(field.width);
            let start = u64::from(unit.offset) * 8;
            // DeclsView checked the field lies wholly inside this unit.
            let window = Fail { cause: Unexpressed::BitfieldWindow, part };
            let within = field.offset_bits.checked_sub(start).ok_or(window)?;
            let available = u64::from(bits).checked_sub(width).ok_or(window)?;
            let reverse = available.checked_sub(within).ok_or(window)?;
            let shift = if little { within } else { reverse };
            let mut ty = crate::scoped(String::new());
            if self.type_text(&mut ty, field.ty, true, false, 0).is_err() {
                parts.push(Fail { cause: Unexpressed::Bitfield, part });
                continue;
            }
            let target = self.ty(self.resolve(field.ty)?)?;
            let (scalar, conv) = match target.kind {
                tag::BOOL if width == 1 => (target, Conv2::Bool),
                tag::INT if width <= u64::from(target.a) * 8 => (target, Conv2::Int),
                tag::ENUM => {
                    let e = dependency(self.v.enums, at(target.a))?;
                    if e.underlying == NONE {
                        return Err(Fail { cause: Unexpressed::IncompleteByValue, part });
                    }
                    let under = self.ty(self.resolve(e.underlying)?)?;
                    if under.kind != tag::INT || width > u64::from(under.a) * 8 {
                        parts.push(Fail { cause: Unexpressed::Bitfield, part });
                        continue;
                    }
                    let conv = match dependency(&self.enum_name, at(target.a))? {
                        NONE => Conv2::Int,
                        name => Conv2::Newtype(name),
                    };
                    (under, conv)
                }
                _ => {
                    parts.push(Fail { cause: Unexpressed::Bitfield, part });
                    continue;
                }
            };
            let mut fname = crate::scoped(String::new());
            if ident(&mut fname, self.v.name(field.name)).is_err() {
                parts.push(Fail { cause: Unexpressed::ReservedName, part });
                continue;
            }
            let mask = if width >= u64::from(bits) { u128::MAX } else { (1u128 << width) - 1 };
            let mask_text = mask & (u128::MAX >> (128 - bits));
            let signed = scalar.flags & tag::SIGNED != 0;
            let bare = fname.as_str().trim_start_matches("r#");
            append(accessors, core::format_args!("    pub fn {}(&self) -> {} {{\n        ", fname.as_str(), ty.as_str()));
            if let Conv2::Newtype(name) = conv {
                // A typedef can name the return type but cannot construct it.
                ident(accessors, self.v.name(name))?;
                accessors.push_str("(");
            }
            let mut raw = crate::scoped(String::new());
            if signed {
                append(&mut raw, core::format_args!(
                    "(::core::primitive::{signed_prim}::from_ne_bytes(((self.__bitfield_{u} >> {shift}) << {available}).to_ne_bytes()) >> {available})"
                ));
            } else {
                append(&mut raw, core::format_args!("((self.__bitfield_{u} >> {shift}) & {mask_text:#x})"));
            }
            if matches!(conv, Conv2::Bool) {
                accessors.push_str(raw.as_str());
                accessors.push_str(" != 0");
            } else {
                bitfield_integer(accessors, raw.as_str(), unit.size, scalar.a, scalar_name(scalar)?.0);
            }
            if matches!(conv, Conv2::Newtype(_)) {
                accessors.push_str(")");
            }
            append(accessors, core::format_args!(
                "\n    }}\n    pub fn set_{bare}(&mut self, value: {}) {{\n        let v = ", ty.as_str()
            ));
            let input = match conv {
                Conv2::Newtype(_) => "value.0",
                Conv2::Bool | Conv2::Int => "value",
            };
            if matches!(conv, Conv2::Bool) {
                append(accessors, core::format_args!("::core::primitive::{prim}::from(value)"));
            } else {
                let mut storage = crate::scoped(String::new());
                let dest = if signed { signed_prim } else { prim };
                append(&mut storage, core::format_args!("::core::primitive::{dest}"));
                if signed {
                    append(accessors, core::format_args!("::core::primitive::{prim}::from_ne_bytes(("));
                }
                bitfield_integer(accessors, input, scalar.a, unit.size, storage.as_str());
                if signed {
                    accessors.push_str(").to_ne_bytes())");
                }
            }
            append(accessors, core::format_args!(
                " & {mask_text:#x};\n        self.__bitfield_{u} = (self.__bitfield_{u} & !({mask_text:#x} << {shift})) | (v << {shift});\n    }}\n"
            ));
        }
        contains_aligned |= align > max_align;
        Ok(Form::Fields { exact, contains_aligned })
    }

    fn render_record(&mut self, k: u32, out: &mut String, final_pass: bool) -> Result<Form, Fail> using alloc: Alloc<'_> {
        let r = dependency(self.v.records, at(k))?;
        let mut body = crate::scoped(String::new());
        let mut asserts = crate::scoped(String::new());
        let mut accessors = crate::scoped(String::new());
        let mut parts = crate::scoped(Vec::<Fail>::new());
        let form = self.record_body(k, &mut body, &mut asserts, &mut accessors, &mut parts)?;
        let mut name = crate::scoped(String::new());
        self.rec_ident(&mut name, k)?;
        let union = r.kind == RecordKind::Union.byte();
        match form {
            Form::Opaque => {
                append(out, core::format_args!(
                    "#[repr(C)]\npub struct {} {{\n    __opaque: [::core::primitive::u8; 0],\n    __marker: ::core::marker::PhantomData<(*mut ::core::primitive::u8, ::core::marker::PhantomPinned)>,\n}}\n",
                    name.as_str()
                ));
            }
            Form::Fields { .. } | Form::Bytes => {
                let (pack, align) = (u64::from(r.pack), u64::from(r.align));
                let natural = self.natural_align(k, form)?;
                out.push_str("#[repr(C");
                if pack > 0 && matches!(form, Form::Fields { .. }) {
                    append(out, core::format_args!(", packed({pack})"));
                } else if align > natural {
                    append(out, core::format_args!(", align({align})"));
                }
                out.push_str(")]\n#[derive(Clone, Copy)]\n");
                let keyword = if union && matches!(form, Form::Fields { .. }) { "union" } else { "struct" };
                append(out, core::format_args!("pub {keyword} {} {{\n", name.as_str()));
                out.push_str(body.as_str());
                out.push_str("}\n");
                if !accessors.as_str().is_empty() {
                    append(out, core::format_args!("impl {} {{\n", name.as_str()));
                    out.push_str(accessors.as_str());
                    out.push_str("}\n");
                }
                append(out, core::format_args!(
                    "const _: () = {{\n    ::core::assert!(::core::mem::size_of::<{0}>() == {1});\n    ::core::assert!(::core::mem::align_of::<{0}>() == {2});\n",
                    name.as_str(),
                    r.size,
                    r.align
                ));
                if matches!(form, Form::Fields { .. }) {
                    out.push_str(asserts.as_str());
                }
                out.push_str("};\n");
            }
        }
        if final_pass {
            for part in parts.iter() {
                self.header_finding(DeclKind::Record, r.name, r.ns, r.header, r.at, r.len, *part);
            }
        }
        Ok(form)
    }

    /// The alignment `repr(C)` alone gives record `k`'s rendered fields: the most of its
    /// fields' (packed: at most the pack); 1 for bytes.
    fn natural_align(&self, k: u32, form: Form) -> Result<u64, Fail> using alloc: Alloc<'_> {
        let r = dependency(self.v.records, at(k))?;
        if !matches!(form, Form::Fields { .. }) {
            return Ok(1);
        }
        let mut most = 1u64;
        for field in self.v.fields_of(&r) {
            let align = match field.bitfield {
                1 if field.width == 0 => continue,
                1 => {
                    let unit = dependency(self.v.units, at(field.unit))?;
                    match unsigned_of(unit.size, unit.offset, r.pack) {
                        Some(_) => u64::from(unit.size),
                        None => 1,
                    }
                }
                _ => {
                    let mut scratch = crate::scoped(String::new());
                    match self.type_text(&mut scratch, field.ty, true, false, 0) {
                        Ok(()) => self.layout(field.ty, 0).map_or(1, |l| l.1),
                        Err(_) => 1,
                    }
                }
            };
            most = most.max(align);
        }
        Ok(match r.pack {
            0 => most,
            p => most.min(u64::from(p)),
        })
    }

    // ------------------------------------------------------------------- the rest

    fn render_enum(&self, k: u32, out: &mut String) -> Result<(), Fail> using alloc: Alloc<'_> {
        let e = dependency(self.v.enums, at(k))?;
        let name = dependency(&self.enum_name, at(k))?;
        if e.underlying == NONE {
            // Declared with no underlying type known: only pointed at.
            if name == NONE {
                return Err(fail(Unexpressed::IncompleteByValue));
            }
            out.push_str("#[repr(C)]\npub struct ");
            ident(out, self.v.name(name))?;
            out.push_str(
                " {\n    __opaque: [::core::primitive::u8; 0],\n    __marker: ::core::marker::PhantomData<(*mut ::core::primitive::u8, ::core::marker::PhantomPinned)>,\n}\n",
            );
            return Ok(());
        }
        let under = self.ty(self.resolve(e.underlying)?)?;
        if under.kind != tag::INT {
            return Err(fail(Unexpressed::LayoutNotReproduced));
        }
        let mut under_text = crate::scoped(String::new());
        self.type_text(&mut under_text, e.underlying, true, false, 0)?;
        let consts = self.v.consts_of(&e);
        if name == NONE {
            for c in consts {
                if !self.request.selects(self.v.name(c.name)) {
                    continue;
                }
                out.push_str("pub const ");
                ident(out, self.v.name(c.name))?;
                append(out, core::format_args!(": {} = ", under_text.as_str()));
                int_literal(out, c.value, under);
                out.push_str(";\n");
            }
            return Ok(());
        }
        let mut n = crate::scoped(String::new());
        ident(&mut n, self.v.name(name))?;
        append(out, core::format_args!(
            "#[repr(transparent)]\n#[derive(Clone, Copy, PartialEq, Eq, Hash)]\npub struct {}(pub {});\n",
            n.as_str(),
            under_text.as_str()
        ));
        if !consts.is_empty() {
            append(out, core::format_args!("impl {} {{\n", n.as_str()));
            for c in consts {
                out.push_str("    pub const ");
                ident(out, self.v.name(c.name))?;
                append(out, core::format_args!(": {0} = {0}(", n.as_str()));
                int_literal(out, c.value, under);
                out.push_str(");\n");
            }
            out.push_str("}\n");
        }
        append(out, core::format_args!("const _: () = ::core::assert!(::core::mem::size_of::<{}>() == {});\n", n.as_str(), under.a));
        Ok(())
    }

    fn render_typedef(&self, k: u32, out: &mut String) -> Result<(), Fail> using alloc: Alloc<'_> {
        let t = dependency(self.v.typedefs, at(k))?;
        let target = self.resolve(t.ty)?;
        let mut text = crate::scoped(String::new());
        match self.ty(target)?.kind {
            tag::FUNCTION => return Err(fail(Unexpressed::FunctionTypedef)),
            tag::VOID => text.push_str("::core::ffi::c_void"),
            // An alias does not instantiate its target. Pointers to incomplete
            // tags remain valid, and type_text checks each actual value use.
            tag::RECORD | tag::ENUM => self.type_text(&mut text, t.ty, false, false, 0)?,
            _ => self.type_text(&mut text, t.ty, true, false, 0)?,
        }
        out.push_str("pub type ");
        ident(out, self.v.name(t.name))?;
        append(out, core::format_args!(" = {};\n", text.as_str()));
        Ok(())
    }

    fn symbol(&self, out: &mut String, name: u32, symbol: u32, literal: bool) using alloc: Alloc<'_> {
        if symbol != name || literal {
            let prefix = if literal { "\\u{1}" } else { "" };
            append(out, core::format_args!("    #[link_name = \"{prefix}{}\"]\n", self.v.name(symbol)));
        }
    }

    fn render_fn(&self, k: usize, out: &mut String) -> Result<Conv, Fail> using alloc: Alloc<'_> {
        let f = dependency(self.v.fns, k)?;
        let ty = self.ty(f.ty)?;
        if ty.kind == tag::UNEXPRESSIBLE {
            return Err(fail(Unexpressed::from_byte(ty.extra).unwrap_or(Unexpressed::NotAValue)));
        }
        if ty.flags & tag::PROTOTYPED == 0 {
            return Err(fail(Unexpressed::Unprototyped));
        }
        let conv = Conv::from_byte(ty.extra).ok_or_else(|| fail(Unexpressed::CallingConvention))?;
        abi_name(conv)?;
        let variadic = ty.flags & tag::VARIADIC != 0;
        if variadic && conv != Conv::C {
            return Err(fail(Unexpressed::VariadicConvention));
        }
        let attrs = FnAttrs(f.attrs);
        if attrs.has(FnAttrs::DEPRECATED) {
            out.push_str("    #[deprecated]\n");
        }
        match fn_is_local(&f) {
            // A body of the headers': its thunk in the import's unit (kept only with a unit).
            true => self.unit_symbol(out, f.name)?,
            false => self.symbol(out, f.name, f.symbol, attrs.has(FnAttrs::SYMBOL_LITERAL)),
        }
        out.push_str("    pub unsafe fn ");
        ident(out, self.v.name(f.name))?;
        out.push_str("(");
        let names = self.v.param_names(&f);
        for (j, param) in self.v.params_of(&ty).iter().enumerate() {
            if j > 0 {
                out.push_str(", ");
            }
            let mut pn = crate::scoped(String::new());
            match names.get(j).copied().unwrap_or(NONE) {
                NONE => pn.push_str("_"),
                n => {
                    if ident(&mut pn, self.v.name(n)).is_err() {
                        pn.clear();
                        pn.push_str("_");
                    }
                }
            }
            append(out, core::format_args!("{}: ", pn.as_str()));
            self.type_text(out, *param, true, true, 0).map_err(|e| Fail { cause: e.cause, part: narrow(j).unwrap_or(NONE) })?;
        }
        if variadic {
            out.push_str(if ty.c == 0 { "..." } else { ", ..." });
        }
        out.push_str(")");
        self.result(out, ty.a, attrs.has(FnAttrs::NORETURN), 0)?;
        out.push_str(";\n");
        Ok(conv)
    }

    fn render_var(&self, k: usize, out: &mut String) -> Result<(), Fail> using alloc: Alloc<'_> {
        let var = dependency(self.v.vars, k)?;
        let attrs = VarAttrs(var.attrs);
        if attrs.has(VarAttrs::THREAD_LOCAL) {
            return Err(fail(Unexpressed::ThreadLocal));
        }
        if var_is_local(&var) {
            // A header-local variable: its one instance is the unit's, reached by its address.
            self.unit_symbol(out, var.name)?;
            out.push_str("    pub safe fn ");
            ident(out, self.v.name(var.name))?;
            out.push_str(if self.is_const(var.ty)? { "() -> *const " } else { "() -> *mut " });
            self.type_text(out, var.ty, true, false, 0)?;
            out.push_str(";\n");
            return Ok(());
        }
        self.symbol(out, var.name, var.symbol, attrs.has(VarAttrs::SYMBOL_LITERAL));
        // An item of an `unsafe extern` block is unsafe unless marked `safe`; `static mut` takes
        // no marker.
        out.push_str(if self.is_const(var.ty)? { "    pub unsafe static " } else { "    pub static mut " });
        ident(out, self.v.name(var.name))?;
        out.push_str(": ");
        self.type_text(out, var.ty, true, false, 0)?;
        out.push_str(";\n");
        Ok(())
    }

    /// `#[link_name]` of the unit's symbol for `name` (the unit is there: a declaration bound
    /// to it is dropped without one).
    fn unit_symbol(&self, out: &mut String, name: u32) -> Result<(), Fail> using alloc: Alloc<'_> {
        let Some(unit) = self.unit else { return Err(fail(Unexpressed::InlineFunction)) };
        out.push_str("    #[link_name = \"");
        unit.symbol(self.v.name(name), out);
        out.push_str("\"]\n");
        Ok(())
    }

    /// An expression of the address of variable `k`, as `*const T` or `*mut T`: the static's
    /// raw address, or the unit's accessor for a header-local one.
    fn address_of(&self, out: &mut String, k: u32) -> Result<(), Fail> using alloc: Alloc<'_> {
        if dependency(&self.vars, at(k))? != Status::Keep {
            return Err(fail(Unexpressed::DependsOnDropped));
        }
        let var = dependency(self.v.vars, at(k))?;
        match var_is_local(&var) {
            true => {
                ident(out, self.v.name(var.name))?;
                out.push_str("()");
            }
            false => {
                out.push_str(if self.is_const(var.ty)? { "&raw const " } else { "&raw mut " });
                ident(out, self.v.name(var.name))?;
            }
        }
        Ok(())
    }

    /// A slot macro: entry `m.value` of the table `m.var`, as the macro's pointer type `m.ty`.
    fn render_slot(&self, m: &MacroRow, name: &str, out: &mut String) -> Result<(), Fail> using alloc: Alloc<'_> {
        let var = dependency(self.v.vars, at(m.var))?;
        let table_name = self.v.name(var.name);
        let table = self.ty(self.resolve(var.ty)?)?;
        let elem = match table.kind {
            tag::POINTER | tag::ARRAY => table.a,
            _ => return Err(fail(Unexpressed::MacroNotConstant)),
        };
        // An entry is a pointer (C's `void *` tables); the macro casts it.
        let cast_ty = self.ty(self.resolve(m.ty)?)?;
        let entry = self.ty(self.resolve(elem)?)?;
        if entry.kind != tag::POINTER || cast_ty.kind != tag::POINTER
            || (table.kind == tag::ARRAY && table.flags & tag::INCOMPLETE == 0 && m.value >= join(table.b, table.c))
            || m.value >= self.max_object_size() / u64::from(self.v.abi.pointer_size)
        {
            return Err(fail(Unexpressed::MacroNotConstant));
        }
        let mut load = crate::scoped(String::new());
        load.push_str("unsafe { (");
        self.address_of(&mut load, m.var)?;
        match table.kind {
            tag::POINTER => load.push_str(").read() }"),
            _ => {
                load.push_str(").cast::<");
                self.type_text(&mut load, elem, true, false, 0)?;
                load.push_str(">() }");
            }
        }
        let mut cast = crate::scoped(String::new());
        self.type_text(&mut cast, m.ty, true, false, 0)?;
        let pointee = self.resolve(cast_ty.a)?;
        let function = self.ty(pointee)?.kind == tag::FUNCTION;
        let index = m.value;
        let reads = if m.deref == 1 && !function {
            " The macro reads through the cast pointer (`*(T *)table[i]`): this is that pointer."
        } else {
            ""
        };
        append(out, core::format_args!(
            "/// `{name}`: entry {index} of the table `{table_name}`, as the header's macro reads it.{reads}\n///\n/// # Safety\n///\n/// `{table_name}` is null until the library's import call has filled it (numpy's\n/// `import_array()` is one), and only the header says entry {index} has this type.\n"
        ));
        // An array's address is live. A pointer table can still be uninitialized.
        let mut check = crate::scoped(String::new());
        if table.kind == tag::POINTER {
            let missing = if function {
                "::core::option::Option::None"
            } else if self.is_const(cast_ty.a)? {
                "::core::ptr::null()"
            } else {
                "::core::ptr::null_mut()"
            };
            append(&mut check, core::format_args!("    if table.is_null() {{ return {missing}; }}\n"));
        }
        let null_check = check.as_str();
        if !function && self.ty(self.resolve(entry.a)?)?.kind != tag::FUNCTION {
            let qualifier = match (self.is_const(entry.a)?, self.is_const(cast_ty.a)?) {
                (false, true) => ".cast_const()",
                (true, false) => ".cast_mut()",
                (false, false) | (true, true) => "",
            };
            append(out, core::format_args!(
                "#[inline]\npub unsafe fn {name}() -> {} {{\n    let table = {};\n{null_check}    unsafe {{ table.add({index}).read() }}{qualifier}.cast()\n}}\n",
                cast.as_str(),
                load.as_str()
            ));
            return Ok(());
        }
        let fty = self.ty(pointee)?;
        if function && fty.flags & tag::PROTOTYPED == 0 {
            return Err(fail(Unexpressed::Unprototyped));
        }
        if !function || fty.flags & tag::VARIADIC != 0 {
            // A Rust function cannot pass `...` on: the entry itself, a function pointer.
            append(out, core::format_args!(
                "#[inline]\npub unsafe fn {name}() -> {} {{\n    let table = {};\n{null_check}    unsafe {{ ::core::mem::transmute(table.add({index}).read()) }}\n}}\n",
                cast.as_str(),
                load.as_str()
            ));
            return Ok(());
        }
        let mut params = crate::scoped(String::new());
        let mut args = crate::scoped(String::new());
        for (j, param) in self.v.params_of(&fty).iter().enumerate() {
            if j > 0 {
                params.push_str(", ");
                args.push_str(", ");
            }
            append(&mut params, core::format_args!("a{j}: "));
            append(&mut args, core::format_args!("a{j}"));
            self.type_text(&mut params, *param, true, true, 0).map_err(|e| Fail { cause: e.cause, part: narrow(j).unwrap_or(NONE) })?;
        }
        let mut result = crate::scoped(String::new());
        if self.ty(self.resolve(fty.a)?)?.kind == tag::VOID {
            result.push_str("()");
        } else {
            self.type_text(&mut result, fty.a, true, true, 0)?;
        }
        append(out, core::format_args!(
            "#[inline]\npub unsafe fn {name}({}) -> ::core::option::Option<{}> {{\n    let table = {};\n{null_check}    let entry: {} = unsafe {{ ::core::mem::transmute(table.add({index}).read()) }};\n    let f = entry?;\n    ::core::option::Option::Some(unsafe {{ f({}) }})\n}}\n",
            params.as_str(),
            result.as_str(),
            load.as_str(),
            cast.as_str(),
            args.as_str()
        ));
        Ok(())
    }

    /// An integer constant's literal of type `k`: through typedefs, `_Bool` as `true`/`false`,
    /// an enum's as its newtype of the underlying integer (an anonymous one's as the integer).
    fn int_value(&self, out: &mut String, bits: u64, k: u32) -> Result<(), Fail> using alloc: Alloc<'_> {
        let row = self.ty(self.resolve(k)?)?;
        match row.kind {
            tag::BOOL => out.push_str(if bits != 0 { "true" } else { "false" }),
            tag::INT => int_literal(out, bits, row),
            tag::ENUM => {
                let under = match dependency(self.v.enums, at(row.a))?.underlying {
                    NONE => return Err(fail(Unexpressed::IncompleteByValue)),
                    u => self.ty(self.resolve(u)?)?,
                };
                if under.kind != tag::INT {
                    return Err(fail(Unexpressed::MacroNotConstant));
                }
                match dependency(&self.enum_name, at(row.a))? {
                    NONE => int_literal(out, bits, under),
                    name => {
                        ident(out, self.v.name(name))?;
                        out.push_str("(");
                        int_literal(out, bits, under);
                        out.push_str(")");
                    }
                }
            }
            _ => return Err(fail(Unexpressed::MacroNotConstant)),
        }
        Ok(())
    }

    fn render_macro(&self, m: &MacroRow, out: &mut String) -> Result<(), Fail> using alloc: Alloc<'_> {
        let ty = self.ty(self.resolve(m.ty)?)?;
        let mut name = crate::scoped(String::new());
        ident(&mut name, self.v.name(m.name))?;
        match m.kind {
            value::INT => {
                let mut text = crate::scoped(String::new());
                self.type_text(&mut text, m.ty, true, false, 0)?;
                let mut literal = crate::scoped(String::new());
                self.int_value(&mut literal, m.value, m.ty)?;
                append(out, core::format_args!("pub const {}: {} = {};\n", name.as_str(), text.as_str(), literal.as_str()));
            }
            value::SLOT => self.render_slot(m, name.as_str(), out)?,
            value::ADDRESS_OF => {
                let mut text = crate::scoped(String::new());
                self.type_text(&mut text, m.ty, true, false, 0)?;
                let mut address = crate::scoped(String::new());
                self.address_of(&mut address, m.var)?;
                let mutable = if self.is_const(m.ty)? { "const" } else { "mut" };
                append(out, core::format_args!(
                    "/// `{}`: the address of `{}`.\n#[inline]\npub fn {}() -> *{mutable} {} {{\n    {}\n}}\n",
                    name.as_str(),
                    self.v.name(dependency(self.v.vars, at(m.var))?.name),
                    name.as_str(),
                    text.as_str(),
                    address.as_str()
                ));
            }
            value::FLOAT => {
                if ty.kind != tag::FLOAT {
                    return Err(fail(Unexpressed::MacroNotConstant));
                }
                scalar_name(ty)?;
                let (prim, hex) = match ty.a {
                    4 => ("f32", m.value & 0xffff_ffff),
                    8 => ("f64", m.value),
                    _ => return Err(fail(Unexpressed::LongDouble)),
                };
                append(out, core::format_args!(
                    "pub const {}: ::core::primitive::{prim} = ::core::primitive::{prim}::from_bits({hex:#x});\n",
                    name.as_str()
                ));
            }
            _ => {
                let bytes = self.v.string_of(m);
                if bytes.contains(&0) {
                    return Err(fail(Unexpressed::StringWithNul));
                }
                append(out, core::format_args!("pub const {}: &::core::ffi::CStr = c\"", name.as_str()));
                for b in bytes {
                    match *b {
                        b'"' => out.push_str("\\\""),
                        b'\\' => out.push_str("\\\\"),
                        printable @ 0x20..=0x7e => out.push(char::from(printable)),
                        other => append(out, core::format_args!("\\x{other:02x}")),
                    }
                }
                out.push_str("\";\n");
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum Conv2 {
    Bool,
    Int,
    Newtype(u32),
}

/// Convert between integers of the same signedness. A narrower destination
/// takes the low bytes, independent of host and target byte order.
fn bitfield_integer(out: &mut String, expr: &str, from: u32, to: u32, dest: &str) using alloc: Alloc<'_> {
    match from.cmp(&to) {
        core::cmp::Ordering::Equal => out.push_str(expr),
        core::cmp::Ordering::Less => append(out, core::format_args!("{dest}::from({expr})")),
        core::cmp::Ordering::Greater => {
            let mut names = crate::scoped(String::new());
            for i in 0..to {
                append(&mut names, core::format_args!("b{i}, "));
            }
            let bytes = names.as_str();
            append(out, core::format_args!(
                "{{ let [{bytes}..] = {expr}.to_le_bytes(); {dest}::from_le_bytes([{bytes}]) }}"
            ));
        }
    }
}

/// The integer `bits` of type `ty` as a Rust literal: sign-extended for a signed type, masked
/// to the type's size otherwise.
fn int_literal(out: &mut String, bits: u64, ty: TypeRow) using alloc: Alloc<'_> {
    let size_bits = ty.a.min(8) * 8;
    if ty.flags & tag::SIGNED != 0 {
        let shift = 64 - size_bits;
        let value = i64::from_ne_bytes((bits << shift).to_ne_bytes()) >> shift;
        append(out, core::format_args!("{value}"));
    } else {
        let mask = if size_bits >= 64 { u64::MAX } else { (1u64 << size_bits) - 1 };
        append(out, core::format_args!("{}", bits & mask));
    }
}

/// Whether a declaration's first part is C++: a namespace, a method, an overload.
fn cpp_cause(ns: u32) -> Option<Unexpressed> {
    (ns != NONE).then_some(Unexpressed::CppNamespace)
}

/// Whether a function's code is the import's unit's (internal or inline linkage).
fn fn_is_local(f: &FnRow) -> bool {
    Linkage::from_byte(f.linkage).is_some_and(Linkage::is_local)
}

/// Whether a variable is header-local (internal linkage): the unit's.
fn var_is_local(v: &VarRow) -> bool {
    Linkage::from_byte(v.linkage).is_some_and(Linkage::is_local)
}

/// `t` as Rust text: its pointers, then a `core::ffi` scalar or the header's type of the name.
fn macro_type_text(out: &mut String, t: &MacroType<'_>) -> Result<(), Fail> using alloc: Alloc<'_> {
    if t.depth > crate::MOST_POINTERS || (t.depth == 0 && t.name == "c_void") {
        return Err(fail(Unexpressed::NotAValue));
    }
    for j in 0..t.depth {
        out.push_str(if t.muts & (1 << j) != 0 { "*mut " } else { "*const " });
    }
    match t.is_scalar() {
        true => {
            out.push_str("::core::ffi::");
            out.push_str(t.name);
            Ok(())
        }
        false => ident(out, t.name),
    }
}

/// Whether two functions are members of one overload set (the record sorts them together).
fn same_set(a: &FnRow, b: &FnRow) -> bool {
    a.ns == b.ns && a.name == b.name
}

type Names<'v> = Set<&'v str>;

/// Claims `name` in one Rust namespace: the first claim in the record's order keeps it.
fn name_status<'v>(names: &mut Names<'v>, name: &'v str) -> Status using alloc: Alloc<'_> {
    if unspellable(name) {
        return Status::Drop(Unexpressed::ReservedName);
    }
    if !names.insert(name) {
        return Status::Drop(Unexpressed::NameClash);
    }
    Status::Keep
}

/// The records, enums and typedefs reached from the selected declarations.
struct Reach<'v> {
    v: &'v DeclsView<'v>,
    records: Vec<bool>,
    enums: Vec<bool>,
    typedefs: Vec<bool>,
    work: Vec<u32>,
}

impl<'a> DropWith<Alloc<'a>> for Reach<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.records.drop_with(alloc);
        self.enums.drop_with(alloc);
        self.typedefs.drop_with(alloc);
        self.work.drop_with(alloc);
    }
}

impl<'v> Reach<'v> {
    fn new(v: &'v DeclsView<'v>) -> Reach<'v> {
        Reach {
            v,
            records: Vec::new(),
            enums: Vec::new(),
            typedefs: Vec::new(),
            work: Vec::new(),
        }
    }

    fn record(&mut self, k: u32) -> Result<(), RenderError> using alloc: Alloc<'_> {
        let seen = get_slot(&mut self.records, at(k), "reachable records")?;
        if !*seen {
            *seen = true;
            self.work.push(k);
        }
        Ok(())
    }

    fn enumeration(&mut self, k: usize) -> Result<(), RenderError> using alloc: Alloc<'_> {
        let seen = get_slot(&mut self.enums, k, "reachable enums")?;
        if !*seen {
            *seen = true;
            let under = get_row(self.v.enums, k, "enums")?.underlying;
            if under != NONE {
                // The first reference may already be at MOST_DEPTH. The view
                // separately bounded this declaration's integer typedef chain.
                self.ty(under, 0)?;
            }
        }
        Ok(())
    }

    /// Marks what type `k` names. The record's types refer only to earlier types (checked by
    /// open), so the walk ends; records are walked from the work list, once each.
    fn ty(&mut self, k: u32, depth: u32) -> Result<(), RenderError> using alloc: Alloc<'_> {
        if depth > MOST_DEPTH {
            return Err(RenderError::TooLarge);
        }
        let row = get_row(self.v.types, at(k), "types")?;
        match row.kind {
            tag::POINTER | tag::REFERENCE | tag::ARRAY | tag::VA_LIST => self.ty(row.a, depth + 1)?,
            tag::FUNCTION => {
                self.ty(row.a, depth + 1)?;
                for param in self.v.params_of(&row) {
                    self.ty(*param, depth + 1)?;
                }
            }
            tag::RECORD => self.record(row.a)?,
            tag::ENUM => self.enumeration(at(row.a))?,
            tag::TYPEDEF => {
                *get_slot(&mut self.typedefs, at(row.a), "reachable typedefs")? = true;
                self.ty(get_row(self.v.typedefs, at(row.a), "typedefs")?.ty, depth + 1)?;
            }
            _ => {}
        }
        Ok(())
    }

    fn drain(&mut self) -> Result<(), RenderError> using alloc: Alloc<'_> {
        while let Some(k) = self.work.pop() {
            let r = get_row(self.v.records, at(k), "records")?;
            for field in self.v.fields_of(&r) {
                self.ty(field.ty, 0)?;
            }
        }
        Ok(())
    }
}

/// A static assert per C scalar the record uses, that `core`'s type has the record's size and
/// alignment, plus pointer layout, byte order and `char`'s sign: a record for one target does not
/// compile for another.
fn scalar_asserts(r: &R<'_, '_>, out: &mut String) -> Result<(), RenderError> using alloc: Alloc<'_> {
    let mut seen = [None; 1 + IntKind::ALL.len() + FloatKind::ALL.len()];
    out.push_str("const _: () = {\n");
    for row in r.v.types.iter() {
        // Unrenderable scalars have no Rust spelling to assert.
        let Ok((name, index)) = scalar_name(*row) else { continue };
        let previous = get_slot(&mut seen, index, "scalar assertions")?;
        if *previous == Some((row.a, row.b)) {
            continue;
        }
        *previous = Some((row.a, row.b));
        append(out, core::format_args!(
            "    ::core::assert!(::core::mem::size_of::<{name}>() == {});\n    ::core::assert!(::core::mem::align_of::<{name}>() == {});\n",
            row.a,
            row.b
        ));
    }
    let abi = r.v.abi;
    append(out, core::format_args!(
        "    ::core::assert!(::core::mem::size_of::<*const ::core::primitive::u8>() == {});\n    ::core::assert!(::core::mem::align_of::<*const ::core::primitive::u8>() == {});\n    ::core::assert!(::core::cfg!(target_endian = \"little\") == {});\n    ::core::assert!((::core::ffi::c_char::MIN != 0) == {});\n}};\n",
        abi.pointer_size,
        abi.pointer_align,
        abi.little_endian == 1,
        abi.char_signed == 1
    ));
    Ok(())
}

fn get_row<T: Copy>(rows: &[T], index: usize, table: &'static str) -> Result<T, RenderError> {
    rows.get(index).copied().ok_or(RenderError::MissingRow { table, index })
}

fn get_slot<'s, T>(rows: &'s mut [T], index: usize, table: &'static str) -> Result<&'s mut T, RenderError> {
    rows.get_mut(index).ok_or(RenderError::MissingRow { table, index })
}

/// The Rust module of `record` for `request`, in `alloc`. `unit` is the import's own C unit
/// ([`UnitKey::of`]), which the functions the headers define, their header-local variables and
/// the request's `macro_fn`s are bound to; `None` renders without one (each such function and
/// variable a finding, a `macro_fn` refused). The key of what this returns is
/// [`crate::key::RenderKey::of`] of the same three.
pub fn render<'a>(
    record: &[u8],
    request: &Request<'_>,
    unit: Option<UnitKey>,
) -> Result<Rendered<'a>, RenderError> using alloc: Alloc<'a> {
    let v = DeclsView::open(record).map_err(RenderError::View)?;
    let mut r = crate::scoped(R {
        v,
        request,
        rec: Vec::new(),
        form: Vec::new(),
        rec_name: Vec::new(),
        first_anon: v.records.iter().take_while(|row| row.name != NONE).count(),
        enums: Vec::new(),
        enum_name: Vec::new(),
        typedefs: Vec::new(),
        alias: Vec::new(),
        fns: Vec::new(),
        vars: Vec::new(),
        macros: Vec::new(),
        findings: Vec::new(),
        unit,
    });
    r.rec.resize(v.records.len(), Status::Keep);
    // A forward reference to a complete record must not permanently drop a call
    // before its fields have been visited. Propagate inexact layouts to a fixed point.
    for row in v.records.iter() {
        r.form.push(if row.complete == 0 { Form::Opaque } else { Form::Fields { exact: true, contains_aligned: false } });
    }
    r.enums.resize(v.enums.len(), Status::Keep);
    r.typedefs.resize(v.typedefs.len(), Status::Keep);
    r.fns.resize(v.fns.len(), Status::Keep);
    r.vars.resize(v.vars.len(), Status::Keep);
    r.macros.resize(v.macros.len(), Status::Keep);
    // Names: a record's or enum's own, else the first typedef that names it directly.
    for row in v.records.iter() {
        r.rec_name.push(row.name);
    }
    for row in v.enums.iter() {
        r.enum_name.push(row.name);
    }
    for t in v.typedefs.iter() {
        let target = get_row(v.types, at(t.ty), "types")?;
        let direct = target.quals == 0;
        let mut alias = false;
        match target.kind {
            tag::RECORD if direct => {
                let name = get_slot(&mut r.rec_name, at(target.a), "rec_name")?;
                if *name == NONE {
                    *name = t.name;
                }
                alias = *name == t.name;
            }
            tag::ENUM if direct => {
                let name = get_slot(&mut r.enum_name, at(target.a), "enum_name")?;
                if *name == NONE {
                    *name = t.name;
                }
                alias = *name == t.name;
            }
            _ => {}
        }
        r.alias.push(alias);
    }

    // Local causes: C++ parts, attributes, overloads.
    for (k, row) in v.records.iter().enumerate() {
        let cause = cpp_cause(row.ns)
            .or((row.bases_len > 0).then_some(Unexpressed::CppBases))
            .or((row.relocation != Relocation::TriviallyCopyable.byte()).then_some(Unexpressed::CppRelocation));
        if let Some(cause) = cause {
            *get_slot(&mut r.rec, k, "rec")? = Status::Drop(cause);
        }
    }
    for (k, row) in v.enums.iter().enumerate() {
        if let Some(cause) = cpp_cause(row.ns) {
            *get_slot(&mut r.enums, k, "enums")? = Status::Drop(cause);
        }
    }
    for (k, row) in v.typedefs.iter().enumerate() {
        if let Some(cause) = cpp_cause(row.ns) {
            *get_slot(&mut r.typedefs, k, "typedefs")? = Status::Drop(cause);
        }
    }
    for (k, row) in v.fns.iter().enumerate() {
        let attrs = FnAttrs(row.attrs);
        let overloaded = k.checked_sub(1).and_then(|i| v.fns.get(i)).is_some_and(|n| same_set(n, row))
            || v.fns.get(k + 1).is_some_and(|n| same_set(n, row));
        let cause = cpp_cause(row.ns)
            .or((row.method != MethodKind::Free.byte()).then_some(Unexpressed::CppMethod))
            .or(overloaded.then_some(Unexpressed::CppOverloads))
            .or(attrs.has(FnAttrs::MAY_THROW).then_some(Unexpressed::CppMayThrow))
            .or(attrs.has(FnAttrs::RETURNS_TWICE).then_some(Unexpressed::ReturnsTwice));
        // A function of internal or inline linkage renders only as its body's thunk: with a
        // body in the headers, bodies asked for, a unit to hold them, and no `...` to pass on.
        let fn_ty = get_row(v.types, at(row.ty), "types")?;
        let thunk = row.body == 1
            && request.inline_bodies
            && unit.is_some()
            && !(fn_ty.kind == tag::FUNCTION && fn_ty.flags & tag::VARIADIC != 0);
        let cause = cause.or((fn_is_local(row) && !thunk).then_some(Unexpressed::InlineFunction));
        if let Some(cause) = cause {
            *get_slot(&mut r.fns, k, "fns")? = Status::Drop(cause);
        }
    }
    for (k, row) in v.vars.iter().enumerate() {
        let cause = cpp_cause(row.ns).or((var_is_local(row) && unit.is_none()).then_some(Unexpressed::HeaderVariable));
        if let Some(cause) = cause {
            *get_slot(&mut r.vars, k, "vars")? = Status::Drop(cause);
        }
    }

    // Selection: functions, data and constants by the patterns; a type when it is selected
    // itself or reached from a kept declaration.
    let selects = |name: u32| name != NONE && request.selects(v.name(name));
    for (k, row) in v.fns.iter().enumerate() {
        if get_row(&r.fns, k, "fns")? == Status::Keep && !selects(row.name) {
            *get_slot(&mut r.fns, k, "fns")? = Status::Drop(Unexpressed::NotSelected);
        }
    }
    for (k, row) in v.vars.iter().enumerate() {
        if get_row(&r.vars, k, "vars")? == Status::Keep && !selects(row.name) {
            *get_slot(&mut r.vars, k, "vars")? = Status::Drop(Unexpressed::NotSelected);
        }
    }
    for (k, row) in v.macros.iter().enumerate() {
        if !selects(row.name) {
            *get_slot(&mut r.macros, k, "macros")? = Status::Drop(Unexpressed::NotSelected);
        }
    }
    // A selected macro that names a variable keeps it: `allow "Py_None";` keeps
    // `_Py_NoneStruct`, as a selected function keeps the types it names.
    for (k, row) in v.macros.iter().enumerate() {
        if get_row(&r.macros, k, "macros")? == Status::Keep && row.var != NONE {
            let status = get_slot(&mut r.vars, at(row.var), "vars")?;
            if *status == Status::Drop(Unexpressed::NotSelected) {
                *status = Status::Keep;
            }
        }
    }
    // Every `macro_fn` is asked for by name: refused unless the headers have the function-like
    // macro, and no function of its name (which would be its meaning, and renders).
    let mut fn_names = crate::scoped(Names::new());
    for row in v.fns.iter() {
        if row.ns == NONE {
            fn_names.insert(v.name(row.name));
        }
    }
    for (j, f) in request.macro_fns.iter().enumerate() {
        let index = narrow(j).ok_or(RenderError::TooLarge)?;
        let refuse = |fault: MacroFnFault| RenderError::MacroFn { index, fault };
        if unit.is_none() {
            return Err(refuse(MacroFnFault::NoUnit));
        }
        if fn_names.contains(&f.name) {
            return Err(refuse(MacroFnFault::IsAFunction));
        }
        let row = v.unexpressed.iter().find(|u| u.kind == DeclKind::Macro.byte() && u.ns == NONE && v.name(u.name) == f.name);
        match row.and_then(|u| Unexpressed::from_byte(u.cause)) {
            None => return Err(refuse(MacroFnFault::NoSuchMacro)),
            Some(Unexpressed::FunctionLikeMacro) => {}
            Some(cause) => return Err(refuse(MacroFnFault::NotAFunction(cause))),
        }
    }
    let mut reach = crate::scoped(Reach::new(&v));
    reach.records.resize(v.records.len(), false);
    reach.enums.resize(v.enums.len(), false);
    reach.typedefs.resize(v.typedefs.len(), false);
    // The header's types a `macro_fn` names are reached as a function's are.
    for (j, f) in request.macro_fns.iter().enumerate() {
        let params = request.params_of(f).ok_or(RenderError::MacroFn {
            index: narrow(j).ok_or(RenderError::TooLarge)?, fault: MacroFnFault::InvalidParameters,
        })?;
        let named = params.iter().map(|p| p.ty).chain(f.result);
        for t in named.filter(|t| !t.is_scalar()) {
            for (k, row) in v.typedefs.iter().enumerate() {
                if v.name(row.name) == t.name {
                    reach.ty(row.ty, 0)?;
                    *get_slot(&mut reach.typedefs, k, "reachable typedefs")? = true;
                }
            }
            for (k, &name) in r.rec_name.iter().enumerate() {
                if name != NONE && v.name(name) == t.name {
                    reach.record(narrow(k).ok_or(RenderError::TooLarge)?)?;
                }
            }
            for (k, &name) in r.enum_name.iter().enumerate() {
                if name != NONE && v.name(name) == t.name {
                    reach.enumeration(k)?;
                }
            }
        }
    }
    // An anonymous record with no typedef naming it is a member, reached from its parent.
    for k in 0..v.records.len() {
        if selects(get_row(&r.rec_name, k, "rec_name")?) {
            reach.record(narrow(k).ok_or(RenderError::TooLarge)?)?;
        }
    }
    for (k, row) in v.enums.iter().enumerate() {
        let name = get_row(&r.enum_name, k, "enum_name")?;
        let anonymous_selected = name == NONE && v.consts_of(row).iter().any(|c| selects(c.name));
        if selects(name) || anonymous_selected {
            reach.enumeration(k)?;
        }
    }
    for (k, row) in v.typedefs.iter().enumerate() {
        if selects(row.name) {
            reach.ty(row.ty, 0)?;
            *get_slot(&mut reach.typedefs, k, "reachable typedefs")? = true;
        }
    }
    for (k, row) in v.fns.iter().enumerate() {
        if get_row(&r.fns, k, "fns")? == Status::Keep {
            reach.ty(row.ty, 0)?;
        }
    }
    for (k, row) in v.vars.iter().enumerate() {
        if get_row(&r.vars, k, "vars")? == Status::Keep {
            reach.ty(row.ty, 0)?;
        }
    }
    for (k, row) in v.macros.iter().enumerate() {
        if get_row(&r.macros, k, "macros")? == Status::Keep {
            reach.ty(row.ty, 0)?;
        }
    }
    reach.drain()?;
    for k in 0..v.records.len() {
        if !get_row(&reach.records, k, "reachable records")? && get_row(&r.rec, k, "rec")? == Status::Keep {
            *get_slot(&mut r.rec, k, "rec")? = Status::Drop(Unexpressed::NotSelected);
        }
    }
    for k in 0..v.enums.len() {
        if !get_row(&reach.enums, k, "reachable enums")? && get_row(&r.enums, k, "enums")? == Status::Keep {
            *get_slot(&mut r.enums, k, "enums")? = Status::Drop(Unexpressed::NotSelected);
        }
    }
    for k in 0..v.typedefs.len() {
        if !get_row(&reach.typedefs, k, "reachable typedefs")? && get_row(&r.typedefs, k, "typedefs")? == Status::Keep {
            *get_slot(&mut r.typedefs, k, "typedefs")? = Status::Drop(Unexpressed::NotSelected);
        }
    }

    // Names: one Rust name per namespace (types; values, where an enum's newtype is too).
    let mut types = crate::scoped(Names::new());
    let mut values = crate::scoped(Names::new());
    for k in 0..v.records.len() {
        if get_row(&r.rec, k, "rec")? != Status::Keep || get_row(&r.rec_name, k, "rec_name")? == NONE {
            continue;
        }
        let name = v.name(get_row(&r.rec_name, k, "rec_name")?);
        *get_slot(&mut r.rec, k, "rec")? = name_status(&mut types, name);
    }
    for (k, row) in v.enums.iter().enumerate() {
        if get_row(&r.enums, k, "enums")? != Status::Keep {
            continue;
        }
        match get_row(&r.enum_name, k, "enum_name")? {
            NONE => {
                for c in v.consts_of(row) {
                    if selects(c.name) && name_status(&mut values, v.name(c.name)) != Status::Keep {
                        *get_slot(&mut r.enums, k, "enums")? = Status::Drop(Unexpressed::NameClash);
                    }
                }
            }
            name => {
                let text = v.name(name);
                let status = name_status(&mut types, text);
                *get_slot(&mut r.enums, k, "enums")? = match status {
                    Status::Keep => name_status(&mut values, text),
                    Status::Drop(cause) => Status::Drop(cause),
                };
            }
        }
    }
    for (k, row) in v.typedefs.iter().enumerate() {
        if get_row(&r.typedefs, k, "typedefs")? != Status::Keep || get_row(&r.alias, k, "alias")? {
            continue;
        }
        *get_slot(&mut r.typedefs, k, "typedefs")? = name_status(&mut types, v.name(row.name));
    }
    for (k, row) in v.fns.iter().enumerate() {
        let status = get_slot(&mut r.fns, k, "fns")?;
        if *status == Status::Keep {
            *status = name_status(&mut values, v.name(row.name));
        }
    }
    for (k, row) in v.vars.iter().enumerate() {
        let status = get_slot(&mut r.vars, k, "vars")?;
        if *status == Status::Keep {
            *status = name_status(&mut values, v.name(row.name));
        }
    }
    for (k, row) in v.macros.iter().enumerate() {
        let status = get_slot(&mut r.macros, k, "macros")?;
        if *status == Status::Keep {
            *status = name_status(&mut values, v.name(row.name));
        }
    }
    for (j, f) in request.macro_fns.iter().enumerate() {
        if name_status(&mut values, f.name) != Status::Keep {
            let index = narrow(j).ok_or(RenderError::TooLarge)?;
            return Err(RenderError::MacroFn { index, fault: MacroFnFault::NameClash });
        }
    }

    // Until nothing more drops: render each kept declaration into scratch; one that fails drops
    // with its cause, and those that use it drop in a later round.
    let total = [v.records.len(), v.enums.len(), v.typedefs.len(), v.fns.len(), v.vars.len(), v.macros.len()]
        .into_iter()
        .try_fold(0usize, usize::checked_add)
        .ok_or(RenderError::TooLarge)?;
    // A record can lose exactness, inherit explicit alignment and become
    // byte storage before a dependency drops. Require a stable final pass.
    let rounds = v.records.len().checked_mul(3).and_then(|extra| total.checked_add(extra))
        .ok_or(RenderError::TooLarge)?;
    for round in 0..=rounds {
        let mut changed = false;
        for k in 0..v.records.len() {
            if get_row(&r.rec, k, "rec")? != Status::Keep {
                continue;
            }
            let mut scratch = crate::scoped(String::new());
            let id = narrow(k).ok_or(RenderError::TooLarge)?;
            match r.render_record(id, &mut scratch, false) {
                Ok(form) => {
                    if get_row(&r.form, k, "form")? != form {
                        *get_slot(&mut r.form, k, "form")? = form;
                        changed = true;
                    }
                }
                Err(f) => {
                    *get_slot(&mut r.rec, k, "rec")? = Status::Drop(f.cause);
                    changed = true;
                }
            }
        }
        for k in 0..v.enums.len() {
            if get_row(&r.enums, k, "enums")? != Status::Keep {
                continue;
            }
            let mut scratch = crate::scoped(String::new());
            if let Err(f) = r.render_enum(narrow(k).ok_or(RenderError::TooLarge)?, &mut scratch) {
                *get_slot(&mut r.enums, k, "enums")? = Status::Drop(f.cause);
                changed = true;
            }
        }
        for k in 0..v.typedefs.len() {
            if get_row(&r.typedefs, k, "typedefs")? != Status::Keep || get_row(&r.alias, k, "alias")? {
                continue;
            }
            let mut scratch = crate::scoped(String::new());
            if let Err(f) = r.render_typedef(narrow(k).ok_or(RenderError::TooLarge)?, &mut scratch) {
                *get_slot(&mut r.typedefs, k, "typedefs")? = Status::Drop(f.cause);
                changed = true;
            }
        }
        for k in 0..v.fns.len() {
            if get_row(&r.fns, k, "fns")? != Status::Keep {
                continue;
            }
            let mut scratch = crate::scoped(String::new());
            if let Err(f) = r.render_fn(k, &mut scratch) {
                *get_slot(&mut r.fns, k, "fns")? = Status::Drop(f.cause);
                changed = true;
            }
        }
        for k in 0..v.vars.len() {
            if get_row(&r.vars, k, "vars")? != Status::Keep {
                continue;
            }
            let mut scratch = crate::scoped(String::new());
            if let Err(f) = r.render_var(k, &mut scratch) {
                *get_slot(&mut r.vars, k, "vars")? = Status::Drop(f.cause);
                changed = true;
            }
        }
        for (k, row) in v.macros.iter().enumerate() {
            if get_row(&r.macros, k, "macros")? != Status::Keep {
                continue;
            }
            let mut scratch = crate::scoped(String::new());
            if let Err(f) = r.render_macro(row, &mut scratch) {
                *get_slot(&mut r.macros, k, "macros")? = Status::Drop(f.cause);
                changed = true;
            }
        }
        if !changed {
            break;
        }
        if round == rounds {
            return Err(RenderError::TooLarge);
        }
    }

    // Each `macro_fn`'s signature, now that what renders is settled.
    let mut wrappers = crate::scoped(String::new());
    for (j, f) in request.macro_fns.iter().enumerate() {
        let index = narrow(j).ok_or(RenderError::TooLarge)?;
        let unknown = |part: u32| RenderError::MacroFn { index, fault: MacroFnFault::UnknownType { part } };
        let params = request.params_of(f).ok_or(RenderError::MacroFn { index, fault: MacroFnFault::InvalidParameters })?;
        let typed = params.iter().map(|p| p.ty).chain(f.result).enumerate();
        for (part, t) in typed {
            let part = match part < params.len() {
                true => narrow(part).ok_or(RenderError::TooLarge)?,
                false => NONE,
            };
            if !t.is_scalar() && !r.renders_type(t.name, t.depth == 0) {
                return Err(unknown(part));
            }
        }
        let spelling = |part: u32, error: Fail| RenderError::MacroFn {
            index,
            fault: MacroFnFault::InvalidSpelling { part, cause: error.cause },
        };
        let text = |out: &mut String, t: &MacroType<'_>, part: u32| {
            macro_type_text(out, t).map_err(|error| spelling(part, error))
        };
        let symbol = unit.ok_or(RenderError::MacroFn { index, fault: MacroFnFault::NoUnit })?;
        wrappers.push_str("    #[link_name = \"");
        symbol.symbol(f.name, &mut wrappers);
        wrappers.push_str("\"]\n    pub unsafe fn ");
        ident(&mut wrappers, f.name).map_err(|error| spelling(NONE, error))?;
        wrappers.push_str("(");
        for (k, p) in params.iter().enumerate() {
            if k > 0 {
                wrappers.push_str(", ");
            }
            let part = narrow(k).ok_or(RenderError::TooLarge)?;
            if ident(&mut wrappers, p.name).is_err() {
                wrappers.push_str("_");
            }
            wrappers.push_str(": ");
            text(&mut wrappers, &p.ty, part)?;
        }
        wrappers.push_str(")");
        if let Some(t) = &f.result {
            wrappers.push_str(" -> ");
            text(&mut wrappers, t, NONE)?;
        }
        wrappers.push_str(";\n");
    }

    // The front end's own findings, then each dropped declaration's, in the record's order. A
    // macro row of a name a function has is no finding: the function is the macro's meaning
    // (cpython object.h:234-235, `Py_Is` both); nor is one a `macro_fn` rendered.
    for (k, row) in v.unexpressed.iter().enumerate() {
        if row.kind == DeclKind::Macro.byte() && row.ns == NONE {
            let text = v.name(row.name);
            if fn_names.contains(&text) || request.macro_fns.iter().any(|f| f.name == text) {
                continue;
            }
        }
        let invalid = |what: &'static str| RenderError::View(ViewError::Invalid {
            table: crate::view::Table::Unexpressed,
            row: narrow(k).unwrap_or(NONE),
            what,
        });
        r.findings.push(Finding {
            kind: DeclKind::from_byte(row.kind).ok_or_else(|| invalid("invalid declaration kind"))?,
            name: row.name,
            ns: row.ns,
            cause: Unexpressed::from_byte(row.cause).ok_or_else(|| invalid("invalid finding cause"))?,
            header: row.header,
            at: row.at,
            len: row.len,
            part: NONE,
        });
    }
    let dropped = |s: Status| match s {
        Status::Keep => None,
        Status::Drop(cause) => Some(Fail { cause, part: NONE }),
    };
    for (k, row) in v.records.iter().enumerate() {
        if let Some(f) = dropped(get_row(&r.rec, k, "rec")?) {
            // An anonymous record by the typedef that names it, when one does.
            let name = get_row(&r.rec_name, k, "rec_name")?;
            r.header_finding(DeclKind::Record, name, row.ns, row.header, row.at, row.len, f);
        }
    }
    for (k, row) in v.enums.iter().enumerate() {
        if let Some(f) = dropped(get_row(&r.enums, k, "enums")?) {
            r.header_finding(DeclKind::Enum, row.name, row.ns, row.header, row.at, row.len, f);
        }
    }
    for (k, row) in v.typedefs.iter().enumerate() {
        // A typedef repeating its record's or enum's name is that type: its finding is theirs.
        if get_row(&r.alias, k, "alias")? {
            continue;
        }
        if let Some(f) = dropped(get_row(&r.typedefs, k, "typedefs")?) {
            r.header_finding(DeclKind::Typedef, row.name, row.ns, row.header, row.at, row.len, f);
        }
    }
    for (k, row) in v.fns.iter().enumerate() {
        if let Some(f) = dropped(get_row(&r.fns, k, "fns")?) {
            r.header_finding(DeclKind::Function, row.name, row.ns, row.header, row.at, row.len, f);
        }
    }
    for (k, row) in v.vars.iter().enumerate() {
        if let Some(f) = dropped(get_row(&r.vars, k, "vars")?) {
            r.header_finding(DeclKind::Variable, row.name, row.ns, row.header, row.at, row.len, f);
        }
    }
    for (k, row) in v.macros.iter().enumerate() {
        if let Some(f) = dropped(get_row(&r.macros, k, "macros")?) {
            r.header_finding(DeclKind::Macro, row.name, NONE, row.header, row.at, row.len, f);
        }
    }

    // The module.
    let mut out = crate::scoped(String::new());
    out.push_str("pub mod ");
    out.push_str(request.module);
    out.push_str(" {\n");
    scalar_asserts(&r, &mut out)?;
    // Each kept declaration rendered at the fixed point, so none fails here; one that does is a
    // bug of this module and stops the rendering naming the declaration (rule 3), never an item
    // quietly absent. Each renders into scratch first, so a failure leaves no half item.
    for k in 0..v.records.len() {
        if get_row(&r.rec, k, "rec")? == Status::Keep {
            let id = narrow(k).ok_or(RenderError::TooLarge)?;
            r.render_record(id, &mut out, true).map_err(|f| unsettled(DeclKind::Record, id, f))?;
        }
    }
    for k in 0..v.enums.len() {
        if get_row(&r.enums, k, "enums")? == Status::Keep {
            let id = narrow(k).ok_or(RenderError::TooLarge)?;
            r.render_enum(id, &mut out).map_err(|f| unsettled(DeclKind::Enum, id, f))?;
        }
    }
    for k in 0..v.typedefs.len() {
        if get_row(&r.typedefs, k, "typedefs")? == Status::Keep && !get_row(&r.alias, k, "alias")? {
            let id = narrow(k).ok_or(RenderError::TooLarge)?;
            r.render_typedef(id, &mut out).map_err(|f| unsettled(DeclKind::Typedef, id, f))?;
        }
    }
    // Per convention, the library's block (with `link`) and the unit's (without: its symbols are
    // the import's own).
    for conv in Conv::ALL {
        let mut block = crate::scoped(String::new());
        let mut local = crate::scoped(String::new());
        for (k, f) in v.fns.iter().enumerate() {
            if get_row(&r.fns, k, "fns")? == Status::Keep
                && Conv::from_byte(get_row(v.types, at(f.ty), "types")?.extra) == Some(*conv) {
                let id = narrow(k).ok_or(RenderError::TooLarge)?;
                let into = if fn_is_local(f) { &mut local } else { &mut block };
                r.render_fn(k, into).map_err(|e| unsettled(DeclKind::Function, id, e))?;
            }
        }
        if *conv == Conv::C {
            for (k, row) in v.vars.iter().enumerate() {
                if get_row(&r.vars, k, "vars")? == Status::Keep {
                    let id = narrow(k).ok_or(RenderError::TooLarge)?;
                    let into = if var_is_local(row) { &mut local } else { &mut block };
                    r.render_var(k, into).map_err(|e| unsettled(DeclKind::Variable, id, e))?;
                }
            }
            local.push_str(wrappers.as_str());
        }
        for (text, link) in [(&block, request.link), (&local, None)] {
            if text.as_str().is_empty() {
                continue;
            }
            // A function of a convention with no Rust spelling dropped at the fixed point, so a
            // block that is not empty has one.
            let abi = abi_name(*conv).map_err(|e| RenderError::Unsettled { kind: DeclKind::Function, row: NONE, cause: e.cause })?;
            if let Some(link) = link {
                append(&mut out, core::format_args!("#[link(name = \"{link}\")]\n"));
            }
            append(&mut out, core::format_args!("unsafe extern \"{abi}\" {{\n"));
            out.push_str(text.as_str());
            out.push_str("}\n");
        }
    }
    for (k, m) in v.macros.iter().enumerate() {
        if get_row(&r.macros, k, "macros")? == Status::Keep {
            let id = narrow(k).ok_or(RenderError::TooLarge)?;
            r.render_macro(m, &mut out).map_err(|e| unsettled(DeclKind::Macro, id, e))?;
        }
    }
    out.push_str("}\n");
    Ok(Rendered {
        alloc,
        rust: LinearGuard::dismiss(out),
        findings: replace_linear(&mut r.findings, Vec::new()),
    })
}

fn unsettled(kind: DeclKind, row: u32, f: Fail) -> RenderError {
    RenderError::Unsettled { kind, row, cause: f.cause }
}
