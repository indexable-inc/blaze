//! Component schema versions and migrations (den:docs/hot-reload.md, "Migrations").
//!
//! Every `Layout` type records a [`Golden`] (its version, size, alignment, fields) in a registry; `layouts.lock` is the
//! committed copy and the derive checks it at compile time. When a layout changes, the component's version is bumped and a
//! [`Migration`] for that step is registered in [`MIGRATIONS`]. Converting a value is then:
//!
//! 1. [`convert`]: field by field from the old recipe to the new one. A field present in both (or renamed with
//!    `#[den(renamed_from = "old")]`) is moved (same type) or widened (number to a wider or float number); a field only the new
//!    type has keeps its `Default`; a field only the old type had is dropped and reported. A type that cannot be converted
//!    (a string that became a number) is a [`Problem`], never a panic.
//! 2. the registered step for the version change, if any, which sees the old value by field name and may set the new one.
//!
//! [`convert_all`] converts every instance first and returns them only if all succeeded, so a caller commits all or none.
//! [`convert_json`] is the same for values read as JSON (scene data, saved state), over [`blaze_data::Value`].
//!
//! A core over the recipes: every function that keeps text takes `alloc` and returns it in that allocator; nothing is read
//! but its arguments and the two per-image registries.
use crate::string::TextOutput;
use blaze_data::Value;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap, replace_linear};
use blaze_text::{Put, Show, Shown, Writes};
use core::{any::Any, fmt};
use hyperion_layout::layout::{Field, Prim, Recipe};

/// One field (or enum constant, or choice variant) of a type's golden. `at` is the offset, or the constant's value.
pub struct GoldenField {
    pub name: &'static str,
    pub ty: &'static str,
    pub at: i64,
}

/// A layout type's recorded shape, submitted by the derive (the source of `layouts.lock`).
pub struct Golden {
    /// `crate::Name`.
    pub key: &'static str,
    pub krate: &'static str,
    pub name: &'static str,
    pub version: u32,
    pub kind: &'static str,
    pub size: usize,
    pub align: usize,
    pub fields: &'static [GoldenField],
    /// `(new field, old field)` from `#[den(renamed_from = "old")]`.
    pub renames: &'static [(&'static str, &'static str)],
}

#[doc(hidden)]
pub static GOLDENS: blaze_registry::Registry<Golden> = blaze_registry::Registry::new();

/// Every layout type compiled into this image.
pub fn goldens() -> impl Iterator<Item = &'static Golden> {
    GOLDENS.records()
}

/// `a` and `b` name the same crate, `-` and `_` alike (a package name and its crate name).
fn same_crate(a: &str, b: &str) -> bool {
    let norm = |c: u8| if c == b'-' { b'_' } else { c };
    a.len() == b.len() && a.bytes().zip(b.bytes()).all(|(x, y)| norm(x) == norm(y))
}

/// The golden of the type named `name` (the world name, the type's name) in api crate `krate`, if there is exactly that one.
#[must_use]
pub fn golden_of(krate: &str, name: &str) -> Option<&'static Golden> {
    goldens().find(|g| g.name == name && same_crate(g.krate, krate))
}

/// Why a hand-written step refused, naming the field.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum StepError {
    /// The new type has no field of that name.
    NoField { field: &'static str },
    /// The value set is not the field's size.
    Size { field: &'static str, field_bytes: usize, value_bytes: usize },
    /// The field and value must have the same numeric or boolean primitive type.
    Type { field: &'static str },
    /// The new buffer does not contain the full field.
    Short { field: &'static str },
    /// The old value the step needs is not there (`old.get(..).ok_or(StepError::Missing { field: ".." })?`).
    Missing { field: &'static str },
}

impl Show for StepError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            StepError::NoField { field } => out.str("the new type has no field ").str(field),
            StepError::Type { field } => out.str("expected a matching scalar for field ").str(field),
            StepError::Short { field } => out.str("new buffer too short for field ").str(field),
            StepError::Size { field, field_bytes, value_bytes } => {
                out.str("field ").str(field).str(" is ").int(field_bytes).str(" bytes, not ").int(value_bytes)
            }
            StepError::Missing { field } => out.str("the old value has no field ").str(field),
        };
    }
}

/// A hand-written conversion for one version step of a component, run after the automatic field mapping.
///
/// ```ignore
/// use harness_native_flecs::migrate::{Migration, StepError};
/// harness_native_flecs::__private::register! { harness_native_flecs::migrate::MIGRATIONS, Migration,
///     Migration {
///         component: "Flex", krate: env!("CARGO_PKG_NAME"), from: 1, to: 2,
///         step: |old, new| {
///             let spacing = old.get::<f32>("spacing").ok_or(StepError::Missing { field: "spacing" })?;
///             new.set("gap", spacing * 2.0)
///         },
///     }
/// }
/// ```
pub struct Migration {
    /// The component's type name.
    pub component: &'static str,
    /// The api crate (`CARGO_PKG_NAME`) that owns it.
    pub krate: &'static str,
    pub from: u32,
    pub to: u32,
    pub step: fn(&OldValue<'_>, &mut NewValue<'_>) -> Result<(), StepError>,
}

pub static MIGRATIONS: blaze_registry::Registry<Migration> = blaze_registry::Registry::new();

/// The registered steps of `component`, lowest `from` first (registration order among equal ones), in `alloc`.
#[must_use]
pub fn steps_of(component: &str) -> Result<cap::Vec<&'static Migration>, AllocFailure> using alloc: Alloc<'_> {
    let mut steps = LinearGuard::new(cap::Vec::<&'static Migration>::new(), |v| v.drop_with(alloc));
    for m in MIGRATIONS.records().filter(|m| m.component == component) {
        let end = steps.as_slice().partition_point(|prior| prior.from <= m.from);
        steps.try_insert_shift(end, m).map_err(|refused| refused.why)?;
    }
    Ok(LinearGuard::dismiss(steps))
}

/// What made a value not convertible.
#[derive(Clone, Copy)]
pub enum Why {
    Allocation(AllocFailure),
    /// The old bytes could not be read as the old type's number.
    Unreadable,
    /// The old number does not fit the new type.
    DoesNotFit { value: f64, into: &'static Recipe },
    /// A choice whose tag is not a number.
    UnreadableTag,
    /// The old value is none of the old choice's constants.
    UnknownChoice { value: i64 },
    /// The old choice's name is not one of the new type's.
    ChoiceGone { choice: &'static str },
    /// The types differ in a way only a migration step can bridge.
    NeedsStep { was: &'static Recipe, now: &'static Recipe },
    /// The value is shorter than the old layout, or the default shorter than the new.
    Short { bytes: usize, layout: usize },
    /// A registered step refused.
    Step { component: &'static str, from: u32, to: u32, error: StepError },
    /// A JSON value of the wrong kind for the field.
    Expected { wanted: &'static Recipe, found: &'static str },
}

/// Something went wrong converting a value, in words for the person who changed the layout: the field's path (`a.b`, empty
/// for the value itself) and why.
pub struct Problem<'a> {
    at: cap::String,
    alloc: Alloc<'a>,
    pub why: Why,
}

impl Problem<'_> {
    pub fn at(&self) -> &str {
        self.at.as_str()
    }
}

impl Drop for Problem<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.at, cap::String::new()).drop_with(self.alloc);
    }
}

impl Show for Problem<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        if !self.at.is_empty() {
            out.str(self.at.as_str()).str(": ");
        }
        match self.why {
            Why::Allocation(cause) => out.str("could not allocate ").str(cause.what()),
            Why::Unreadable => out.str("cannot read the old value"),
            Why::DoesNotFit { value, into } => out.str("the old value ").float(value).str(" does not fit ").show(&Named(into)),
            Why::UnreadableTag => out.str("a choice with an unreadable tag"),
            Why::UnknownChoice { value } => out.str("the old value ").int(value).str(" is not a known choice"),
            Why::ChoiceGone { choice } => out.str("the choice `").str(choice).str("` no longer exists"),
            Why::NeedsStep { was, now } => {
                out.str("was ").show(&Named(was)).str(", is now ").show(&Named(now)).str(": add a migration step for this field")
            }
            Why::Short { bytes, layout } => out.str("a value of ").int(bytes).str(" bytes, the layout is ").int(layout),
            Why::Step { component, from, to, error } => {
                out.str(component).str(" migration ").int(from).str(" -> ").int(to).str(": ").show(&error)
            }
            Why::Expected { wanted, found } => out.str("expected ").show(&Named(wanted)).str(", found ").str(found),
        };
    }
}

/// For `unwrap`, `expect` and `{:?}`: the text is `Show`'s.
impl fmt::Debug for Problem<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&Shown(self), f)
    }
}

/// The bridge `core::error::Error` needs: the text is `Show`'s.
impl fmt::Display for Problem<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&Shown(self), f)
    }
}

impl core::error::Error for Problem<'_> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let Why::Allocation(cause) = &self.why {
            return Some(cause);
        }
        None
    }
}

/// A [`Problem`] of one of [`convert_all`]'s instances.
pub struct InstanceProblem<'a> {
    pub instance: usize,
    pub problem: Problem<'a>,
}

impl Show for InstanceProblem<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("instance ").int(self.instance).str(": ").show(&self.problem);
    }
}

/// A recipe's name for a person: the primitive's name, `[T; n]`, "a record", "a choice of named values".
struct Named(&'static Recipe);

impl Show for Named {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self.0 {
            Recipe::Prim { name, .. } => out.str(name),
            Recipe::Array { len, elem, .. } => out.str("[").show(&Named(*elem)).str("; ").int(*len).str("]"),
            Recipe::Struct { .. } => out.str("a record"),
            Recipe::Enum { .. } => out.str("a choice of named values"),
            Recipe::Opaque { shape, .. } => out.show(&Named(*shape)),
        };
    }
}

/// What converting did that a person may want to know. Each name is a field's path from the value (`a.b`).
pub struct Report<'a> {
    /// `(old, new)` field names matched through `renamed_from`.
    renamed: cap::Vec<(cap::String, cap::String)>,
    alloc: Alloc<'a>,
    /// Fields the new type has and the old did not: they keep their default.
    defaulted: cap::Vec<cap::String>,
    /// Fields the old type had and the new does not: their values are gone.
    dropped: cap::Vec<cap::String>,
    /// Fields whose number type changed (`gap: f32 -> f64`).
    widened: cap::Vec<cap::String>,
}

impl<'a> Report<'a> {
    /// An empty report in `alloc`.
    #[must_use]
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self { renamed: cap::Vec::new(), alloc, defaulted: cap::Vec::new(), dropped: cap::Vec::new(), widened: cap::Vec::new() }
    }

    pub fn renamed(&self) -> &[(cap::String, cap::String)] {
        self.renamed.as_slice()
    }

    pub fn defaulted(&self) -> &[cap::String] {
        self.defaulted.as_slice()
    }

    pub fn dropped(&self) -> &[cap::String] {
        self.dropped.as_slice()
    }

    pub fn widened(&self) -> &[cap::String] {
        self.widened.as_slice()
    }
}

impl Drop for Report<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let alloc = self.alloc;
        replace_linear(&mut self.renamed, cap::Vec::new()).drop_with_alloc_elems(alloc);
        replace_linear(&mut self.defaulted, cap::Vec::new()).drop_with_alloc_elems(alloc);
        replace_linear(&mut self.dropped, cap::Vec::new()).drop_with_alloc_elems(alloc);
        replace_linear(&mut self.widened, cap::Vec::new()).drop_with_alloc_elems(alloc);
    }
}

/// One line, empty when nothing needed saying (`renamed a -> b; new, defaulted: c; dropped: d; widened: e: f32 -> f64`).
impl Show for Report<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let mut first = true;
        let mut part = |out: &mut P, label: &str| {
            if !first {
                out.str("; ");
            }
            first = false;
            out.str(label);
        };
        if !self.renamed.is_empty() {
            part(out, "renamed ");
            for (i, (a, b)) in self.renamed.iter().enumerate() {
                if i > 0 {
                    out.str(", ");
                }
                out.str(a.as_str()).str(" -> ").str(b.as_str());
            }
        }
        for (label, names) in [("new, defaulted: ", &self.defaulted), ("dropped: ", &self.dropped), ("widened: ", &self.widened)] {
            if !names.is_empty() {
                part(out, label);
                out.join(names.iter().map(cap::String::as_str), ", ");
            }
        }
    }
}

/// `path.name`, or `name` at the root, in `alloc`.
fn join<'a>(path: &str, name: &str, alloc: Alloc<'a>) -> Result<cap::String, Problem<'a>> {
    let mut out = TextOutput::new(alloc);
    if !path.is_empty() {
        out.str(path).str(".");
    }
    out.str(name);
    out.finish().map_err(|cause| allocation(cause, alloc))
}

fn allocation<'a>(cause: AllocFailure, alloc: Alloc<'a>) -> Problem<'a> {
    Problem { at: cap::String::new(), alloc, why: Why::Allocation(cause) }
}

fn problem<'a>(at: &str, why: Why, alloc: Alloc<'a>) -> Problem<'a> {
    match with alloc = alloc { cap::String::try_from_str(at) } {
        Ok(at) => Problem { at, alloc, why },
        Err(cause) => allocation(cause, alloc),
    }
}

fn record<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] rows: &mut cap::Vec<T>,
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> Result<(), Problem<'a>> {
    let pushed = with alloc = alloc { rows.try_push(value) };
    if let Err(refused) = pushed {
        refused.value.drop_with(alloc);
        return Err(allocation(refused.why, alloc));
    }
    Ok(())
}

impl<'a> Report<'a> {
    fn rename(&mut self, path: &str, old: &str, new: &str) -> Result<(), Problem<'a>> {
        let alloc = self.alloc;
        let before = LinearGuard::new(join(path, old, alloc)?, |s| s.drop_with(alloc));
        let after = join(path, new, alloc)?;
        record(&mut self.renamed, (LinearGuard::dismiss(before), after), alloc)
    }
}

// Each 32-bit half is exact. Only the addition rounds to binary64.
pub(crate) fn unsigned_float(value: u64) -> f64 {
    let [a, b, c, d, e, f, g, h] = value.to_le_bytes();
    f64::from(u32::from_le_bytes([e, f, g, h])) * 4_294_967_296.0
        + f64::from(u32::from_le_bytes([a, b, c, d]))
}

pub(crate) fn signed_float(value: i64) -> f64 {
    let magnitude = unsigned_float(value.unsigned_abs());
    if value < 0 { -magnitude } else { magnitude }
}

/// Truncate a finite number with magnitude below 2^64. Preserve the sign in
/// i128 until the destination width and signedness are known.
pub(crate) fn truncated_integer(value: f64) -> Option<i128> {
    if !value.is_finite() || value.abs() >= 18_446_744_073_709_551_616.0 {
        return None;
    }
    if value.abs() < 1.0 {
        return Some(0);
    }
    let bits = value.abs().to_bits();
    let exponent = (bits >> 52) - 1023;
    let significand = i128::from((bits & ((1 << 52) - 1)) | (1 << 52));
    let magnitude = (significand << exponent) >> 52;
    Some(if value.is_sign_negative() { -magnitude } else { magnitude })
}

// A signed discriminant and its unsigned storage share the same low bits.
pub(crate) fn write_tag(raw: i64, out: &mut [u8]) -> bool {
    let [a, b, c, d, ..] = raw.to_le_bytes();
    match out.len() {
        1 => out.copy_from_slice(&[a]),
        2 => out.copy_from_slice(&u16::from_le_bytes([a, b]).to_ne_bytes()),
        4 => out.copy_from_slice(&u32::from_le_bytes([a, b, c, d]).to_ne_bytes()),
        8 => out.copy_from_slice(&raw.to_ne_bytes()),
        _ => return false,
    }
    true
}

fn read_num(kind: Prim, b: &[u8]) -> Option<f64> {
    Some(match kind {
        Prim::Bool => f64::from(u8::from(*b.first()? != 0)),
        Prim::U8 => f64::from(*b.first()?),
        Prim::U16 => f64::from(u16::from_ne_bytes(*b.first_chunk()?)),
        Prim::U32 => f64::from(u32::from_ne_bytes(*b.first_chunk()?)),
        Prim::U64 => unsigned_float(u64::from_ne_bytes(*b.first_chunk()?)),
        Prim::I8 => f64::from(i8::from_ne_bytes([*b.first()?])),
        Prim::I16 => f64::from(i16::from_ne_bytes(*b.first_chunk()?)),
        Prim::I32 => f64::from(i32::from_ne_bytes(*b.first_chunk()?)),
        Prim::I64 => signed_float(i64::from_ne_bytes(*b.first_chunk()?)),
        Prim::F32 => f64::from(f32::from_ne_bytes(*b.first_chunk()?)),
        Prim::F64 => f64::from_ne_bytes(*b.first_chunk()?),
        Prim::Ptr | Prim::Str => return None,
    })
}

// A 64-bit integer must never pass through f64 on its way to another integer.
fn wide_integer(kind: Prim, bytes: &[u8]) -> Option<i128> {
    let bits = *bytes.first_chunk::<8>()?;
    match kind {
        Prim::I64 => Some(i128::from(i64::from_ne_bytes(bits))),
        Prim::U64 => Some(i128::from(u64::from_ne_bytes(bits))),
        Prim::Bool | Prim::U8 | Prim::U16 | Prim::U32 | Prim::I8 | Prim::I16 | Prim::I32
        | Prim::F32 | Prim::F64 | Prim::Ptr | Prim::Str => None,
    }
}

// Reflection validates without a destination before writing. Migration has
// already rejected fractional inputs when it reaches this width check.
pub(crate) fn write_integer(kind: Prim, value: i128, out: Option<&mut [u8]>) -> bool {
    fn encode<T: TryFrom<i128>, const N: usize>(value: i128, out: Option<&mut [u8]>, bytes: fn(T) -> [u8; N]) -> bool {
        let Ok(n) = T::try_from(value) else { return false };
        if let Some(dst) = out {
            if dst.len() != N {
                return false;
            }
            dst.copy_from_slice(&bytes(n));
        }
        true
    }
    match kind {
        Prim::U8 => encode(value, out, u8::to_ne_bytes),
        Prim::U16 => encode(value, out, u16::to_ne_bytes),
        Prim::U32 => encode(value, out, u32::to_ne_bytes),
        Prim::U64 => encode(value, out, u64::to_ne_bytes),
        Prim::I8 => encode(value, out, i8::to_ne_bytes),
        Prim::I16 => encode(value, out, i16::to_ne_bytes),
        Prim::I32 => encode(value, out, i32::to_ne_bytes),
        Prim::I64 => encode(value, out, i64::to_ne_bytes),
        Prim::Bool | Prim::F32 | Prim::F64 | Prim::Ptr | Prim::Str => false,
    }
}

fn write_num(kind: Prim, v: f64, exact: Option<i128>, out: &mut [u8]) -> bool {
    match kind {
        Prim::U8 | Prim::U16 | Prim::U32 | Prim::U64 | Prim::I8 | Prim::I16 | Prim::I32 | Prim::I64 => {
            let Some(n) = exact.or_else(|| truncated_integer(v)) else { return false };
            return v.fract() == 0.0 && write_integer(kind, n, Some(out));
        }
        Prim::F32 if out.len() == 4 => {
            let Some(n) = blaze_ecs::guarded::f64_to_f32_no_cast(v) else { return false };
            out.copy_from_slice(&n.to_ne_bytes());
        }
        Prim::F64 if out.len() == 8 => out.copy_from_slice(&v.to_ne_bytes()),
        Prim::Bool if out.len() == 1 => out.copy_from_slice(&[u8::from(v != 0.0)]),
        Prim::Bool | Prim::F32 | Prim::F64 | Prim::Ptr | Prim::Str => return false,
    }
    true
}

fn prim_kind(r: &Recipe) -> Option<Prim> {
    match r {
        Recipe::Prim { kind, .. } if !matches!(kind, Prim::Ptr | Prim::Str) => Some(*kind),
        Recipe::Prim { .. } | Recipe::Array { .. } | Recipe::Struct { .. } | Recipe::Enum { .. } | Recipe::Opaque { .. } => None,
    }
}

fn struct_fields(r: &Recipe) -> Option<&'static [Field]> {
    match r {
        Recipe::Struct { fields, .. } => Some(fields),
        Recipe::Prim { .. } | Recipe::Array { .. } | Recipe::Enum { .. } | Recipe::Opaque { .. } => None,
    }
}

/// Convert the value at `path` (its full path from the root, empty there). Report entries carry full paths.
fn convert_value<'a>(
    path: &str,
    layouts: (&'static Recipe, &'static Recipe),
    ob: &[u8],
    nb: &mut [u8],
    renames: &[(&str, &str)],
    report: &mut Report<'a>,
    alloc: Alloc<'a>,
) -> Result<(), Problem<'a>> {
    let (old, new) = layouts;
    if old.size() == new.size() && old.hash() == new.hash() {
        if ob.len() != nb.len() {
            return Err(problem(path, Why::Unreadable, alloc));
        }
        nb.copy_from_slice(ob);
        return Ok(());
    }
    if let (Some(a), Some(b)) = (prim_kind(old), prim_kind(new)) {
        let v = read_num(a, ob).ok_or_else(|| problem(path, Why::Unreadable, alloc))?;
        if !write_num(b, v, wide_integer(a, ob), nb) {
            return Err(problem(path, Why::DoesNotFit { value: v, into: new }, alloc));
        }
        let mut line = TextOutput::new(alloc);
        line.str(path).str(": ").show(&Named(old)).str(" -> ").show(&Named(new));
        return record(&mut report.widened, line.finish().map_err(|cause| allocation(cause, alloc))?, alloc);
    }
    if let (Some(of), Some(nf)) = (struct_fields(old), struct_fields(new)) {
        for n in nf {
            let here = LinearGuard::new(join(path, n.name, alloc)?, |s| s.drop_with(alloc));
            let renamed = renames.iter().find(|(new_name, _)| *new_name == n.name).map(|(_, o)| *o);
            let found = of
                .iter()
                .find(|o| o.name == n.name)
                .map(|o| (o, false))
                .or_else(|| renamed.and_then(|r| of.iter().find(|o| o.name == r).map(|o| (o, true))));
            match found {
                Some((o, was_renamed)) => {
                    if was_renamed {
                        report.rename(path, o.name, n.name)?;
                    }
                    let ob = ob.get(o.offset..).and_then(|b| b.get(..o.ty.size()))
                        .ok_or_else(|| problem(here.as_str(), Why::Unreadable, alloc))?;
                    let nb = nb.get_mut(n.offset..).and_then(|b| b.get_mut(..n.ty.size()))
                        .ok_or_else(|| problem(here.as_str(), Why::Unreadable, alloc))?;
                    convert_value(here.as_str(), (o.ty, n.ty), ob, nb, &[], report, alloc)?;
                }
                None => record(&mut report.defaulted, LinearGuard::dismiss(here), alloc)?,
            }
        }
        for o in of {
            let kept = nf.iter().any(|n| n.name == o.name)
                || renames.iter().any(|(new_name, old_name)| *old_name == o.name && nf.iter().any(|n| n.name == *new_name));
            if !kept {
                record(&mut report.dropped, join(path, o.name, alloc)?, alloc)?;
            }
        }
        return Ok(());
    }
    if let (Recipe::Enum { consts: oc, .. }, Recipe::Enum { consts: nc, .. }) = (old, new) {
        // The derive describes signed discriminants with unsigned tags of
        // the same width. Match the stored bits, including zero-sized enums.
        let unreadable = || problem(path, Why::UnreadableTag, alloc);
        let (value, mask) = match *ob {
            [] if oc.len() == 1 => (0, 0),
            [v] => (i64::from(v), i64::from(u8::MAX)),
            [a, b] => (i64::from(u16::from_ne_bytes([a, b])), i64::from(u16::MAX)),
            [a, b, c, d] => (i64::from(u32::from_ne_bytes([a, b, c, d])), i64::from(u32::MAX)),
            [a, b, c, d, e, f, g, h] => (i64::from_ne_bytes([a, b, c, d, e, f, g, h]), -1),
            _ => return Err(unreadable()),
        };
        let name = oc.iter().find(|(_, v)| *v & mask == value).map(|(n, _)| *n)
            .ok_or_else(|| problem(path, Why::UnknownChoice { value }, alloc))?;
        let to = nc.iter().find(|(n, _)| *n == name).ok_or_else(|| problem(path, Why::ChoiceGone { choice: name }, alloc))?;
        if !(nb.is_empty() && nc.len() == 1) && !write_tag(to.1, nb) {
            return Err(unreadable());
        }
        return Ok(());
    }
    Err(problem(path, Why::NeedsStep { was: old, now: new }, alloc))
}

/// A value of the old layout, read by field name.
pub struct OldValue<'a> {
    pub recipe: &'static Recipe,
    pub bytes: &'a [u8],
}

impl OldValue<'_> {
    /// The old field `name` as a `T` (a number, `bool`): `None` when the old type has no such field or it is another type.
    #[must_use]
    pub fn get<T: Copy + 'static>(&self, name: &str) -> Option<T> {
        let f = struct_fields(self.recipe)?.iter().find(|f| f.name == name)?;
        let kind = prim_kind(f.ty)?;
        if f.ty.size() != size_of::<T>() {
            return None;
        }
        let end = f.offset.checked_add(size_of::<T>())?;
        if end > self.recipe.size() {
            return None;
        }
        let bytes = self.bytes.get(f.offset..end)?;
        // Decode only padding-free primitives. Copy alone also permits references.
        fn read<N: 'static, T: Copy + 'static, const W: usize>(bytes: &[u8], decode: fn([u8; W]) -> N) -> Option<T> {
            if bytes.len() != W {
                return None;
            }
            let value: &dyn Any = &decode(*bytes.first_chunk()?);
            value.downcast_ref::<T>().copied()
        }
        match kind {
            Prim::Bool => {
                let value: &dyn Any = match bytes {
                    [0] => &false,
                    [1] => &true,
                    _ => return None,
                };
                value.downcast_ref::<T>().copied()
            }
            Prim::U8 => read(bytes, u8::from_ne_bytes),
            Prim::U16 => read(bytes, u16::from_ne_bytes),
            Prim::U32 => read(bytes, u32::from_ne_bytes),
            Prim::U64 => read(bytes, u64::from_ne_bytes),
            Prim::I8 => read(bytes, i8::from_ne_bytes),
            Prim::I16 => read(bytes, i16::from_ne_bytes),
            Prim::I32 => read(bytes, i32::from_ne_bytes),
            Prim::I64 => read(bytes, i64::from_ne_bytes),
            Prim::F32 => read(bytes, f32::from_ne_bytes),
            Prim::F64 => read(bytes, f64::from_ne_bytes),
            Prim::Ptr | Prim::Str => None,
        }
    }
}

/// The value of the new layout being built (it starts as the type's default).
pub struct NewValue<'a> {
    pub recipe: &'static Recipe,
    pub bytes: &'a mut [u8],
}

impl NewValue<'_> {
    /// Set the new numeric or boolean field `name` to a value of its exact type.
    ///
    /// # Errors
    /// Returns a field-specific error for a missing, mismatched or truncated field.
    pub fn set<T: Copy + 'static>(&mut self, name: &'static str, v: T) -> Result<(), StepError> {
        let f = struct_fields(self.recipe).and_then(|fs| fs.iter().find(|f| f.name == name)).ok_or(StepError::NoField { field: name })?;
        if f.ty.size() != size_of::<T>() {
            return Err(StepError::Size { field: name, field_bytes: f.ty.size(), value_bytes: size_of::<T>() });
        }
        let mismatch = StepError::Type { field: name };
        let kind = prim_kind(f.ty).ok_or(mismatch)?;
        let value: &dyn Any = &v;
        let mut store = |src: &[u8]| {
            let bytes = f.offset.checked_add(src.len())
                .filter(|&end| end <= self.recipe.size())
                .and_then(|end| self.bytes.get_mut(f.offset..end))
                .ok_or(StepError::Short { field: name })?;
            bytes.copy_from_slice(src);
            Ok(())
        };
        fn encode<N: Copy + 'static, const W: usize>(
            value: &dyn Any,
            bytes: fn(N) -> [u8; W],
            mismatch: StepError,
        ) -> Result<[u8; W], StepError> {
            value.downcast_ref::<N>().copied().map(bytes).ok_or(mismatch)
        }
        match kind {
            Prim::Bool => store(&[u8::from(*value.downcast_ref::<bool>().ok_or(mismatch)?)]),
            Prim::U8 => store(&encode(value, u8::to_ne_bytes, mismatch)?),
            Prim::U16 => store(&encode(value, u16::to_ne_bytes, mismatch)?),
            Prim::U32 => store(&encode(value, u32::to_ne_bytes, mismatch)?),
            Prim::U64 => store(&encode(value, u64::to_ne_bytes, mismatch)?),
            Prim::I8 => store(&encode(value, i8::to_ne_bytes, mismatch)?),
            Prim::I16 => store(&encode(value, i16::to_ne_bytes, mismatch)?),
            Prim::I32 => store(&encode(value, i32::to_ne_bytes, mismatch)?),
            Prim::I64 => store(&encode(value, i64::to_ne_bytes, mismatch)?),
            Prim::F32 => store(&encode(value, f32::to_ne_bytes, mismatch)?),
            Prim::F64 => store(&encode(value, f64::to_ne_bytes, mismatch)?),
            Prim::Ptr | Prim::Str => Err(mismatch),
        }
    }
}

/// Convert one value from `old` to `new`, the bytes and the report in `alloc`. `default` is the new type's default value
/// (its bytes), the base the fields only the new type has keep. `steps` run last, in order.
/// Inputs must be initialized byte buffers, including padding. The output is
/// data only. It neither transfers ownership nor validates a Rust object.
///
/// # Errors
/// A [`Problem`] naming the field when a type cannot be mapped or a step fails.
pub fn convert<'a>(
    old: &'static Recipe,
    new: &'static Recipe,
    renames: &[(&str, &str)],
    steps: &[&Migration],
    default: &[u8],
    bytes: &[u8],
    alloc: Alloc<'a>,
) -> Result<(cap::Vec<u8>, Report<'a>), Problem<'a>> {
    let Some(source) = bytes.get(..old.size()) else {
        return Err(problem("", Why::Short { bytes: bytes.len(), layout: old.size() }, alloc));
    };
    let Some(initial) = default.get(..new.size()) else {
        return Err(problem("", Why::Short { bytes: default.len(), layout: new.size() }, alloc));
    };
    let bytes_out = with alloc = alloc { cap::Vec::try_from_slice(initial) }
        .map_err(|cause| allocation(cause, alloc))?;
    let mut out = LinearGuard::new(bytes_out, |v| v.drop_with(alloc));
    let mut report = Report::new_in(alloc);
    convert_value("", (old, new), source, &mut out, renames, &mut report, alloc)?;
    for s in steps {
        (s.step)(&OldValue { recipe: old, bytes }, &mut NewValue { recipe: new, bytes: &mut out })
            .map_err(|error| problem("", Why::Step { component: s.component, from: s.from, to: s.to, error }, alloc))?;
    }
    Ok((LinearGuard::dismiss(out), report))
}

/// One converted instance of [`convert_all`]: its entity and its new bytes.
#[blaze::linear]
pub struct Converted<E> {
    pub entity: E,
    pub bytes: cap::Vec<u8>,
}

impl<'a, E> DropWith<Alloc<'a>> for Converted<E> {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.bytes.drop_with(alloc);
    }
}

/// Convert every instance, returning all of them or the first problem: nothing is half done. The report is the first
/// instance's (every instance of one type changes the same way).
///
/// # Errors
/// The first [`Problem`], with the instance index it happened on.
pub fn convert_all<'a, E: Copy>(
    old: &'static Recipe,
    new: &'static Recipe,
    renames: &[(&str, &str)],
    steps: &[&Migration],
    default: &[u8],
    instances: &[(E, &[u8])],
    alloc: Alloc<'a>,
) -> Result<(cap::Vec<Converted<E>>, Report<'a>), InstanceProblem<'a>> {
    let mut out = LinearGuard::new(cap::Vec::<Converted<E>>::new(), |rows| {
        rows.drop_with_alloc_elems(alloc);
    });
    let mut report = Report::new_in(alloc);
    for (i, (e, bytes)) in instances.iter().enumerate() {
        let (b, r) = convert(old, new, renames, steps, default, bytes, alloc).map_err(|problem| InstanceProblem { instance: i, problem })?;
        if i == 0 {
            report = r;
        }
        record(&mut out, Converted { entity: *e, bytes: b }, alloc)
            .map_err(|problem| InstanceProblem { instance: i, problem })?;
    }
    Ok((LinearGuard::dismiss(out), report))
}

fn json_kind(v: &Value<Alloc<'_>>, r: &Recipe) -> bool {
    match r {
        Recipe::Prim { kind: Prim::Bool, .. } => matches!(v, Value::Bool(_)),
        Recipe::Prim { kind: Prim::Str | Prim::Ptr, .. } => matches!(v, Value::Text(_) | Value::Null),
        Recipe::Prim { .. } => matches!(v, Value::Int(_) | Value::Float(_)),
        Recipe::Array { len, elem, .. } => v.as_list().is_some_and(|a| a.len() == *len && a.iter().all(|x| json_kind(x, elem))),
        Recipe::Struct { .. } => matches!(v, Value::Map(_)),
        Recipe::Enum { consts, .. } => v.as_str().is_some_and(|s| consts.iter().any(|(n, _)| *n == s)) || matches!(v, Value::Int(_) | Value::Float(_)),
        Recipe::Opaque { .. } => true,
    }
}

fn check_obj<'a>(
    path: &str,
    obj: &mut blaze_data::Map<Alloc<'a>>,
    fields: &'static [Field],
    renames: &[(&str, &str)],
    report: &mut Report<'a>,
    alloc: Alloc<'a>,
) -> Result<(), Problem<'a>> {
    for (new_name, old_name) in renames {
        if !obj.contains_key(new_name) && obj.contains_key(old_name) {
            let key = blaze_own::String::try_from_str_in(new_name, alloc).map_err(|cause| allocation(cause, alloc))?;
            report.rename(path, old_name, new_name)?;
            if let Some(v) = obj.remove(old_name) {
                // Removing the old key freed a slot in both columns.
                obj.insert(key, v);
            }
        }
    }
    let mut unknown = LinearGuard::new(cap::Vec::<cap::String>::new(), |keys| keys.drop_with_alloc_elems(alloc));
    for (k, _) in obj.iter() {
        if !fields.iter().any(|f| f.name == k) {
            record(&mut unknown, join("", k, alloc)?, alloc)?;
        }
    }
    for k in unknown.as_slice() {
        record(&mut report.dropped, join(path, k.as_str(), alloc)?, alloc)?;
        obj.remove(k.as_str());
    }
    drop(unknown);
    for f in fields {
        let here = LinearGuard::new(join(path, f.name, alloc)?, |s| s.drop_with(alloc));
        match obj.get_mut(f.name) {
            None => record(&mut report.defaulted, LinearGuard::dismiss(here), alloc)?,
            Some(v) => {
                if !json_kind(v, f.ty) {
                    return Err(Problem { at: LinearGuard::dismiss(here), alloc, why: Why::Expected { wanted: f.ty, found: json_word(v) } });
                }
                if let (Some(inner), Some(fs)) = (v.as_map_mut(), struct_fields(f.ty)) {
                    check_obj(here.as_str(), inner, fs, &[], report, alloc)?;
                }
            }
        }
    }
    Ok(())
}

fn json_word(v: &Value<Alloc<'_>>) -> &'static str {
    match v {
        Value::Null => "nothing",
        Value::Bool(_) => "a yes/no",
        Value::Int(_) | Value::Float(_) => "a number",
        Value::Text(_) => "text",
        Value::Bytes(_) => "bytes",
        Value::List(_) => "a list",
        Value::Map(_) => "a record",
    }
}

/// Bring a component value read as JSON (a scene or saved state) to the current layout: fields renamed with `renamed_from` are
/// moved, fields the type no longer has are dropped (listed in the report, for a warning), missing fields are left out so they
/// take their default, and a value of the wrong type is a [`Problem`] naming the field. New keys and the report are in
/// `alloc`, the allocator `value` lives in.
///
/// # Errors
/// A [`Problem`] when `value` is not a record or a field has the wrong type.
pub fn convert_json<'a>(recipe: &'static Recipe, renames: &[(&str, &str)], value: &mut Value<Alloc<'a>>, alloc: Alloc<'a>) -> Result<Report<'a>, Problem<'a>> {
    let found = json_word(value);
    let (Some(obj), Some(fields)) = (value.as_map_mut(), struct_fields(recipe)) else {
        return Err(problem("", Why::Expected { wanted: recipe, found }, alloc));
    };
    let mut report = Report::new_in(alloc);
    check_obj("", obj, fields, renames, &mut report, alloc)?;
    Ok(report)
}

/// Why the layout lock could not be produced.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LockError {
    Duplicate { key: &'static str },
    Allocation(AllocFailure),
}

impl Show for LockError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Duplicate { key } => out.str("two layout types named ").str(key).str(": the lock keys by crate and type name, rename one"),
            Self::Allocation(cause) => out.str("could not allocate ").str(cause.what()),
        };
    }
}

/// The lines of `layouts.lock` for every layout type compiled into this image, sorted, then one `migration:Name:from:to` line per
/// registered step, in `alloc`. `tools/layouts.py` writes the lock from `den-native --dump-layouts`, which prints this.
///
/// # Errors
/// A duplicate layout key or a refused allocation.
pub fn lock_lines() -> Result<cap::Vec<cap::String>, LockError> using alloc: Alloc<'_> {
    let mut layouts = LinearGuard::new(cap::Vec::new(), |items| items.drop_with(alloc));
    for g in goldens() {
        layouts.try_push(g).map_err(|r| LockError::Allocation(r.why))?;
    }
    layouts.as_mut_slice().sort_unstable_by_key(|g| g.key);
    let lines = cap::Vec::<cap::String>::try_with_capacity(layouts.len()).map_err(LockError::Allocation)?;
    let mut out = LinearGuard::new(lines, |v| v.drop_with_alloc_elems(alloc));
    let mut previous = None;
    for &g in layouts.as_slice() {
        if previous == Some(g.key) {
            return Err(LockError::Duplicate { key: g.key });
        }
        previous = Some(g.key);
        let mut o = TextOutput::new(alloc);
        o.str(g.key).str(" v=").int(g.version).str(" kind=").str(g.kind).str(" size=").int(g.size).str(" align=").int(g.align).str(" f=");
        for (i, f) in g.fields.iter().enumerate() {
            if i > 0 {
                o.str("|");
            }
            o.str(f.name).str("@").int(f.at);
            if !f.ty.is_empty() {
                o.str(":").str(f.ty);
            }
        }
        out.push(o.finish().map_err(LockError::Allocation)?);
    }
    drop(layouts);
    let start = out.len();
    for m in MIGRATIONS.records() {
        out.try_reserve(1).map_err(LockError::Allocation)?;
        let mut o = TextOutput::new(alloc);
        o.str("migration:").str(m.component).str(":").int(m.from).str(":").int(m.to);
        out.push(o.finish().map_err(LockError::Allocation)?);
    }
    let (_, steps) = out.as_mut_slice().split_at_mut(start);
    steps.sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));
    Ok(LinearGuard::dismiss(out))
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_text::text_in;

    #[test]
    fn signed_tags_keep_low_bits_in_native_order() {
        let mut out = [0; 2];
        assert!(write_tag(-258, &mut out));
        assert_eq!(out, (-258i16).to_ne_bytes());
        assert!(!write_tag(1, &mut [0; 3]));
    }

    #[test]
    fn scalar_steps_preserve_type_and_bits() {
        let mut bytes = [0; 8];
        let mut new = NewValue { recipe: &FLEX, bytes: &mut bytes };
        assert!(new.set("grow", -0.0f32).is_ok());
        assert!(matches!(new.set("grow", 1u32), Err(StepError::Type { field: "grow" })));
        let old = OldValue { recipe: &FLEX, bytes: &bytes };
        assert_eq!(old.get::<f32>("grow").map(f32::to_bits), Some((-0.0f32).to_bits()));
        assert_eq!(old.get::<u32>("grow"), None);
    }

    #[test]
    fn integer_conversions_preserve_wide_values_and_refuse_overflow() {
        assert_eq!(truncated_integer(-1.75), Some(-1));
        assert_eq!(truncated_integer(-0.75), Some(0));
        assert_eq!(truncated_integer(f64::NAN), None);
        assert_eq!(truncated_integer(f64::INFINITY), None);
        let mut out = [0; 8];
        let rounded = unsigned_float(u64::MAX);
        assert!(!write_num(Prim::U64, rounded, None, &mut out));
        assert!(write_num(Prim::U64, rounded, Some(i128::from(u64::MAX)), &mut out));
        assert_eq!(u64::from_ne_bytes(out), u64::MAX);
        assert!(write_num(Prim::I64, -9_223_372_036_854_775_808.0, None, &mut out));
        assert_eq!(i64::from_ne_bytes(out), i64::MIN);
        assert!(!write_num(Prim::I64, 1.5, None, &mut out));
        assert!(!write_num(Prim::F32, f64::MAX, None, &mut [0; 4]));
    }

    static F32: Recipe = Recipe::Prim { name: "f32", kind: Prim::F32, size: 4, align: 4 };
    static F64: Recipe = Recipe::Prim { name: "f64", kind: Prim::F64, size: 8, align: 8 };
    static FLEX_FIELDS: [Field; 2] = [Field { name: "gap", offset: 0, ty: &F32 }, Field { name: "grow", offset: 4, ty: &F32 }];
    static FLEX: Recipe = Recipe::Struct { fields: &FLEX_FIELDS, size: 8, align: 4 };
    static FLEX2_FIELDS: [Field; 1] = [Field { name: "gap", offset: 0, ty: &F64 }];
    static FLEX2: Recipe = Recipe::Struct { fields: &FLEX2_FIELDS, size: 8, align: 8 };

    /// A component value as a scene writes it today (`{"spacing": 2.5, "old": 1}` under a type renamed to `gap`).
    #[test]
    fn json_in_the_scene_shape_is_renamed_dropped_and_defaulted() -> Result<(), Box<dyn core::error::Error>> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut v = blaze_json::read_in(br#"{"spacing":2.5,"old":1}"#, blaze_json::Limits::SHIPPED, alloc)?;
        let report = convert_json(&FLEX, &[("gap", "spacing")], &mut v, alloc)?;
        assert!(matches!(report.renamed.as_slice(), [(old, new)] if old.as_str() == "spacing" && new.as_str() == "gap"));
        assert!(matches!(report.dropped.as_slice(), [name] if name.as_str() == "old"));
        assert!(matches!(report.defaulted.as_slice(), [name] if name.as_str() == "grow"));
        assert_eq!(v.get("gap").and_then(Value::as_f64), Some(2.5));
        let line = text_in(alloc, |o| o.show(&report));
        assert_eq!(line.as_str(), "renamed spacing -> gap; new, defaulted: grow; dropped: old");
        Ok(())
    }

    #[test]
    fn json_of_the_wrong_kind_names_the_field() -> Result<(), blaze_json::Error> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut v = blaze_json::read_in(br#"{"gap":"wide"}"#, blaze_json::Limits::SHIPPED, alloc)?;
        let issue = convert_json(&FLEX, &[], &mut v, alloc).err().map(|p| text_in(alloc, |o| o.show(&p)));
        assert_eq!(issue.as_ref().map(|s| s.as_str()), Some("gap: expected f32, found text"));
        Ok(())
    }

    #[test]
    fn batch_conversion_reports_the_first_short_instance() {
        let alloc = blaze_own::testing::heap().alloc();
        let bytes = [0; 8];
        let instances = [(1, bytes.as_slice()), (2, &[][..])];
        let short = match convert_all(&FLEX, &FLEX2, &[], &[], &bytes, &instances, alloc) {
            Err(failure) => failure.instance == 1 && matches!(failure.problem.why, Why::Short { bytes: 0, .. }),
            Ok((rows, _report)) => {
                rows.drop_with_alloc_elems(alloc);
                false
            }
        };
        assert!(short);
    }

    #[test]
    fn bytes_widen_a_field_and_drop_another() -> Result<(), Problem<'static>> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut old = [0u8; 8];
        old[..4].copy_from_slice(&1.5f32.to_ne_bytes());
        let (bytes, report) = convert(&FLEX, &FLEX2, &[], &[], &[0; 8], &old, alloc)?;
        let bytes = LinearGuard::new(bytes, |v| v.drop_with(alloc));
        assert_eq!(bytes.as_slice(), &1.5f64.to_ne_bytes());
        assert!(matches!(report.widened.as_slice(), [name] if name.as_str() == "gap: f32 -> f64"));
        assert!(matches!(report.dropped.as_slice(), [name] if name.as_str() == "grow"));
        Ok(())
    }
}
