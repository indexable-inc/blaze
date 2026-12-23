//! Native reactive templates (`define_template` / `EntityView::set_props`) and typed prop values.
//!
//! To reset a prop, pass its default. Omitting it keeps the last value for that entity and template.
//! A refused update still applies valid props. See `harness-native/src/scene/widgets/rows.rs` for defaults.
use crate::EntityView;
use crate::migrate::{signed_float, unsigned_float};
use blaze_text::{Put, Show, Shown, Writes};
use core::fmt;

/// A value for one prop of a native template, passed by name from [`EntityView::set_props`].
#[derive(Clone, Copy, PartialEq)]
pub enum Prop<'s> {
    Str(&'s str),
    Int(i64),
    Uint(u64),
    Float(f64),
    Bool(bool),
}

impl core::hash::Hash for Prop<'_> {
    fn hash<H: core::hash::Hasher>(&self, h: &mut H) {
        match *self {
            Prop::Str(s) => (0u8, s).hash(h),
            Prop::Int(v) => (1u8, v).hash(h),
            Prop::Uint(v) => (2u8, v).hash(h),
            Prop::Float(v) => (3u8, if v == 0.0 { 0.0f64.to_bits() } else { v.to_bits() }).hash(h),
            Prop::Bool(v) => (4u8, v).hash(h),
        }
    }
}

/// Static type of a declared template prop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PropKind {
    Str,
    Int,
    Uint,
    Float,
    Bool,
}

/// Declaration of one template prop: its name, expected type, and default value.
#[derive(Clone, Copy, PartialEq)]
pub struct PropDef {
    pub name: &'static str,
    pub kind: PropKind,
    pub default: Prop<'static>,
}

/// Owned value stored for a template instance's prop.
#[derive(Clone, PartialEq)]
pub(crate) enum OwnedProp {
    Str(std::string::String),
    Int(i64),
    Uint(u64),
    Float(f64),
    Bool(bool),
}

impl OwnedProp {
    pub(crate) fn from_prop(p: Prop<'_>) -> Self {
        match p {
            Prop::Str(s) => Self::Str(s.to_owned()),
            Prop::Int(v) => Self::Int(v),
            Prop::Uint(v) => Self::Uint(v),
            Prop::Float(v) => Self::Float(v),
            Prop::Bool(v) => Self::Bool(v),
        }
    }

    pub(crate) fn coerce(kind: PropKind, p: Prop<'_>) -> Option<Self> {
        match (kind, p) {
            (PropKind::Str, Prop::Str(s)) => Some(Self::Str(s.to_owned())),
            (PropKind::Int, Prop::Int(v)) => Some(Self::Int(v)),
            (PropKind::Int, Prop::Uint(v)) => i64::try_from(v).ok().map(Self::Int),
            (PropKind::Uint, Prop::Uint(v)) => Some(Self::Uint(v)),
            (PropKind::Uint, Prop::Int(v)) => u64::try_from(v).ok().map(Self::Uint),
            (PropKind::Float, Prop::Float(v)) => Some(Self::Float(v)),
            (PropKind::Float, Prop::Int(v)) => Some(Self::Float(signed_float(v))),
            (PropKind::Float, Prop::Uint(v)) => Some(Self::Float(unsigned_float(v))),
            (PropKind::Bool, Prop::Bool(b)) => Some(Self::Bool(b)),
            (PropKind::Str, Prop::Int(_) | Prop::Uint(_) | Prop::Float(_) | Prop::Bool(_))
            | (PropKind::Int | PropKind::Uint, Prop::Str(_) | Prop::Float(_) | Prop::Bool(_))
            | (PropKind::Float, Prop::Str(_) | Prop::Bool(_))
            | (PropKind::Bool, Prop::Str(_) | Prop::Int(_) | Prop::Uint(_) | Prop::Float(_)) => None,
        }
    }
}

/// Resolved prop bag passed to a native template's [`TemplateApplyFn`].
#[derive(Clone)]
pub struct PropValues {
    entries: std::vec::Vec<(&'static str, OwnedProp)>,
}

impl PropValues {
    pub(crate) fn from_defaults(defs: &'static [PropDef]) -> Self {
        let mut entries = std::vec::Vec::with_capacity(defs.len().min(64));
        for d in defs {
            entries.push((d.name, OwnedProp::from_prop(d.default)));
        }
        Self { entries }
    }

    pub(crate) fn set_value(&mut self, defs: &'static [PropDef], name: &str, val: Prop<'_>) -> bool {
        let Some((idx, def)) = defs.iter().enumerate().find(|(_, d)| d.name == name) else {
            return false;
        };
        let Some(coerced) = OwnedProp::coerce(def.kind, val) else {
            return false;
        };
        if let Some(slot) = self.entries.get_mut(idx) {
            slot.1 = coerced;
            true
        } else {
            false
        }
    }

    /// Read a string prop by name (empty if missing or wrong type).
    #[must_use]
    pub fn str(&self, name: &str) -> &str {
        self.entries
            .iter()
            .find(|(k, _)| *k == name)
            .and_then(|(_, v)| match v {
                OwnedProp::Str(s) => Some(s.as_str()),
                OwnedProp::Int(_) | OwnedProp::Uint(_) | OwnedProp::Float(_) | OwnedProp::Bool(_) => None,
            })
            .unwrap_or("")
    }

    /// Read a signed 64-bit integer prop by name (0 if missing or wrong type).
    #[must_use]
    pub fn i64(&self, name: &str) -> i64 {
        self.entries
            .iter()
            .find(|(k, _)| *k == name)
            .and_then(|(_, v)| match *v {
                OwnedProp::Int(n) => Some(n),
                OwnedProp::Uint(n) => i64::try_from(n).ok(),
                OwnedProp::Str(_) | OwnedProp::Float(_) | OwnedProp::Bool(_) => None,
            })
            .unwrap_or(0)
    }

    /// Read a signed 32-bit integer prop by name (0 if missing or wrong type).
    #[must_use]
    pub fn i32(&self, name: &str) -> i32 {
        i32::try_from(self.i64(name)).unwrap_or(0)
    }

    /// Read an unsigned 64-bit integer prop by name (0 if missing or wrong type).
    #[must_use]
    pub fn u64(&self, name: &str) -> u64 {
        self.entries
            .iter()
            .find(|(k, _)| *k == name)
            .and_then(|(_, v)| match *v {
                OwnedProp::Uint(n) => Some(n),
                OwnedProp::Int(n) => u64::try_from(n).ok(),
                OwnedProp::Str(_) | OwnedProp::Float(_) | OwnedProp::Bool(_) => None,
            })
            .unwrap_or(0)
    }

    /// Read an `f64` prop by name (0.0 if missing or wrong type).
    #[must_use]
    pub fn f64(&self, name: &str) -> f64 {
        self.entries
            .iter()
            .find(|(k, _)| *k == name)
            .and_then(|(_, v)| match *v {
                OwnedProp::Float(x) => Some(x),
                OwnedProp::Int(n) => Some(signed_float(n)),
                OwnedProp::Uint(n) => Some(unsigned_float(n)),
                OwnedProp::Str(_) | OwnedProp::Bool(_) => None,
            })
            .unwrap_or(0.0)
    }

    /// Read an `f32` prop by name (0.0 if missing, wrong type or outside finite range).
    #[must_use]
    pub fn f32(&self, name: &str) -> f32 {
        blaze_ecs::guarded::f64_to_f32_no_cast(self.f64(name)).unwrap_or(0.0)
    }

    /// Read a `bool` prop by name (false if missing or wrong type).
    #[must_use]
    pub fn bool(&self, name: &str) -> bool {
        self.entries
            .iter()
            .find(|(k, _)| *k == name)
            .and_then(|(_, v)| match *v {
                OwnedProp::Bool(b) => Some(b),
                OwnedProp::Str(_) | OwnedProp::Int(_) | OwnedProp::Uint(_) | OwnedProp::Float(_) => None,
            })
            .unwrap_or(false)
    }
}

/// Callback that applies a native template's props to an instance entity.
pub type TemplateApplyFn = fn(EntityView<'_>, &PropValues);

/// Why [`EntityView::set_props`] refused some or all of the props.
#[derive(Clone, Copy)]
pub enum SetPropsError<'p> {
    /// The target entity is not a registered native template.
    NotTemplate,
    /// Props the template does not declare or whose type refused the value.
    Refused {
        props: &'p [(&'p str, Prop<'p>)],
        refused: u64,
        more: bool,
    },
}

impl Show for SetPropsError<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            SetPropsError::NotTemplate => {
                out.str("not a template");
            }
            SetPropsError::Refused { props, refused, more } => {
                out.str("no prop [");
                let mut first = true;
                for (i, (name, _)) in props.iter().enumerate().take(64) {
                    if refused & (1 << i) != 0 {
                        if !first {
                            out.str(", ");
                        }
                        first = false;
                        out.escaped(name);
                    }
                }
                if more {
                    out.str(", and more past the 64th");
                }
                out.str("]");
            }
        }
    }
}

impl fmt::Debug for SetPropsError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&Shown(self), f)
    }
}

impl fmt::Display for SetPropsError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&Shown(self), f)
    }
}

impl core::error::Error for SetPropsError<'_> {}
