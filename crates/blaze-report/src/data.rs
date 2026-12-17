//! The report family as blaze-data's format-neutral [`Value`]: [`ToValue`] and [`FromValue`]
//! for [`Report`], [`Text`], [`Span`], [`Fact`], [`Fix`], [`Blocks`] and [`Severity`], which
//! JSON ([`crate::json`]) and deterministic CBOR write and read.
//!
//! The shape is the one serde's derive gave these types, kept byte for byte, since agents and
//! tools read it:
//! - a struct is a map of its fields in their declaration order (which is deterministic
//!   CBOR's key order, the crate root's promise). Omit absent witnesses and empty patch
//!   lists for earlier readers. Other `None` fields are null;
//! - [`Text`] is its list of spans;
//! - [`Severity`] is its variant's name (`"Error"`);
//! - a [`Span`] is a map of one key, its variant's name, to what it holds:
//!   `{"Plain": "words"}`, `{"Count": 3}`, `{"Package": {"name": "a", "version": null}}`.
//!
//! Reading takes an optional field from null or from its key being missing, as serde's derive
//! did, and is otherwise blaze-data's strict reading: a key no field takes is refused, naming
//! it (serde's derive let one through).

use core::alloc::Allocator;

use blaze_data::{Cursor, FromValue, Map, ShapeError, ToValue, Value};

use crate::{Blocks, Fact, Fix, PatchEdit, Report, Severity, Span, Text, WitnessChain, WitnessKind, WitnessStep};

/// `fields` as a map, in their order, in `alloc`.
pub(crate) fn map_of<A: Allocator + Clone, const N: usize>(fields: [(&str, Value<A>); N], alloc: A) -> Value<A> {
    map_fields(fields.map(|(key, value)| (key, Some(value))), alloc)
}

fn map_fields<A: Allocator + Clone, const N: usize>(fields: [(&str, Option<Value<A>>); N], alloc: A) -> Value<A> {
    let mut map = Map::with_capacity_in(N, alloc.clone());
    for (key, value) in fields {
        if let Some(value) = value {
            map.insert(blaze_own::String::from_str_in(key, alloc.clone()), value);
        }
    }
    Value::Map(map)
}

/// The names of [`Severity`]'s variants, in declaration order.
const SEVERITIES: [&str; 3] = ["Error", "Warning", "Note"];

impl<A: Allocator + Clone> ToValue<A> for Severity {
    fn to_value(&self, alloc: A) -> Value<A> {
        let [error, warning, note] = SEVERITIES;
        let name = match self {
            Severity::Error => error,
            Severity::Warning => warning,
            Severity::Note => note,
        };
        Value::Text(blaze_own::String::from_str_in(name, alloc))
    }
}

impl<A: Allocator + Clone> FromValue<A> for Severity {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Severity, ShapeError<A>> {
        Ok(match c.one_of(&SEVERITIES)? {
            0 => Severity::Error,
            1 => Severity::Warning,
            _ => Severity::Note,
        })
    }
}

impl<A: Allocator + Clone> ToValue<A> for Text {
    fn to_value(&self, alloc: A) -> Value<A> {
        self.0.to_value(alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for Text {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Text, ShapeError<A>> {
        Ok(Text(c.get()?))
    }
}

/// The names of [`Span`]'s variants, each the one key of a span's map.
const SPANS: [&str; 11] =
    ["Plain", "Code", "Path", "Package", "Version", "Hash", "Var", "Count", "Took", "Command", "Strong"];

/// What a span's map holds that is not one variant's name.
const ONE_VARIANT: &str = "a map of exactly one key, a span's variant name";

impl<A: Allocator + Clone> ToValue<A> for Span {
    fn to_value(&self, alloc: A) -> Value<A> {
        let a = || alloc.clone();
        let (variant, inner) = match self {
            Span::Plain(it) => ("Plain", it.to_value(a())),
            Span::Code(it) => ("Code", it.to_value(a())),
            Span::Path(it) => ("Path", it.to_value(a())),
            Span::Package { name, version } => {
                ("Package", map_of([("name", name.to_value(a())), ("version", version.to_value(a()))], a()))
            }
            Span::Version(it) => ("Version", it.to_value(a())),
            Span::Hash(it) => ("Hash", it.to_value(a())),
            Span::Var(it) => ("Var", it.to_value(a())),
            Span::Count(n) => ("Count", n.to_value(a())),
            Span::Took(ns) => ("Took", ns.to_value(a())),
            Span::Command(it) => ("Command", it.to_value(a())),
            Span::Strong(it) => ("Strong", it.to_value(a())),
        };
        map_of([(variant, inner)], alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for Span {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Span, ShapeError<A>> {
        if c.map()?.len() != 1 {
            return Err(c.invalid("Span", &ONE_VARIANT));
        }
        // The map's one key is taken by the variant it names; a key that names none is left,
        // and the strict read refuses it naming the variants (and the nearest).
        let read = c.fields(|f| -> Result<Option<Span>, ShapeError<A>> {
            for name in SPANS {
                if let Some(inner) = f.cursor_opt(name)? {
                    return span_of(name, &inner).map(Some);
                }
            }
            Ok(None)
        })?;
        read.ok_or_else(|| c.invalid("Span", &ONE_VARIANT))
    }
}

/// The span of variant `name` (one of [`SPANS`]), from what its key holds.
fn span_of<A: Allocator + Clone>(name: &str, c: &Cursor<'_, '_, A>) -> Result<Span, ShapeError<A>> {
    Ok(match name {
        "Plain" => Span::Plain(c.get()?),
        "Code" => Span::Code(c.get()?),
        "Path" => Span::Path(c.get()?),
        "Package" => c.fields(|f| -> Result<Span, ShapeError<A>> {
            Ok(Span::Package { name: f.take("name")?, version: f.take_opt("version")? })
        })?,
        "Version" => Span::Version(c.get()?),
        "Hash" => Span::Hash(c.get()?),
        "Var" => Span::Var(c.get()?),
        "Count" => Span::Count(c.get()?),
        "Took" => Span::Took(c.get()?),
        "Command" => Span::Command(c.get()?),
        "Strong" => Span::Strong(c.get()?),
        _ => return Err(c.invalid("Span", &ONE_VARIANT)),
    })
}

impl<A: Allocator + Clone> ToValue<A> for Fact {
    fn to_value(&self, alloc: A) -> Value<A> {
        map_of([("key", self.key.to_value(alloc.clone())), ("text", self.text.to_value(alloc.clone()))], alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for Fact {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Fact, ShapeError<A>> {
        c.fields(|f| Ok(Fact { key: f.take("key")?, text: f.take("text")? }))
    }
}

impl<A: Allocator + Clone> ToValue<A> for WitnessKind {
    fn to_value(&self, alloc: A) -> Value<A> {
        Value::Text(blaze_own::String::from_str_in(self.label(), alloc))
    }
}

impl<A: Allocator + Clone> FromValue<A> for WitnessKind {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let kinds = [Self::EffectCall, Self::Counterexample, Self::Capability, Self::Origin, Self::Note];
        let index = c.one_of(&kinds.map(Self::label))?;
        kinds.get(index).copied().ok_or_else(|| c.invalid("WitnessKind", &"unknown kind"))
    }
}

impl<A: Allocator + Clone> ToValue<A> for WitnessStep {
    fn to_value(&self, alloc: A) -> Value<A> {
        let a = || alloc.clone();
        map_of([("at", self.at.to_value(a())), ("kind", self.kind.to_value(a())), ("detail", self.detail.to_value(a()))], a())
    }
}

impl<A: Allocator + Clone> FromValue<A> for WitnessStep {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| Ok(Self { at: f.take_opt("at")?, kind: f.take("kind")?, detail: f.take("detail")? }))
    }
}

impl<A: Allocator + Clone> ToValue<A> for WitnessChain {
    fn to_value(&self, alloc: A) -> Value<A> {
        map_of([("steps", self.steps.to_value(alloc.clone())), ("summary", self.summary.to_value(alloc.clone()))], alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for WitnessChain {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| Ok(Self { steps: f.take("steps")?, summary: f.take_opt("summary")? }))
    }
}

impl<A: Allocator + Clone> ToValue<A> for PatchEdit {
    fn to_value(&self, alloc: A) -> Value<A> {
        let a = || alloc.clone();
        map_of(
            [
                ("end", self.end().to_value(a())),
                ("path", self.path().to_value(a())),
                ("with", self.with().to_value(a())),
                ("start", self.start().to_value(a())),
                ("reason", self.reason().to_value(a())),
                ("replace", self.replace().to_value(a())),
            ],
            a(),
        )
    }
}

impl<A: Allocator + Clone> FromValue<A> for PatchEdit {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        c.fields(|f| {
            Self::new(
                f.take::<String>("path")?,
                f.take("start")?,
                f.take("end")?,
                f.take::<String>("replace")?,
                f.take::<String>("with")?,
                f.take::<String>("reason")?,
            )
            .map_err(|error| c.invalid("PatchEdit", &error))
        })
    }
}

impl<A: Allocator + Clone> ToValue<A> for Fix {
    fn to_value(&self, alloc: A) -> Value<A> {
        let a = || alloc.clone();
        map_fields(
            [
                ("note", Some(self.note.to_value(a()))),
                ("lines", Some(self.lines.to_value(a()))),
                ("patches", (!self.patches.is_empty()).then(|| self.patches.to_value(a()))),
            ],
            a(),
        )
    }
}

impl<A: Allocator + Clone> FromValue<A> for Fix {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Fix, ShapeError<A>> {
        c.fields(|f| {
            let fix = Fix {
                note: f.take_opt("note")?,
                lines: f.take("lines")?,
                patches: f.take_opt("patches")?.unwrap_or_default(),
            };
            PatchEdit::validate_group(fix.patches()).map_err(|error| c.invalid("Fix", &error))?;
            Ok(fix)
        })
    }
}

impl<A: Allocator + Clone> ToValue<A> for Blocks {
    fn to_value(&self, alloc: A) -> Value<A> {
        let a = || alloc.clone();
        map_of(
            [
                ("all", self.all.to_value(a())),
                ("what", self.what.to_value(a())),
                ("count", self.count.to_value(a())),
                ("notable", self.notable.to_value(a())),
            ],
            a(),
        )
    }
}

impl<A: Allocator + Clone> FromValue<A> for Blocks {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Blocks, ShapeError<A>> {
        c.fields(|f| {
            Ok(Blocks { all: f.take("all")?, what: f.take("what")?, count: f.take("count")?, notable: f.take("notable")? })
        })
    }
}

impl<A: Allocator + Clone> ToValue<A> for Report {
    fn to_value(&self, alloc: A) -> Value<A> {
        let scratch = blaze_own::Erased::new(&alloc);
        // The root and each split become blaze_data::Value::List, which owns its allocator.
        let mut finished = blaze_own::Vec::new_in(alloc.clone());
        for (visit, report, depth) in self.walk(scratch.handle()) {
            if let crate::Visit::Leave = visit {
                if depth == 0 {
                    break;
                }
                // Each completed subtree leaves one value, so this report owns the
                // last causes.len() values, already in the order they were declared.
                let causes = finished.split_off(finished.len().saturating_sub(report.causes.len()));
                let value = report.value_with_causes(Value::List(causes), alloc.clone());
                finished.push(value);
            }
        }
        // The remaining values are precisely the root's immediate causes.
        self.value_with_causes(Value::List(finished), alloc)
    }
}

impl Report {
    fn value_with_causes<A: Allocator + Clone>(&self, causes: Value<A>, alloc: A) -> Value<A> {
        let a = || alloc.clone();
        map_fields(
            [
                ("at", Some(self.at.to_value(a()))),
                ("log", Some(self.log.to_value(a()))),
                ("rule", Some(self.rule.to_value(a()))),
                ("facts", Some(self.facts.to_value(a()))),
                ("fixes", Some(self.fixes.to_value(a()))),
                ("blocks", Some(self.blocks.to_value(a()))),
                ("causes", Some(causes)),
                ("witness", self.witness.as_ref().map(|w| w.to_value(a()))),
                ("headline", Some(self.headline.to_value(a()))),
                ("severity", Some(self.severity.to_value(a()))),
            ],
            a(),
        )
    }
}

impl<A: Allocator + Clone> FromValue<A> for Report {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Report, ShapeError<A>> {
        // A cursor may come from a reader with a larger depth budget. Bound both
        // decoding and the returned Report's recursive drop. Each level opens a
        // report map and its causes list, even when the list is empty.
        read_report(c, blaze_json::Limits::SHIPPED.most_depth / 2)
    }
}

fn read_report<A: Allocator + Clone>(c: &Cursor<'_, '_, A>, remaining: usize) -> Result<Report, ShapeError<A>> {
    if remaining == 0 {
        return Err(c.invalid("Report", &"cause nesting exceeds the report depth limit"));
    }
    c.fields(|f| {
        Ok(Report {
            at: f.take_opt("at")?,
            log: f.take_opt("log")?,
            rule: f.take_opt("rule")?,
            facts: f.take("facts")?,
            fixes: f.take("fixes")?,
            blocks: f.take_opt("blocks")?,
            causes: {
                // Grow only for validated children, not the untrusted list length.
                let mut causes = Vec::new();
                f.cursor("causes")?.each(|item| {
                    causes.push(read_report(&item, remaining - 1)?);
                    Ok::<(), ShapeError<A>>(())
                })?;
                causes
            },
            witness: f.take_opt("witness")?,
            headline: f.take("headline")?,
            severity: f.take("severity")?,
        })
    })
}
