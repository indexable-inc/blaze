//! Typed 2040 component / program abstraction (`bstd::program`): structured typed inputs and
//! outputs with zero `stdout` inside, zero-copy typed composition ([`Pipeline`]), self-describing
//! [`ProgramSchema`], and a dual-mode CLI edge adapter ([`run_edge`]).
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`:
//! - **Zero `stdout` inside components:** every [`TypedProgram`] maps a typed `Input` directly to
//!   a typed `Output` (or typed `Error`). Composing `a.pipe(b)` passes `A::Output` straight into
//!   `B::Input` by value in memory with zero serialization, zero formatting, and zero string
//!   parsing, while merging both stages' [`ProgramSchema`]s (including the union of declared
//!   capabilities).
//! - **Self-describing schemas (zero MCP/OpenAPI boilerplate):** [`ProgramSchema`] carries name,
//!   docs, typed [`FieldSpec`] inputs/outputs, and [`CapabilitySpec`] requirements, rendering
//!   deterministically to `blaze-tab`, compact RFC 8259 JSON, plain human tables, or
//!   [`blaze_data::Value`].
//! - **Dual-mode edge adapter:** [`run_edge`] decodes edge bytes (from `bash`/`zsh` pipes) via
//!   [`EdgeDecode`], executes [`TypedProgram::run`], and encodes the typed result via [`EdgeEncode`]
//!   into [`EdgeFormat::BlazeTab`], [`EdgeFormat::Json`], or [`EdgeFormat::Plain`]. Calling
//!   [`TypedProgram::run`] directly from `blaze-shell`, `blaze-repl`, or `ix` bypasses encoding
//!   completely.

#![blaze::sans_io]
#![forbid(unsafe_code)]

use alloc::borrow::Cow;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::alloc::Allocator;
use core::fmt;

use blaze_data::{Map as DataMap, Value};
use blaze_own::{String as OwnString, Vec as OwnVec};

use crate::tab::{is_bare_key, is_bare_value};

// ============================================================================
// Self-Describing Program Metadata (`ProgramSchema`, `FieldSpec`, `CapabilitySpec`)
// ============================================================================

/// Canonical capability kind declared by a [`TypedProgram`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CapabilityKind {
    /// Pure deterministic computation requiring no external capability.
    Pure,
    /// Read-only access to a filesystem or VFS namespace.
    FsRead,
    /// Read-write mutation access to a filesystem or VFS namespace.
    FsWrite,
    /// Network client or listener access.
    Net,
    /// Explicit clock / wall-time access.
    Clock,
    /// Seeded or cryptographic randomness access.
    Rng,
    /// Block volume / structured storage access.
    Storage,
    /// Child process or actor spawning authority.
    Spawn,
    /// Environment or configuration read access.
    Env,
}

impl CapabilityKind {
    /// Canonical lowercase snake_case identifier for wire and schema output.
    #[inline]
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            CapabilityKind::Pure => "pure",
            CapabilityKind::FsRead => "fs_read",
            CapabilityKind::FsWrite => "fs_write",
            CapabilityKind::Net => "net",
            CapabilityKind::Clock => "clock",
            CapabilityKind::Rng => "rng",
            CapabilityKind::Storage => "storage",
            CapabilityKind::Spawn => "spawn",
            CapabilityKind::Env => "env",
        }
    }
}

impl fmt::Display for CapabilityKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// One capability requirement declared in a [`ProgramSchema`].
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CapabilitySpec {
    pub kind: CapabilityKind,
    pub scope: Cow<'static, str>,
}

impl CapabilitySpec {
    /// Declares an unscoped capability requirement.
    #[inline]
    #[must_use]
    pub const fn new(kind: CapabilityKind) -> Self {
        Self { kind, scope: Cow::Borrowed("") }
    }

    /// Declares a capability requirement narrowed to a documented `scope` (e.g. `"work/"`).
    #[inline]
    #[must_use]
    pub const fn scoped(kind: CapabilityKind, scope: &'static str) -> Self {
        Self { kind, scope: Cow::Borrowed(scope) }
    }
}

/// Typed field descriptor for one input or output field in a [`ProgramSchema`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct FieldSpec {
    pub name: Cow<'static, str>,
    pub type_name: Cow<'static, str>,
    pub required: bool,
    pub doc: Cow<'static, str>,
}

impl FieldSpec {
    /// Constructs a required field descriptor with static metadata (zero allocation).
    #[inline]
    #[must_use]
    pub const fn required(
        name: &'static str,
        type_name: &'static str,
        doc: &'static str,
    ) -> Self {
        Self {
            name: Cow::Borrowed(name),
            type_name: Cow::Borrowed(type_name),
            required: true,
            doc: Cow::Borrowed(doc),
        }
    }

    /// Constructs an optional field descriptor with static metadata (zero allocation).
    #[inline]
    #[must_use]
    pub const fn optional(
        name: &'static str,
        type_name: &'static str,
        doc: &'static str,
    ) -> Self {
        Self {
            name: Cow::Borrowed(name),
            type_name: Cow::Borrowed(type_name),
            required: false,
            doc: Cow::Borrowed(doc),
        }
    }
}

/// Self-describing metadata for any [`TypedProgram`].
///
/// Renders deterministically to `blaze-tab`, compact RFC 8259 JSON, plain human text, or
/// [`blaze_data::Value`], eliminating manual MCP/OpenAPI schema wrappers.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ProgramSchema {
    pub name: Cow<'static, str>,
    pub doc: Cow<'static, str>,
    pub inputs: Cow<'static, [FieldSpec]>,
    pub outputs: Cow<'static, [FieldSpec]>,
    pub capabilities: Cow<'static, [CapabilitySpec]>,
}

impl ProgramSchema {
    /// Constructs a zero-allocation static [`ProgramSchema`].
    #[inline]
    #[must_use]
    pub const fn static_schema(
        name: &'static str,
        doc: &'static str,
        inputs: &'static [FieldSpec],
        outputs: &'static [FieldSpec],
        capabilities: &'static [CapabilitySpec],
    ) -> Self {
        Self {
            name: Cow::Borrowed(name),
            doc: Cow::Borrowed(doc),
            inputs: Cow::Borrowed(inputs),
            outputs: Cow::Borrowed(outputs),
            capabilities: Cow::Borrowed(capabilities),
        }
    }

    /// Constructs a [`ProgramSchema`] directly from a slice of [`CapabilityKind`]s.
    #[must_use]
    pub fn from_kinds(
        name: &'static str,
        doc: &'static str,
        inputs: &'static [FieldSpec],
        outputs: &'static [FieldSpec],
        capabilities: &[CapabilityKind],
    ) -> Self {
        let specs: Vec<CapabilitySpec> =
            capabilities.iter().copied().map(CapabilitySpec::new).collect();
        Self {
            name: Cow::Borrowed(name),
            doc: Cow::Borrowed(doc),
            inputs: Cow::Borrowed(inputs),
            outputs: Cow::Borrowed(outputs),
            capabilities: Cow::Owned(specs),
        }
    }

    /// Returns the sorted, deduplicated list of [`CapabilityKind`]s declared by this schema.
    #[must_use]
    pub fn capability_kinds(&self) -> Vec<CapabilityKind> {
        let mut set = BTreeSet::new();
        for cap in self.capabilities.iter() {
            set.insert(cap.kind);
        }
        set.into_iter().collect()
    }

    /// Computes the merged [`ProgramSchema`] for a composed [`Pipeline`] (`first | second`):
    /// takes `first`'s inputs, `second`'s outputs, and the canonical union of their declared
    /// capabilities (dropping redundant [`CapabilityKind::Pure`] whenever any effectful capability
    /// is present).
    #[must_use]
    pub fn merge_pipeline(first: &ProgramSchema, second: &ProgramSchema) -> ProgramSchema {
        let mut merged_caps: BTreeSet<CapabilitySpec> = BTreeSet::new();
        for cap in first.capabilities.iter() {
            merged_caps.insert(cap.clone());
        }
        for cap in second.capabilities.iter() {
            merged_caps.insert(cap.clone());
        }
        let has_non_pure = merged_caps.iter().any(|c| c.kind != CapabilityKind::Pure);
        if has_non_pure {
            merged_caps.retain(|c| c.kind != CapabilityKind::Pure);
        }

        ProgramSchema {
            name: Cow::Owned(format!("{} | {}", first.name, second.name)),
            doc: Cow::Owned(format!("Pipeline composing `{}` into `{}`", first.name, second.name)),
            inputs: first.inputs.clone(),
            outputs: second.outputs.clone(),
            capabilities: Cow::Owned(merged_caps.into_iter().collect()),
        }
    }

    /// Converts this schema into a format-neutral [`blaze_data::Value`] in `alloc`.
    #[must_use]
    pub fn to_value<A: Allocator + Clone>(&self, alloc: A) -> Value<A> {
        let mk_str = |s: &str| OwnString::from_str_in(s, alloc.clone());

        let mut inputs_list = OwnVec::with_capacity_in(self.inputs.len(), alloc.clone());
        for field in self.inputs.iter() {
            inputs_list.push(field_to_value(field, alloc.clone()));
        }

        let mut outputs_list = OwnVec::with_capacity_in(self.outputs.len(), alloc.clone());
        for field in self.outputs.iter() {
            outputs_list.push(field_to_value(field, alloc.clone()));
        }

        let mut caps_list = OwnVec::with_capacity_in(self.capabilities.len(), alloc.clone());
        for cap in self.capabilities.iter() {
            let mut cm = DataMap::new_in(alloc.clone());
            cm.insert(mk_str("kind"), Value::Text(mk_str(cap.kind.as_str())));
            cm.insert(mk_str("scope"), Value::Text(mk_str(cap.scope.as_ref())));
            caps_list.push(Value::Map(cm));
        }

        let mut root = DataMap::new_in(alloc.clone());
        root.insert(mk_str("name"), Value::Text(mk_str(self.name.as_ref())));
        root.insert(mk_str("doc"), Value::Text(mk_str(self.doc.as_ref())));
        root.insert(mk_str("inputs"), Value::List(inputs_list));
        root.insert(mk_str("outputs"), Value::List(outputs_list));
        root.insert(mk_str("capabilities"), Value::List(caps_list));
        Value::Map(root)
    }

    /// Renders this schema deterministically as canonical `blaze-tab` text.
    #[must_use]
    pub fn render_blaze_tab(&self) -> String {
        let mut out = String::new();
        out.push_str("{name: ");
        write_tab_value_str(&mut out, self.name.as_ref());
        out.push_str(" doc: ");
        write_tab_value_str(&mut out, self.doc.as_ref());
        out.push_str(" inputs: ");
        write_fields_tab(&mut out, self.inputs.as_ref());
        out.push_str(" outputs: ");
        write_fields_tab(&mut out, self.outputs.as_ref());
        out.push_str(" capabilities: ");
        write_caps_tab(&mut out, self.capabilities.as_ref());
        out.push('}');
        out
    }

    /// Renders this schema deterministically as compact RFC 8259 JSON (sorted object keys).
    #[must_use]
    pub fn render_json(&self) -> String {
        let mut out = String::new();
        out.push_str("{\"capabilities\":[");
        for (i, cap) in self.capabilities.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"kind\":");
            write_json_str(&mut out, cap.kind.as_str());
            out.push_str(",\"scope\":");
            write_json_str(&mut out, cap.scope.as_ref());
            out.push('}');
        }
        out.push_str("],\"doc\":");
        write_json_str(&mut out, self.doc.as_ref());
        out.push_str(",\"inputs\":");
        write_fields_json(&mut out, self.inputs.as_ref());
        out.push_str(",\"name\":");
        write_json_str(&mut out, self.name.as_ref());
        out.push_str(",\"outputs\":");
        write_fields_json(&mut out, self.outputs.as_ref());
        out.push('}');
        out
    }

    /// Renders this schema as a readable plain-text summary for human terminals.
    #[must_use]
    pub fn render_plain(&self) -> String {
        let mut out = String::new();
        out.push_str("program: ");
        out.push_str(self.name.as_ref());
        out.push('\n');
        if !self.doc.is_empty() {
            out.push_str("doc: ");
            out.push_str(self.doc.as_ref());
            out.push('\n');
        }
        out.push_str("capabilities:");
        if self.capabilities.is_empty() {
            out.push_str(" none\n");
        } else {
            for cap in self.capabilities.iter() {
                out.push(' ');
                out.push_str(cap.kind.as_str());
                if !cap.scope.is_empty() {
                    out.push('(');
                    out.push_str(cap.scope.as_ref());
                    out.push(')');
                }
            }
            out.push('\n');
        }
        if !self.inputs.is_empty() {
            out.push_str("inputs:\n");
            let rows: Vec<Vec<String>> = self
                .inputs
                .iter()
                .map(|f| {
                    alloc::vec![
                        String::from(f.name.as_ref()),
                        String::from(f.type_name.as_ref()),
                        String::from(if f.required { "required" } else { "optional" }),
                        String::from(f.doc.as_ref()),
                    ]
                })
                .collect();
            out.push_str(&render_plain_table(&["name", "type", "mode", "doc"], &rows));
        }
        if !self.outputs.is_empty() {
            out.push_str("outputs:\n");
            let rows: Vec<Vec<String>> = self
                .outputs
                .iter()
                .map(|f| {
                    alloc::vec![
                        String::from(f.name.as_ref()),
                        String::from(f.type_name.as_ref()),
                        String::from(if f.required { "required" } else { "optional" }),
                        String::from(f.doc.as_ref()),
                    ]
                })
                .collect();
            out.push_str(&render_plain_table(&["name", "type", "mode", "doc"], &rows));
        }
        out
    }

    /// Renders this schema in the requested [`EdgeFormat`].
    #[must_use]
    pub fn render(&self, format: EdgeFormat) -> String {
        match format {
            EdgeFormat::BlazeTab => self.render_blaze_tab(),
            EdgeFormat::Json => self.render_json(),
            EdgeFormat::Plain => self.render_plain(),
        }
    }
}

fn field_to_value<A: Allocator + Clone>(field: &FieldSpec, alloc: A) -> Value<A> {
    let mk_str = |s: &str| OwnString::from_str_in(s, alloc.clone());
    let mut m = DataMap::new_in(alloc.clone());
    m.insert(mk_str("name"), Value::Text(mk_str(field.name.as_ref())));
    m.insert(mk_str("type"), Value::Text(mk_str(field.type_name.as_ref())));
    m.insert(mk_str("required"), Value::Bool(field.required));
    m.insert(mk_str("doc"), Value::Text(mk_str(field.doc.as_ref())));
    Value::Map(m)
}

fn write_fields_tab(out: &mut String, fields: &[FieldSpec]) {
    if fields.is_empty() {
        out.push_str("[]");
        return;
    }
    out.push_str("[[name type required doc];");
    for field in fields {
        out.push_str(" [");
        write_tab_value_str(out, field.name.as_ref());
        out.push(' ');
        write_tab_value_str(out, field.type_name.as_ref());
        out.push(' ');
        out.push_str(if field.required { "true" } else { "false" });
        out.push(' ');
        write_tab_value_str(out, field.doc.as_ref());
        out.push(']');
    }
    out.push(']');
}

fn write_caps_tab(out: &mut String, caps: &[CapabilitySpec]) {
    if caps.is_empty() {
        out.push_str("[]");
        return;
    }
    out.push_str("[[kind scope];");
    for cap in caps {
        out.push_str(" [");
        write_tab_value_str(out, cap.kind.as_str());
        out.push(' ');
        write_tab_value_str(out, cap.scope.as_ref());
        out.push(']');
    }
    out.push(']');
}

fn write_fields_json(out: &mut String, fields: &[FieldSpec]) {
    out.push('[');
    for (i, field) in fields.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"doc\":");
        write_json_str(out, field.doc.as_ref());
        out.push_str(",\"name\":");
        write_json_str(out, field.name.as_ref());
        out.push_str(",\"required\":");
        out.push_str(if field.required { "true" } else { "false" });
        out.push_str(",\"type\":");
        write_json_str(out, field.type_name.as_ref());
        out.push('}');
    }
    out.push(']');
}

// ============================================================================
// Core Typed Program & Zero-Copy Composition (`TypedProgram`, `Pipeline`)
// ============================================================================

/// A typed 2040 component / program: zero `stdout` inside, explicit typed `Input`/`Output`/`Error`,
/// self-describing [`ProgramSchema`], and zero-copy `.pipe(next)` composition.
pub trait TypedProgram {
    type Input;
    type Output;
    type Error;

    /// Returns the self-describing schema for this component.
    fn schema() -> ProgramSchema;

    /// Executes the component directly on typed values with zero serialization.
    fn run(&mut self, input: Self::Input) -> Result<Self::Output, Self::Error>;

    /// Zero-copy typed pipeline composition: passes `self`'s `Output` straight into `next`'s
    /// `Input` in memory with zero serialization and merges both schemas.
    #[inline]
    fn pipe<B>(self, next: B) -> Pipeline<Self, B>
    where
        Self: Sized,
        B: TypedProgram<Input = Self::Output>,
    {
        Pipeline::new(self, next)
    }
}

/// Lossless error union returned by a composed [`Pipeline<A, B>`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum PipelineError<EA, EB> {
    /// Failure returned by the first (upstream) stage.
    First(EA),
    /// Failure returned by the second (downstream) stage.
    Second(EB),
}

impl<EA: fmt::Display, EB: fmt::Display> fmt::Display for PipelineError<EA, EB> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PipelineError::First(err) => write!(f, "pipeline stage 1 failed: {err}"),
            PipelineError::Second(err) => write!(f, "pipeline stage 2 failed: {err}"),
        }
    }
}

impl<EA: core::error::Error, EB: core::error::Error> core::error::Error for PipelineError<EA, EB> {}

/// Zero-copy typed composition of two [`TypedProgram`]s where `A::Output == B::Input`.
///
/// Implements [`TypedProgram`] itself, so arbitrarily long pipelines (`a.pipe(b).pipe(c)`) run
/// in-memory with zero serialization, zero `stdout`, and automatically unioned capabilities.
#[derive(Clone, Debug)]
pub struct Pipeline<A, B> {
    first: A,
    second: B,
}

impl<A, B> Pipeline<A, B> {
    /// Composes `first` and `second` into one typed pipeline.
    #[inline]
    #[must_use]
    pub const fn new(first: A, second: B) -> Self {
        Self { first, second }
    }

    /// Borrows the upstream stage.
    #[inline]
    #[must_use]
    pub const fn first(&self) -> &A {
        &self.first
    }

    /// Borrows the downstream stage.
    #[inline]
    #[must_use]
    pub const fn second(&self) -> &B {
        &self.second
    }

    /// Consumes the pipeline and returns its two stages.
    #[inline]
    #[must_use]
    pub fn into_parts(self) -> (A, B) {
        (self.first, self.second)
    }
}

impl<A, B> TypedProgram for Pipeline<A, B>
where
    A: TypedProgram,
    B: TypedProgram<Input = A::Output>,
{
    type Input = A::Input;
    type Output = B::Output;
    type Error = PipelineError<A::Error, B::Error>;

    fn schema() -> ProgramSchema {
        ProgramSchema::merge_pipeline(&A::schema(), &B::schema())
    }

    #[inline]
    fn run(&mut self, input: Self::Input) -> Result<Self::Output, Self::Error> {
        let mid = self.first.run(input).map_err(PipelineError::First)?;
        self.second.run(mid).map_err(PipelineError::Second)
    }
}

// ============================================================================
// Dual-Mode CLI Edge Adapter (`EdgeFormat`, `EdgeDecode`, `EdgeEncode`, `run_edge`)
// ============================================================================

/// Wire/text format spoken at the process edge (for `bash`/`zsh` interoperability).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum EdgeFormat {
    /// LLM-first tabular `blaze-tab` format (compact, lossless, schema-factored).
    BlazeTab,
    /// Compact RFC 8259 JSON.
    Json,
    /// Human-readable plain text or aligned ASCII table.
    Plain,
}

impl EdgeFormat {
    /// Canonical format flag name (`"blaze-tab"`, `"json"`, `"plain"`).
    #[inline]
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            EdgeFormat::BlazeTab => "blaze-tab",
            EdgeFormat::Json => "json",
            EdgeFormat::Plain => "plain",
        }
    }

    /// Parses a CLI format flag name (`"blaze-tab"` / `"tab"`, `"json"`, `"plain"`).
    #[must_use]
    pub fn parse_name(raw: &str) -> Option<Self> {
        match raw {
            "blaze-tab" | "tab" => Some(EdgeFormat::BlazeTab),
            "json" => Some(EdgeFormat::Json),
            "plain" => Some(EdgeFormat::Plain),
            _ => None,
        }
    }
}

impl fmt::Display for EdgeFormat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Typed error returned when decoding edge bytes into a [`TypedProgram::Input`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum EdgeDecodeError {
    /// Input bytes were not valid UTF-8.
    InvalidUtf8,
    /// Syntax error while parsing the selected [`EdgeFormat`].
    Syntax(String),
    /// A required input field was omitted.
    MissingField(&'static str),
    /// A field value failed type or domain validation.
    InvalidField { field: &'static str, detail: String },
    /// The selected [`EdgeFormat`] is unsupported by this input type.
    UnsupportedFormat(EdgeFormat),
}

impl fmt::Display for EdgeDecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EdgeDecodeError::InvalidUtf8 => f.write_str("edge decode: input is not valid UTF-8"),
            EdgeDecodeError::Syntax(msg) => write!(f, "edge decode syntax error: {msg}"),
            EdgeDecodeError::MissingField(field) => {
                write!(f, "edge decode: missing required field `{field}`")
            }
            EdgeDecodeError::InvalidField { field, detail } => {
                write!(f, "edge decode: invalid field `{field}`: {detail}")
            }
            EdgeDecodeError::UnsupportedFormat(fmt_kind) => {
                write!(f, "edge decode: unsupported format `{fmt_kind}`")
            }
        }
    }
}

impl core::error::Error for EdgeDecodeError {}

/// Typed error returned when encoding a [`TypedProgram::Output`] for the process edge.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum EdgeEncodeError {
    /// The selected [`EdgeFormat`] is unsupported by this output type.
    UnsupportedFormat(EdgeFormat),
    /// Encoding failed with a descriptive reason.
    Message(String),
}

impl fmt::Display for EdgeEncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EdgeEncodeError::UnsupportedFormat(fmt_kind) => {
                write!(f, "edge encode: unsupported format `{fmt_kind}`")
            }
            EdgeEncodeError::Message(msg) => write!(f, "edge encode failed: {msg}"),
        }
    }
}

impl core::error::Error for EdgeEncodeError {}

/// Lossless error union returned by [`run_edge`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum EdgeError<E> {
    /// Failed to decode edge input bytes into `P::Input`.
    Decode(EdgeDecodeError),
    /// The underlying [`TypedProgram::run`] returned an error.
    Program(E),
    /// Failed to encode `P::Output` into the requested [`EdgeFormat`].
    Encode(EdgeEncodeError),
}

impl<E: fmt::Display> fmt::Display for EdgeError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EdgeError::Decode(err) => fmt::Display::fmt(err, f),
            EdgeError::Program(err) => write!(f, "program failed: {err}"),
            EdgeError::Encode(err) => fmt::Display::fmt(err, f),
        }
    }
}

impl<E: core::error::Error> core::error::Error for EdgeError<E> {}

/// Lightweight trait decoding edge bytes (e.g. from `stdin`) into a [`TypedProgram::Input`].
pub trait EdgeDecode: Sized {
    fn decode_edge(bytes: &[u8], format: EdgeFormat) -> Result<Self, EdgeDecodeError>;
}

/// Lightweight trait encoding a [`TypedProgram::Output`] into an [`EdgeFormat`] text response.
pub trait EdgeEncode {
    fn encode_edge(&self, format: EdgeFormat) -> Result<String, EdgeEncodeError>;
}

/// Runs any [`TypedProgram`] at a text/CLI process boundary (`stdin` bytes -> typed `Input` ->
/// `program.run` -> encoded `blaze-tab` / JSON / plain output).
///
/// Direct callers inside `blaze-shell`, `blaze-repl`, or `ix` call [`TypedProgram::run`] directly
/// and pay zero encoding or decoding cost.
pub fn run_edge<P>(
    program: &mut P,
    stdin: &[u8],
    in_format: EdgeFormat,
    out_format: EdgeFormat,
) -> Result<String, EdgeError<P::Error>>
where
    P: TypedProgram,
    P::Input: EdgeDecode,
    P::Output: EdgeEncode,
{
    let input = P::Input::decode_edge(stdin, in_format).map_err(EdgeError::Decode)?;
    let output = program.run(input).map_err(EdgeError::Program)?;
    output.encode_edge(out_format).map_err(EdgeError::Encode)
}

/// Convenience form of [`run_edge`] using the same [`EdgeFormat`] for both input and output.
pub fn run_edge_same<P>(
    program: &mut P,
    stdin: &[u8],
    format: EdgeFormat,
) -> Result<String, EdgeError<P::Error>>
where
    P: TypedProgram,
    P::Input: EdgeDecode,
    P::Output: EdgeEncode,
{
    run_edge(program, stdin, format, format)
}

// ============================================================================
// Built-In Primitive Edge Codecs & Deterministic Formatting/Parsing Helpers
// ============================================================================

impl EdgeDecode for () {
    fn decode_edge(bytes: &[u8], _format: EdgeFormat) -> Result<Self, EdgeDecodeError> {
        let text = core::str::from_utf8(bytes).map_err(|_| EdgeDecodeError::InvalidUtf8)?;
        let trimmed = text.trim();
        if trimmed.is_empty() || trimmed == "null" || trimmed == "{}" {
            Ok(())
        } else {
            Err(EdgeDecodeError::Syntax(format!(
                "expected empty input, `null`, or `{{}}` for unit input, found `{trimmed}`"
            )))
        }
    }
}

impl EdgeEncode for () {
    fn encode_edge(&self, format: EdgeFormat) -> Result<String, EdgeEncodeError> {
        match format {
            EdgeFormat::BlazeTab | EdgeFormat::Json => Ok(String::from("null")),
            EdgeFormat::Plain => Ok(String::new()),
        }
    }
}

impl EdgeDecode for String {
    fn decode_edge(bytes: &[u8], format: EdgeFormat) -> Result<Self, EdgeDecodeError> {
        let text = core::str::from_utf8(bytes).map_err(|_| EdgeDecodeError::InvalidUtf8)?;
        match format {
            EdgeFormat::Plain => Ok(String::from(text.trim_end_matches(['\r', '\n']))),
            EdgeFormat::Json => {
                let mut cur = Cursor::new(text);
                cur.skip_ws();
                let val = cur.parse_json_string()?;
                cur.skip_ws();
                if !cur.is_eof() {
                    return Err(EdgeDecodeError::Syntax(String::from(
                        "trailing characters after JSON string",
                    )));
                }
                Ok(val)
            }
            EdgeFormat::BlazeTab => {
                let mut cur = Cursor::new(text);
                cur.skip_tab_ws();
                let val = cur.parse_tab_scalar()?;
                cur.skip_tab_ws();
                if !cur.is_eof() {
                    return Err(EdgeDecodeError::Syntax(String::from(
                        "trailing characters after blaze-tab string",
                    )));
                }
                Ok(val)
            }
        }
    }
}

impl EdgeEncode for String {
    fn encode_edge(&self, format: EdgeFormat) -> Result<String, EdgeEncodeError> {
        let mut out = String::new();
        match format {
            EdgeFormat::BlazeTab => write_tab_value_str(&mut out, self.as_str()),
            EdgeFormat::Json => write_json_str(&mut out, self.as_str()),
            EdgeFormat::Plain => out.push_str(self.as_str()),
        }
        Ok(out)
    }
}

impl EdgeDecode for u64 {
    fn decode_edge(bytes: &[u8], _format: EdgeFormat) -> Result<Self, EdgeDecodeError> {
        let text = core::str::from_utf8(bytes).map_err(|_| EdgeDecodeError::InvalidUtf8)?;
        text.trim()
            .parse::<u64>()
            .map_err(|_| EdgeDecodeError::Syntax(format!("invalid u64 literal `{}`", text.trim())))
    }
}

impl EdgeEncode for u64 {
    fn encode_edge(&self, _format: EdgeFormat) -> Result<String, EdgeEncodeError> {
        Ok(format!("{self}"))
    }
}

impl EdgeDecode for i64 {
    fn decode_edge(bytes: &[u8], _format: EdgeFormat) -> Result<Self, EdgeDecodeError> {
        let text = core::str::from_utf8(bytes).map_err(|_| EdgeDecodeError::InvalidUtf8)?;
        text.trim()
            .parse::<i64>()
            .map_err(|_| EdgeDecodeError::Syntax(format!("invalid i64 literal `{}`", text.trim())))
    }
}

impl EdgeEncode for i64 {
    fn encode_edge(&self, _format: EdgeFormat) -> Result<String, EdgeEncodeError> {
        Ok(format!("{self}"))
    }
}

impl EdgeDecode for bool {
    fn decode_edge(bytes: &[u8], _format: EdgeFormat) -> Result<Self, EdgeDecodeError> {
        let text = core::str::from_utf8(bytes).map_err(|_| EdgeDecodeError::InvalidUtf8)?;
        match text.trim() {
            "true" => Ok(true),
            "false" => Ok(false),
            other => Err(EdgeDecodeError::Syntax(format!("invalid bool literal `{other}`"))),
        }
    }
}

impl EdgeEncode for bool {
    fn encode_edge(&self, _format: EdgeFormat) -> Result<String, EdgeEncodeError> {
        Ok(String::from(if *self { "true" } else { "false" }))
    }
}

impl EdgeEncode for ProgramSchema {
    fn encode_edge(&self, format: EdgeFormat) -> Result<String, EdgeEncodeError> {
        Ok(self.render(format))
    }
}

const HEX_LOWER: [char; 16] = [
    '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f',
];

fn hex_nibble(nibble: u8) -> char {
    HEX_LOWER.get(usize::from(nibble & 0x0F)).copied().unwrap_or('0')
}

/// Appends `s` as an RFC 8259 double-quoted JSON string into `out`.
pub fn write_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0C}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if u32::from(c) < 0x20 => {
                if let Ok(byte) = u8::try_from(u32::from(c)) {
                    out.push_str("\\u00");
                    out.push(hex_nibble(byte >> 4));
                    out.push(hex_nibble(byte & 0x0F));
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Appends `s` as a canonical `blaze-tab` text value (bare when unambiguous, quoted otherwise).
pub fn write_tab_value_str(out: &mut String, s: &str) {
    if is_bare_value(s) {
        out.push_str(s);
        return;
    }
    write_tab_quoted(out, s);
}

/// Appends `s` as a canonical `blaze-tab` map key / column name (bare when unambiguous, quoted
/// otherwise).
pub fn write_tab_key_str(out: &mut String, s: &str) {
    if is_bare_key(s) {
        out.push_str(s);
        return;
    }
    write_tab_quoted(out, s);
}

fn write_tab_quoted(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            c if u32::from(c) < 0x20 => {
                if let Ok(byte) = u8::try_from(u32::from(c)) {
                    out.push_str("\\u{");
                    if byte >= 0x10 {
                        out.push(hex_nibble(byte >> 4));
                    }
                    out.push(hex_nibble(byte & 0x0F));
                    out.push('}');
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Renders an aligned, human-readable plain ASCII table with header and separator rows.
#[must_use]
pub fn render_plain_table(headers: &[&str], rows: &[Vec<String>]) -> String {
    let mut widths: Vec<usize> = headers.iter().map(|h| h.chars().count()).collect();
    for row in rows {
        for (i, cell) in row.iter().enumerate() {
            if let Some(w) = widths.get_mut(i) {
                let cell_w = cell.chars().count();
                if cell_w > *w {
                    *w = cell_w;
                }
            }
        }
    }

    let mut out = String::new();
    for (i, header) in headers.iter().enumerate() {
        if i > 0 {
            out.push_str("  ");
        }
        out.push_str(header);
        if i + 1 < headers.len()
            && let Some(&w) = widths.get(i)
        {
            let pad = w.saturating_sub(header.chars().count());
            for _ in 0..pad {
                out.push(' ');
            }
        }
    }
    out.push('\n');

    for (i, &w) in widths.iter().enumerate() {
        if i > 0 {
            out.push_str("  ");
        }
        for _ in 0..w.max(1) {
            out.push('-');
        }
    }
    out.push('\n');

    for row in rows {
        for (i, cell) in row.iter().enumerate() {
            if i > 0 {
                out.push_str("  ");
            }
            out.push_str(cell.as_str());
            if i + 1 < headers.len()
                && let Some(&w) = widths.get(i)
            {
                let pad = w.saturating_sub(cell.chars().count());
                for _ in 0..pad {
                    out.push(' ');
                }
            }
        }
        out.push('\n');
    }
    out
}

/// Parses a flat key-value record from `bytes` in any [`EdgeFormat`]:
/// - [`EdgeFormat::BlazeTab`]: `{key: val key2: "quoted"}` (optional commas, `#` comments)
/// - [`EdgeFormat::Json`]: `{"key": "val", "key2": 123}`
/// - [`EdgeFormat::Plain`]: line-oriented `key=val` (blank lines and `#` comments ignored)
pub fn parse_flat_record(
    bytes: &[u8],
    format: EdgeFormat,
) -> Result<BTreeMap<String, String>, EdgeDecodeError> {
    let text = core::str::from_utf8(bytes).map_err(|_| EdgeDecodeError::InvalidUtf8)?;
    match format {
        EdgeFormat::Plain => parse_plain_kv(text),
        EdgeFormat::Json => parse_json_flat_object(text),
        EdgeFormat::BlazeTab => parse_tab_flat_map(text),
    }
}

fn parse_plain_kv(text: &str) -> Result<BTreeMap<String, String>, EdgeDecodeError> {
    let mut map = BTreeMap::new();
    for (idx, raw_line) in text.lines().enumerate() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let Some((k, v)) = line.split_once('=') else {
            return Err(EdgeDecodeError::Syntax(format!(
                "plain line {} missing `=` separator",
                idx + 1
            )));
        };
        let key = k.trim();
        if key.is_empty() {
            return Err(EdgeDecodeError::Syntax(format!(
                "plain line {} has empty key before `=`",
                idx + 1
            )));
        }
        if map.insert(String::from(key), String::from(v.trim())).is_some() {
            return Err(EdgeDecodeError::Syntax(format!("duplicate key `{key}` in plain input")));
        }
    }
    Ok(map)
}

fn parse_json_flat_object(text: &str) -> Result<BTreeMap<String, String>, EdgeDecodeError> {
    let mut cur = Cursor::new(text);
    cur.skip_ws();
    cur.expect_char('{', "expected `{` to start JSON object")?;
    cur.skip_ws();

    let mut map = BTreeMap::new();
    if cur.consume_char('}') {
        cur.skip_ws();
        if !cur.is_eof() {
            return Err(EdgeDecodeError::Syntax(String::from(
                "trailing characters after JSON object",
            )));
        }
        return Ok(map);
    }

    loop {
        cur.skip_ws();
        let key = cur.parse_json_string()?;
        cur.skip_ws();
        cur.expect_char(':', "expected `:` after JSON object key")?;
        cur.skip_ws();
        let val = cur.parse_json_scalar()?;
        if map.contains_key(&key) {
            return Err(EdgeDecodeError::Syntax(format!("duplicate JSON key `{key}`")));
        }
        map.insert(key, val);
        cur.skip_ws();
        if cur.consume_char(',') {
            continue;
        }
        if cur.consume_char('}') {
            break;
        }
        return Err(EdgeDecodeError::Syntax(String::from(
            "expected `,` or `}` in JSON object",
        )));
    }

    cur.skip_ws();
    if !cur.is_eof() {
        return Err(EdgeDecodeError::Syntax(String::from("trailing characters after JSON object")));
    }
    Ok(map)
}

fn parse_tab_flat_map(text: &str) -> Result<BTreeMap<String, String>, EdgeDecodeError> {
    let mut cur = Cursor::new(text);
    cur.skip_tab_ws();
    cur.expect_char('{', "expected `{` to start blaze-tab map")?;
    cur.skip_tab_ws();

    let mut map = BTreeMap::new();
    while !cur.consume_char('}') {
        if cur.is_eof() {
            return Err(EdgeDecodeError::Syntax(String::from(
                "unterminated blaze-tab map (missing `}`)",
            )));
        }
        let key = cur.parse_tab_key()?;
        cur.skip_tab_ws();
        cur.expect_char(':', "expected `:` after blaze-tab map key")?;
        cur.skip_tab_ws();
        let val = cur.parse_tab_scalar()?;
        if map.contains_key(&key) {
            return Err(EdgeDecodeError::Syntax(format!("duplicate blaze-tab key `{key}`")));
        }
        map.insert(key, val);
        let sep_start = cur.pos;
        cur.skip_tab_ws();
        let had_comma = cur.consume_char(',');
        cur.skip_tab_ws();
        if !had_comma && cur.pos == sep_start && cur.peek() != Some('}') {
            return Err(EdgeDecodeError::Syntax(String::from(
                "expected whitespace, `,`, or `}` after blaze-tab value",
            )));
        }
    }

    cur.skip_tab_ws();
    if !cur.is_eof() {
        return Err(EdgeDecodeError::Syntax(String::from(
            "trailing characters after blaze-tab map",
        )));
    }
    Ok(map)
}

struct Cursor<'a> {
    src: &'a str,
    pos: usize,
}

impl<'a> Cursor<'a> {
    #[inline]
    const fn new(src: &'a str) -> Self {
        Self { src, pos: 0 }
    }

    #[inline]
    fn rest(&self) -> &'a str {
        self.src.get(self.pos..).unwrap_or("")
    }

    #[inline]
    fn is_eof(&self) -> bool {
        self.pos >= self.src.len()
    }

    #[inline]
    fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    #[inline]
    fn next_char(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.pos += ch.len_utf8();
        Some(ch)
    }

    #[inline]
    fn consume_char(&mut self, expected: char) -> bool {
        if self.peek() == Some(expected) {
            self.pos += expected.len_utf8();
            true
        } else {
            false
        }
    }

    fn expect_char(&mut self, expected: char, msg: &str) -> Result<(), EdgeDecodeError> {
        if self.consume_char(expected) {
            Ok(())
        } else {
            Err(EdgeDecodeError::Syntax(String::from(msg)))
        }
    }

    fn skip_ws(&mut self) {
        while let Some(ch) = self.peek() {
            if matches!(ch, ' ' | '\t' | '\n' | '\r') {
                self.pos += ch.len_utf8();
            } else {
                break;
            }
        }
    }

    fn skip_tab_ws(&mut self) {
        loop {
            self.skip_ws();
            if self.peek() == Some('#') {
                while let Some(ch) = self.next_char() {
                    if ch == '\n' {
                        break;
                    }
                }
            } else {
                break;
            }
        }
    }

    fn parse_json_string(&mut self) -> Result<String, EdgeDecodeError> {
        self.expect_char('"', "expected `\"` to start JSON string")?;
        let mut out = String::new();
        while let Some(ch) = self.next_char() {
            match ch {
                '"' => return Ok(out),
                '\\' => {
                    let esc = self.next_char().ok_or_else(|| {
                        EdgeDecodeError::Syntax(String::from("unterminated JSON string escape"))
                    })?;
                    match esc {
                        '"' => out.push('"'),
                        '\\' => out.push('\\'),
                        '/' => out.push('/'),
                        'b' => out.push('\u{08}'),
                        'f' => out.push('\u{0C}'),
                        'n' => out.push('\n'),
                        'r' => out.push('\r'),
                        't' => out.push('\t'),
                        'u' => {
                            let hex = self.take_exact_chars(4)?;
                            if !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                                return Err(EdgeDecodeError::Syntax(format!(
                                    "invalid JSON \\u escape `{hex}`"
                                )));
                            }
                            let code = u32::from_str_radix(hex, 16).map_err(|_| {
                                EdgeDecodeError::Syntax(format!("invalid JSON \\u escape `{hex}`"))
                            })?;
                            let decoded = if (0xD800..=0xDBFF).contains(&code) {
                                // RFC 8259 UTF-16 surrogate pair: must be followed by `\uDC00..\uDFFF`.
                                self.expect_char(
                                    '\\',
                                    "unpaired high surrogate in JSON string",
                                )?;
                                self.expect_char(
                                    'u',
                                    "expected `\\u` low surrogate after high surrogate in JSON string",
                                )?;
                                let low_hex = self.take_exact_chars(4)?;
                                if !low_hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                                    return Err(EdgeDecodeError::Syntax(format!(
                                        "invalid JSON low surrogate escape `{low_hex}`"
                                    )));
                                }
                                let low = u32::from_str_radix(low_hex, 16).map_err(|_| {
                                    EdgeDecodeError::Syntax(format!(
                                        "invalid JSON low surrogate escape `{low_hex}`"
                                    ))
                                })?;
                                if !(0xDC00..=0xDFFF).contains(&low) {
                                    return Err(EdgeDecodeError::Syntax(format!(
                                        "invalid JSON low surrogate `\\u{low_hex}`"
                                    )));
                                }
                                let combined = 0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00);
                                char::from_u32(combined).ok_or_else(|| {
                                    EdgeDecodeError::Syntax(String::from(
                                        "invalid unicode scalar from JSON surrogate pair",
                                    ))
                                })?
                            } else {
                                char::from_u32(code).ok_or_else(|| {
                                    EdgeDecodeError::Syntax(format!(
                                        "invalid unicode scalar in JSON \\u escape `{hex}`"
                                    ))
                                })?
                            };
                            out.push(decoded);
                        }
                        other => {
                            return Err(EdgeDecodeError::Syntax(format!(
                                "unknown JSON string escape `\\{other}`"
                            )));
                        }
                    }
                }
                c if u32::from(c) < 0x20 => {
                    return Err(EdgeDecodeError::Syntax(String::from(
                        "unescaped control character in JSON string",
                    )));
                }
                c => out.push(c),
            }
        }
        Err(EdgeDecodeError::Syntax(String::from("unterminated JSON string")))
    }

    fn parse_json_scalar(&mut self) -> Result<String, EdgeDecodeError> {
        if self.peek() == Some('"') {
            return self.parse_json_string();
        }
        let start = self.pos;
        while let Some(ch) = self.peek() {
            if matches!(ch, ',' | '}' | ' ' | '\t' | '\n' | '\r') {
                break;
            }
            self.pos += ch.len_utf8();
        }
        let raw = self.src.get(start..self.pos).unwrap_or("");
        if raw.is_empty() {
            return Err(EdgeDecodeError::Syntax(String::from("expected JSON value")));
        }
        if raw == "true" || raw == "false" || raw == "null" || is_json_number_token(raw) {
            Ok(String::from(raw))
        } else {
            Err(EdgeDecodeError::Syntax(format!("invalid JSON scalar `{raw}`")))
        }
    }

    fn parse_tab_quoted_string(&mut self) -> Result<String, EdgeDecodeError> {
        self.expect_char('"', "expected `\"` to start blaze-tab string")?;
        let mut out = String::new();
        while let Some(ch) = self.next_char() {
            match ch {
                '"' => return Ok(out),
                '\\' => {
                    let esc = self.next_char().ok_or_else(|| {
                        EdgeDecodeError::Syntax(String::from("unterminated blaze-tab escape"))
                    })?;
                    match esc {
                        '"' => out.push('"'),
                        '\\' => out.push('\\'),
                        'n' => out.push('\n'),
                        'r' => out.push('\r'),
                        't' => out.push('\t'),
                        '0' => out.push('\0'),
                        'u' => {
                            self.expect_char('{', "expected `{` after `\\u` in blaze-tab string")?;
                            let hex_start = self.pos;
                            while let Some(c) = self.peek() {
                                if c == '}' {
                                    break;
                                }
                                self.pos += c.len_utf8();
                            }
                            let hex = self.src.get(hex_start..self.pos).unwrap_or("");
                            self.expect_char('}', "expected `}` to close `\\u{...}` escape")?;
                            if hex.is_empty()
                                || hex.len() > 6
                                || !hex.bytes().all(|b| b.is_ascii_hexdigit())
                            {
                                return Err(EdgeDecodeError::Syntax(format!(
                                    "invalid blaze-tab \\u escape `{hex}`"
                                )));
                            }
                            let code = u32::from_str_radix(hex, 16).map_err(|_| {
                                EdgeDecodeError::Syntax(format!(
                                    "invalid blaze-tab hex escape `{hex}`"
                                ))
                            })?;
                            let decoded = char::from_u32(code).ok_or_else(|| {
                                EdgeDecodeError::Syntax(format!(
                                    "invalid unicode scalar `\\u{{{hex}}}`"
                                ))
                            })?;
                            out.push(decoded);
                        }
                        other => {
                            return Err(EdgeDecodeError::Syntax(format!(
                                "unknown blaze-tab escape `\\{other}`"
                            )));
                        }
                    }
                }
                c if u32::from(c) < 0x20 => {
                    return Err(EdgeDecodeError::Syntax(String::from(
                        "unescaped control character in blaze-tab string",
                    )));
                }
                c => out.push(c),
            }
        }
        Err(EdgeDecodeError::Syntax(String::from("unterminated blaze-tab string")))
    }

    fn parse_tab_key(&mut self) -> Result<String, EdgeDecodeError> {
        if self.peek() == Some('"') {
            return self.parse_tab_quoted_string();
        }
        let start = self.pos;
        while let Some(ch) = self.peek() {
            if matches!(ch, ':' | ' ' | '\t' | '\n' | '\r' | ',' | '}' | '#') {
                break;
            }
            self.pos += ch.len_utf8();
        }
        let raw = self.src.get(start..self.pos).unwrap_or("");
        if raw.is_empty() {
            return Err(EdgeDecodeError::Syntax(String::from("expected blaze-tab map key")));
        }
        Ok(String::from(raw))
    }

    fn parse_tab_scalar(&mut self) -> Result<String, EdgeDecodeError> {
        if self.peek() == Some('"') {
            return self.parse_tab_quoted_string();
        }
        let start = self.pos;
        while let Some(ch) = self.peek() {
            if matches!(ch, ' ' | '\t' | '\n' | '\r' | ',' | '}' | '#' | ']') {
                break;
            }
            if matches!(ch, '"' | '{' | '[') {
                return Err(EdgeDecodeError::Syntax(format!(
                    "unexpected delimiter `{ch}` inside bare blaze-tab value"
                )));
            }
            self.pos += ch.len_utf8();
        }
        let raw = self.src.get(start..self.pos).unwrap_or("");
        if raw.is_empty() {
            return Err(EdgeDecodeError::Syntax(String::from("expected blaze-tab value")));
        }
        Ok(String::from(raw))
    }

    fn take_exact_chars(&mut self, count: usize) -> Result<&'a str, EdgeDecodeError> {
        let start = self.pos;
        for _ in 0..count {
            if self.next_char().is_none() {
                return Err(EdgeDecodeError::Syntax(String::from(
                    "unexpected end of input in escape sequence",
                )));
            }
        }
        Ok(self.src.get(start..self.pos).unwrap_or(""))
    }
}

fn is_json_number_token(raw: &str) -> bool {
    let bytes = raw.as_bytes();
    let mut i = 0usize;
    if bytes.get(i) == Some(&b'-') {
        i += 1;
    }
    match bytes.get(i).copied() {
        Some(b'0') => {
            i += 1;
        }
        Some(b'1'..=b'9') => {
            i += 1;
            while bytes.get(i).is_some_and(u8::is_ascii_digit) {
                i += 1;
            }
        }
        Some(_) | None => return false,
    }
    if bytes.get(i) == Some(&b'.') {
        i += 1;
        let frac_start = i;
        while bytes.get(i).is_some_and(u8::is_ascii_digit) {
            i += 1;
        }
        if i == frac_start {
            return false;
        }
    }
    if matches!(bytes.get(i), Some(b'e' | b'E')) {
        i += 1;
        if matches!(bytes.get(i), Some(b'+' | b'-')) {
            i += 1;
        }
        let exp_start = i;
        while bytes.get(i).is_some_and(u8::is_ascii_digit) {
            i += 1;
        }
        if i == exp_start {
            return false;
        }
    }
    i == bytes.len()
}

// ============================================================================
// Unit Tests: Composed Typed Programs Over MountTable (BlockFs + SyntheticFs)
// ============================================================================

#[cfg(test)]
mod tests {
    use alloc::format;
    use alloc::string::String;
    use alloc::vec;
    use alloc::vec::Vec;
    use core::convert::Infallible;

    use crate::block_fs::BlockFs;
    use crate::namespace::{MountTable, SyntheticFs};
    use crate::program::{
        CapabilityKind, CapabilitySpec, EdgeDecode, EdgeDecodeError, EdgeEncode, EdgeEncodeError,
        EdgeFormat, FieldSpec, Pipeline, ProgramSchema, TypedProgram, parse_flat_record,
        render_plain_table, run_edge, run_edge_same, write_json_str, write_tab_value_str,
    };
    use crate::storage::SimBlockVol;
    use crate::vfs::{FileKind, FileSystem, FsError, ReadOnlyFileSystem, VfsPath, VfsPathBuf};

    fn p(raw: &str) -> VfsPath<'_> {
        VfsPath::parse(raw).expect("valid VfsPath")
    }

    // ---- Typed Input / Intermediate / Output Records ----

    #[derive(Clone, PartialEq, Eq, Debug)]
    struct FilterRequest {
        root: VfsPathBuf,
        min_bytes: u64,
    }

    impl EdgeDecode for FilterRequest {
        fn decode_edge(bytes: &[u8], format: EdgeFormat) -> Result<Self, EdgeDecodeError> {
            let map = parse_flat_record(bytes, format)?;
            let min_raw = map
                .get("min_bytes")
                .ok_or(EdgeDecodeError::MissingField("min_bytes"))?;
            let min_bytes = min_raw.parse::<u64>().map_err(|_| EdgeDecodeError::InvalidField {
                field: "min_bytes",
                detail: format!("invalid u64 `{min_raw}`"),
            })?;
            let root_raw = map.get("root").map(String::as_str).unwrap_or("");
            let root = VfsPathBuf::parse(root_raw).map_err(|err| EdgeDecodeError::InvalidField {
                field: "root",
                detail: format!("{err}"),
            })?;
            Ok(Self { root, min_bytes })
        }
    }

    #[derive(Clone, PartialEq, Eq, Debug)]
    struct FileSizeEntry {
        path: VfsPathBuf,
        size: u64,
    }

    #[derive(Clone, PartialEq, Eq, Debug)]
    struct SizeSummary {
        file_count: u64,
        total_bytes: u64,
        largest_path: Option<String>,
        largest_bytes: u64,
    }

    impl EdgeEncode for SizeSummary {
        fn encode_edge(&self, format: EdgeFormat) -> Result<String, EdgeEncodeError> {
            let largest = self.largest_path.as_deref().unwrap_or("");
            let out = match format {
                EdgeFormat::BlazeTab => {
                    let mut path_tab = String::new();
                    write_tab_value_str(&mut path_tab, largest);
                    format!(
                        "{{file_count: {} total_bytes: {} largest_path: {path_tab} largest_bytes: {}}}",
                        self.file_count, self.total_bytes, self.largest_bytes
                    )
                }
                EdgeFormat::Json => {
                    let mut path_json = String::new();
                    write_json_str(&mut path_json, largest);
                    format!(
                        "{{\"file_count\":{},\"largest_bytes\":{},\"largest_path\":{path_json},\"total_bytes\":{}}}",
                        self.file_count, self.largest_bytes, self.total_bytes
                    )
                }
                EdgeFormat::Plain => {
                    let rows = [vec![
                        format!("{}", self.file_count),
                        format!("{}", self.total_bytes),
                        String::from(largest),
                        format!("{}", self.largest_bytes),
                    ]];
                    render_plain_table(
                        &["file_count", "total_bytes", "largest_path", "largest_bytes"],
                        &rows,
                    )
                }
            };
            Ok(out)
        }
    }

    // ---- Stage 1: FilterLargeFiles over any ReadOnlyFileSystem ----

    const FILTER_INPUTS: &[FieldSpec] = &[
        FieldSpec::optional("root", "VfsPath", "Subtree root to scan (defaults to namespace root)"),
        FieldSpec::required("min_bytes", "u64", "Minimum file size in bytes (inclusive)"),
    ];
    const FILTER_OUTPUTS: &[FieldSpec] = &[FieldSpec::required(
        "entries",
        "Vec<FileSizeEntry>",
        "Sorted list of matching files and sizes",
    )];
    const FILTER_CAPS: &[CapabilitySpec] = &[CapabilitySpec::new(CapabilityKind::FsRead)];

    struct FilterLargeFiles<'a, F: ReadOnlyFileSystem> {
        fs: &'a F,
    }

    impl<'a, F: ReadOnlyFileSystem> FilterLargeFiles<'a, F> {
        const fn new(fs: &'a F) -> Self {
            Self { fs }
        }
    }

    impl<F: ReadOnlyFileSystem> TypedProgram for FilterLargeFiles<'_, F> {
        type Input = FilterRequest;
        type Output = Vec<FileSizeEntry>;
        type Error = FsError;

        fn schema() -> ProgramSchema {
            ProgramSchema::static_schema(
                "filter_large_files",
                "Walks a VFS namespace and emits all regular files at or above min_bytes",
                FILTER_INPUTS,
                FILTER_OUTPUTS,
                FILTER_CAPS,
            )
        }

        fn run(&mut self, input: Self::Input) -> Result<Self::Output, Self::Error> {
            let mut matched = Vec::new();
            let mut stack = vec![input.root];
            while let Some(dir) = stack.pop() {
                for entry in self.fs.read_dir(dir.as_path())? {
                    let child = dir.join_segment(entry.name.as_str())?;
                    match entry.kind {
                        FileKind::Dir => stack.push(child),
                        FileKind::File => {
                            if entry.size >= input.min_bytes {
                                matched.push(FileSizeEntry { path: child, size: entry.size });
                            }
                        }
                    }
                }
            }
            matched.sort_by(|a, b| a.path.cmp(&b.path));
            Ok(matched)
        }
    }

    // ---- Stage 2: Pure SummarizeSizes ----

    const SUM_INPUTS: &[FieldSpec] = &[FieldSpec::required(
        "entries",
        "Vec<FileSizeEntry>",
        "Files to summarize",
    )];
    const SUM_OUTPUTS: &[FieldSpec] = &[
        FieldSpec::required("file_count", "u64", "Number of matched files"),
        FieldSpec::required("total_bytes", "u64", "Sum of matched file sizes in bytes"),
        FieldSpec::optional("largest_path", "String", "Path of the largest matched file"),
        FieldSpec::required("largest_bytes", "u64", "Byte size of the largest matched file"),
    ];
    const SUM_CAPS: &[CapabilitySpec] = &[CapabilitySpec::new(CapabilityKind::Pure)];

    struct SummarizeSizes;

    impl TypedProgram for SummarizeSizes {
        type Input = Vec<FileSizeEntry>;
        type Output = SizeSummary;
        type Error = Infallible;

        fn schema() -> ProgramSchema {
            ProgramSchema::static_schema(
                "summarize_sizes",
                "Computes file count, total bytes, and largest entry from typed file records",
                SUM_INPUTS,
                SUM_OUTPUTS,
                SUM_CAPS,
            )
        }

        fn run(&mut self, input: Self::Input) -> Result<Self::Output, Self::Error> {
            let mut file_count = 0u64;
            let mut total_bytes = 0u64;
            let mut largest_path: Option<String> = None;
            let mut largest_bytes = 0u64;
            for entry in input {
                file_count = file_count.saturating_add(1);
                total_bytes = total_bytes.saturating_add(entry.size);
                if largest_path.is_none() || entry.size > largest_bytes {
                    largest_bytes = entry.size;
                    largest_path = Some(String::from(entry.path.as_str()));
                }
            }
            Ok(SizeSummary { file_count, total_bytes, largest_path, largest_bytes })
        }
    }

    #[test]
    fn composed_typed_pipeline_runs_zero_copy_and_via_edge_over_block_fs_and_synthetic_fs() {
        // Mount a real CoW `BlockFs` at `work` and a live `SyntheticFs` at `proc`.
        let mut block_fs =
            BlockFs::format(SimBlockVol::<128, 48>::new()).expect("format BlockFs");
        block_fs.write_all(p("small.txt"), b"tiny!").expect("write small");
        block_fs.write_all(p("large.bin"), &[0xABu8; 250]).expect("write large");
        block_fs.create_dir(p("nested")).expect("mkdir nested");
        block_fs.write_all(p("nested/huge.bin"), &[0xCDu8; 1000]).expect("write huge");

        let mut proc_fs = SyntheticFs::new();
        proc_fs
            .register_generator(p("metrics.tab"), || Ok(vec![b'x'; 150]))
            .expect("register live metrics");
        proc_fs.register_str(p("flag"), "ok").expect("register small flag");

        let mut ns = MountTable::new();
        ns.mount_rw(p("work"), &mut block_fs).expect("mount work");
        ns.mount_ro(p("proc"), &proc_fs).expect("mount proc");

        // 1. Verify merged `Pipeline` schema & deterministic `blaze-tab` + JSON round-trips.
        let schema = Pipeline::<FilterLargeFiles<'_, MountTable<'_>>, SummarizeSizes>::schema();
        assert_eq!(schema.name.as_ref(), "filter_large_files | summarize_sizes");
        assert_eq!(schema.inputs.as_ref(), FILTER_INPUTS);
        assert_eq!(schema.outputs.as_ref(), SUM_OUTPUTS);
        assert_eq!(schema.capability_kinds(), vec![CapabilityKind::FsRead]);

        let alloc = blaze_own::testing::heap().alloc();
        let tab_schema = schema.render_blaze_tab();
        let parsed_tab_schema =
            crate::tab::read(tab_schema.as_bytes(), crate::tab::Limits::SHIPPED, alloc)
                .expect("schema renders valid blaze-tab");
        assert_eq!(parsed_tab_schema, schema.to_value(alloc));

        let json_schema = schema.render_json();
        let parsed_json_schema =
            crate::json::read_in(json_schema.as_bytes(), crate::json::Limits::SHIPPED, alloc)
                .expect("schema renders valid RFC 8259 JSON");
        assert_eq!(parsed_json_schema, schema.to_value(alloc));

        // 2. Direct zero-copy typed composition (`TypedProgram::run`, zero serialization).
        let mut pipeline = FilterLargeFiles::new(&ns).pipe(SummarizeSizes);
        let typed_summary = pipeline
            .run(FilterRequest { root: VfsPathBuf::root(), min_bytes: 100 })
            .expect("zero-copy pipeline run");
        assert_eq!(
            typed_summary,
            SizeSummary {
                file_count: 3,
                total_bytes: 1400,
                largest_path: Some(String::from("work/nested/huge.bin")),
                largest_bytes: 1000,
            }
        );

        // 3. Dual-mode CLI edge execution (`run_edge`) across `BlazeTab`, `Json`, and `Plain`!
        let tab_out = run_edge_same(
            &mut pipeline,
            b"{root: \"\" min_bytes: 100}",
            EdgeFormat::BlazeTab,
        )
        .expect("run_edge BlazeTab");
        let parsed_tab_out =
            crate::tab::read(tab_out.as_bytes(), crate::tab::Limits::SHIPPED, alloc)
                .expect("valid blaze-tab output");
        assert!(tab_out.contains("work/nested/huge.bin"));
        assert!(tab_out.contains("total_bytes: 1400"));
        assert!(matches!(parsed_tab_out, blaze_data::Value::Map(_)));

        let json_out = run_edge_same(
            &mut pipeline,
            br#"{"root":"","min_bytes":100}"#,
            EdgeFormat::Json,
        )
        .expect("run_edge Json");
        let parsed_json_out =
            crate::json::read_in(json_out.as_bytes(), crate::json::Limits::SHIPPED, alloc)
                .expect("valid JSON output");
        assert!(json_out.contains("\"total_bytes\":1400"));
        assert!(json_out.contains("\"largest_path\":\"work/nested/huge.bin\""));
        assert!(matches!(parsed_json_out, blaze_data::Value::Map(_)));

        // Asymmetric edge formats: JSON stdin -> Plain human table stdout!
        let plain_out = run_edge(
            &mut pipeline,
            br#"{"root":"work","min_bytes":200}"#,
            EdgeFormat::Json,
            EdgeFormat::Plain,
        )
        .expect("run_edge Json -> Plain");
        assert!(plain_out.contains("file_count"));
        assert!(plain_out.contains("1250"));
        assert!(plain_out.contains("work/nested/huge.bin"));
    }
}
