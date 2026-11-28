//! A build's inputs, kept so the build replays as a test (docs/v2/plan.md, "The step
//! function"). A trace is lines of JSON: the machine's [`Config`], then each [`Input`] it took,
//! in order. Replayed on a new machine, a trace gives the outputs the build gave, since the
//! machine reads nothing but its inputs.
//!
//! Each line is blaze-json over the hand data forms below, in the shape serde's derives gave
//! (the traces of `traces/` were written by them and read unchanged): a struct is a map of its
//! fields in declaration order; a unit variant is its name, any other variant a map of its name
//! to its fields (`{"Done":{"at_ns":1000,..}}`); a [`NodeId`] is its number, a [`Key`] its 32
//! bytes as a list of numbers, a missing key null (and, read, a key left out is none). Read
//! strictly: an unknown field or variant is refused, naming its line and path.

use core::alloc::Allocator;
use core::fmt;
use core::fmt::Write as _;

use blaze_data::{Cursor, FromValue, Map, ShapeError, ToValue, Value, value};
use blaze_json::{BytesAs, FromJsonError, KeyOrder, Style, WriteOptions};
use blaze_protocol::events::{Event, NodeBatch, Order};

use crate::machine::{Config, Error, Input, Machine, NodeId, Outcome, Output, Pool, Spec};
use crate::plane::Key;

#[derive(Debug, PartialEq, Eq)]
pub struct Trace {
    pub config: Config,
    pub inputs: Vec<Input>,
}

/// A line as serde_json wrote it: compact, keys in the order written.
const LINE: WriteOptions =
    WriteOptions { style: Style::Compact, keys: KeyOrder::Insertion, bytes: BytesAs::Refuse };

/// Why [`Trace::read`] read no trace.
pub enum TraceError<A: Allocator> {
    /// No line but blank ones.
    NoConfig,
    /// The line, from 1, is no JSON, or no config (the first) or input (the rest).
    Line { line: usize, why: FromJsonError<A> },
}

impl<A: Allocator> fmt::Display for TraceError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TraceError::NoConfig => f.write_str("a trace with no config line"),
            TraceError::Line { line, why } => write!(f, "line {line}: {why}"),
        }
    }
}

impl<A: Allocator> fmt::Debug for TraceError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TraceError({self})")
    }
}

impl Trace {
    /// The trace's text in `alloc`: the config's line, then each input's.
    pub fn write<A: Allocator + Clone>(&self, alloc: A) -> blaze_own::String<A> {
        let mut text = blaze_own::String::new_in(alloc.clone());
        let config = self.config.to_value(alloc.clone());
        for value in core::iter::once(config).chain(self.inputs.iter().map(|it| it.to_value(alloc.clone()))) {
            match blaze_json::to_string_in(&value, LINE, alloc.clone()) {
                Ok(line) => text.push_str(&line),
                Err(error) => unreachable!("a trace holds no bytes and no float, so JSON says all of it: {error}"),
            }
            text.push('\n');
        }
        text
    }

    /// The trace of `text`, its JSON read in `alloc`; blank lines are skipped.
    pub fn read<A: Allocator + Clone>(text: &str, alloc: A) -> Result<Trace, TraceError<A>> {
        let mut lines = text.lines().enumerate().filter(|(_, it)| !it.trim().is_empty());
        let (at, first) = lines.next().ok_or(TraceError::NoConfig)?;
        let config = read_line(at, first, alloc.clone())?;
        // alloc: the inputs, kept whole for the replay
        let inputs = lines.map(|(at, text)| read_line(at, text, alloc.clone())).collect::<Result<_, _>>()?;
        Ok(Trace { config, inputs })
    }

    /// The outputs of the trace's inputs on a new machine.
    pub fn replay(&self) -> Result<Vec<Output>, Error> {
        let mut machine = Machine::new(self.config)?;
        // alloc: a replay's outputs, for a test's comparison
        let mut outputs = Vec::new();
        for input in &self.inputs {
            // clone: a replay keeps its trace whole, for a test's comparison
            outputs.extend(machine.step(input.clone())?);
        }
        Ok(outputs)
    }
}

/// Line `at` (from 0) of a trace, `text`, read as a `T` (the config or an input): generic, since
/// a closure would fix `T` at its first call.
fn read_line<T: FromValue<A>, A: Allocator + Clone>(at: usize, text: &str, alloc: A) -> Result<T, TraceError<A>> {
    blaze_json::from_slice_in(text.as_bytes(), blaze_json::Limits::SHIPPED, alloc)
        .map_err(|why| TraceError::Line { line: at + 1, why })
}

impl<A: Allocator + Clone> ToValue<A> for Config {
    fn to_value(&self, alloc: A) -> Value<A> {
        value!(in alloc; {"io": self.io, "work": self.work, "keep_going": self.keep_going})
    }
}

impl<A: Allocator + Clone> FromValue<A> for Config {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Config, ShapeError<A>> {
        c.fields(|f| Ok(Config { io: f.take("io")?, work: f.take("work")?, keep_going: f.take("keep_going")? }))
    }
}

/// The value of an enum's variant that has fields: a map of its name to them.
fn variant<A: Allocator + Clone>(name: &str, fields: Value<A>, alloc: A) -> Value<A> {
    let mut map = Map::new_in(alloc.clone());
    map.insert(blaze_own::String::from_str_in(name, alloc), fields);
    Value::Map(map)
}

/// The one variant of the map `c` (`{"Name": fields}`), by its index in `known`, with a cursor
/// on its fields given to `read`.
fn read_variant<A: Allocator + Clone, T>(
    c: &Cursor<'_, '_, A>,
    known: &[&str],
    read: impl FnOnce(usize, &Cursor<'_, '_, A>) -> Result<T, ShapeError<A>>,
) -> Result<T, ShapeError<A>> {
    let map = c.map()?;
    let (name, _) = match (map.len(), map.entry_at(0)) {
        (1, Some(entry)) => entry,
        (len, _) => {
            return Err(c.invalid("variant", &format_args!("a map of {len} keys, not one of a name to fields")));
        }
    };
    let fields = c.field(name)?;
    // The name read as text against `known`, for blaze-data's refusal (the nearest name and
    // the known ones), said at the variant's own path.
    let text = Value::Text(blaze_own::String::from_str_in(name, c.alloc().clone()));
    let at = Cursor::root(&text, c.alloc().clone()).one_of(known).map_err(|mut error| {
        error.path = fields.error(error.shape).path;
        error
    })?;
    read(at, &fields)
}

const INPUTS: [&str; 3] = ["Add", "Close", "Done"];

impl<A: Allocator + Clone> ToValue<A> for Input {
    fn to_value(&self, alloc: A) -> Value<A> {
        let (name, fields) = match self {
            Input::Add { at_ns, nodes } => ("Add", value!(in alloc.clone(); {"at_ns": at_ns, "nodes": nodes})),
            Input::Close { at_ns } => ("Close", value!(in alloc.clone(); {"at_ns": at_ns})),
            Input::Done { at_ns, id, outcome, added } => (
                "Done",
                value!(in alloc.clone(); {"at_ns": at_ns, "id": id, "outcome": outcome, "added": added}),
            ),
        };
        variant(name, fields, alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for Input {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Input, ShapeError<A>> {
        read_variant(c, &INPUTS, |at, fields| {
            fields.fields(|f| {
                Ok(match at {
                    0 => Input::Add { at_ns: f.take("at_ns")?, nodes: f.take("nodes")? },
                    1 => Input::Close { at_ns: f.take("at_ns")? },
                    _ => Input::Done {
                        at_ns: f.take("at_ns")?,
                        id: f.take("id")?,
                        outcome: f.take("outcome")?,
                        added: f.take("added")?,
                    },
                })
            })
        })
    }
}

impl<A: Allocator + Clone> ToValue<A> for Spec {
    fn to_value(&self, alloc: A) -> Value<A> {
        value!(in alloc; {
            "id": self.id,
            "kind": self.kind,
            "name": self.name,
            "deps": self.deps,
            "pool": self.pool,
            "cost": self.cost,
            "key": self.key,
        })
    }
}

impl<A: Allocator + Clone> FromValue<A> for Spec {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Spec, ShapeError<A>> {
        c.fields(|f| {
            Ok(Spec {
                id: f.take("id")?,
                kind: f.take("kind")?,
                name: f.take("name")?,
                deps: f.take("deps")?,
                pool: f.take("pool")?,
                cost: f.take("cost")?,
                // Null or left out: traces written before keys have none.
                key: f.take_opt("key")?,
            })
        })
    }
}

impl<A: Allocator + Clone> ToValue<A> for NodeId {
    fn to_value(&self, alloc: A) -> Value<A> {
        self.0.to_value(alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for NodeId {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<NodeId, ShapeError<A>> {
        Ok(NodeId(c.get()?))
    }
}

const POOLS: [&str; 2] = ["Io", "Work"];

impl<A: Allocator + Clone> ToValue<A> for Pool {
    fn to_value(&self, alloc: A) -> Value<A> {
        POOLS[*self as usize].to_value(alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for Pool {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Pool, ShapeError<A>> {
        Ok([Pool::Io, Pool::Work][c.one_of(&POOLS)?])
    }
}

const OUTCOMES: [&str; 4] = ["Built", "Cached", "Failed", "FailedOpen"];

impl<A: Allocator + Clone> ToValue<A> for Outcome {
    fn to_value(&self, alloc: A) -> Value<A> {
        let (name, fields) = match self {
            Outcome::Built => return "Built".to_value(alloc),
            Outcome::Cached { remote } => ("Cached", value!(in alloc.clone(); {"remote": remote})),
            Outcome::Failed { why } => ("Failed", value!(in alloc.clone(); {"why": why})),
            Outcome::FailedOpen { why } => ("FailedOpen", value!(in alloc.clone(); {"why": why})),
        };
        variant(name, fields, alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for Outcome {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Outcome, ShapeError<A>> {
        if c.text().is_ok() {
            // Of the four, only `Built` has no fields, so only it is a name alone.
            c.one_of(&OUTCOMES[..1])?;
            return Ok(Outcome::Built);
        }
        read_variant(c, &OUTCOMES[1..], |at, fields| {
            fields.fields(|f| {
                Ok(match at {
                    0 => Outcome::Cached { remote: f.take("remote")? },
                    1 => Outcome::Failed { why: f.take("why")? },
                    _ => Outcome::FailedOpen { why: f.take("why")? },
                })
            })
        })
    }
}

impl<A: Allocator + Clone> ToValue<A> for Key {
    fn to_value(&self, alloc: A) -> Value<A> {
        self.0.to_value(alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for Key {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Key, ShapeError<A>> {
        let bytes: blaze_own::Vec<u8, A> = c.get()?;
        match <[u8; 32]>::try_from(bytes.as_slice()) {
            Ok(key) => Ok(Key(key)),
            Err(_) => Err(c.invalid("Key", &format_args!("{} bytes, not 32", bytes.len()))),
        }
    }
}

/// `outputs` a line each, for a person and for a test's expected file: the nodes of an
/// [`Event::Nodes`] a line each, as their [`Event::Node`]s, in the order given.
pub fn render(outputs: &[Output]) -> String {
    // alloc: the rendered text, for a person or a test's expected file
    let mut text = String::new();
    let mut order = Order::default();
    for output in outputs {
        _ = match output {
            Output::Said(record) => match &record.event {
                Event::Node { id, kind, name, deps } => {
                    writeln!(text, "{} node #{id} {kind:?} {name} deps {deps:?}", record.at_ns)
                }
                Event::Nodes { first, kinds, names, name_at, deps, deps_at } => {
                    match NodeBatch::new(*first, kinds, names, name_at, deps, deps_at, &mut order) {
                        Ok(batch) => batch.iter().try_for_each(|it| {
                            let (id, kind, name, deps) = (it.id, it.kind, it.name, it.deps);
                            let at = record.at_ns;
                            writeln!(text, "{at} node #{id} {kind:?} {name} deps {deps:?}")
                        }),
                        Err(why) => writeln!(text, "{} {why}", record.at_ns),
                    }
                }
                Event::Moved { id, state } => {
                    writeln!(text, "{} #{id} {state:?}", record.at_ns)
                }
                Event::Critical { path } => {
                    writeln!(text, "{} critical {path:?}", record.at_ns)
                }
                other => writeln!(text, "{} {other:?}", record.at_ns),
            },
            Output::Run { id, pool } => writeln!(text, "  run {id} on {pool:?}"),
            Output::Finished { ok } => writeln!(text, "  finished ok={ok}"),
        };
    }
    text
}
