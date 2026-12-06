//! Questions replayed against a dependency's name records.

use blaze_id::ItemKey;
use blaze_surface::{Binding, BindingState, Def, Namespace, Origin, Visibility};

/// A read of another module's records.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Read<N> {
    /// The binding of `name` in `ns` of `module`'s scope (a module or an enum): the module's
    /// own (declared, or bound by a named import), never one reached through a glob.
    Name { module: ItemKey, ns: Namespace, name: N },
    /// `module`'s glob edges and who it is: what a name absent from its own bindings is
    /// looked up through (an enum has none).
    Globs { module: ItemKey },
    /// One level of the `macro_rules!` visible at `module`'s `mod` line: the parent's OWN
    /// sequence up to the line, read from the parent's record.
    TextualEntry { module: ItemKey },
    /// What a `#[macro_use]` on `module`'s `mod` line carries out: its own textual sequence.
    TextualOut { module: ItemKey },
}

impl<N> Read<N> {
    /// The module the read is of.
    pub fn module(&self) -> ItemKey {
        match *self {
            Read::Name { module, .. }
            | Read::Globs { module }
            | Read::TextualEntry { module }
            | Read::TextualOut { module } => module,
        }
    }
}

/// What a `Name` read answers.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NameAnswer {
    /// No binding of the name: a negative read, kept in the read list like any other.
    Absent,
    /// `origin` says whether the binding is an `extern crate` item: a crate root's such entry
    /// is in the extern prelude (the Reference, "Extern prelude"), also one a macro wrote.
    Found { def: Def, vis: Visibility, state: BindingState, origin: Origin },
}

impl From<Option<Binding>> for NameAnswer {
    /// What a scope's binding of the name answers: `NameAnswer::from(view.get(ns, name))` over
    /// a `ModuleScope` record, or over a working form's `get(..).copied()`.
    fn from(binding: Option<Binding>) -> NameAnswer {
        match binding {
            Some(b) => NameAnswer::Found { def: b.def, vis: b.vis, state: b.state, origin: b.origin },
            None => NameAnswer::Absent,
        }
    }
}
