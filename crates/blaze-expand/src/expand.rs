//! [`expand`]: one macro call of one definition to its [`Expanded`].

use blaze_own::Alloc;

use crate::{
    BlazeEdition,
    atoms::wide,
    builtin,
    call::Call,
    cx::{ExpandCx, HostAsk, HostError, HostWhy, Place, PlaceOf, ProcCall, ProcDiagnostic},
    def::{BuiltinAttr, LocalInner, MacroDefinition, MacroKind, ProcKind},
    derive,
    error::{ExpandError, ForbiddenMacroKind, Stream, StreamError, Table, Unbuilt},
    expansion::{Diagnostic, Expanded, Expansion, NestedCall, NestedKind, PathScope, TokenOrigin},
    global_allocator, nested, rules,
    tokens::{Ctx, CtxNode, Delim, Spacing, Text, TokenKind, Transparency},
};

/// A definition made ready to expand calls: a declarative macro compiled once into its
/// matching program ([`rules::Program`]).
pub struct Prepared<'d> {
    def: &'d MacroDefinition<'d>,
    program: Option<rules::Program<'d>>,
}

impl<'d> Prepared<'d> {
    pub fn def(&self) -> &'d MacroDefinition<'d> {
        self.def
    }

    pub(crate) fn rules_program(&self) -> Option<&rules::Program<'d>> {
        self.program.as_ref()
    }
}

/// Whether the calling crate forbids Rust declarative and procedural macros.
pub const fn denies_rust_macros(blaze_edition: Option<BlazeEdition>) -> bool {
    match blaze_edition {
        Some(edition) => edition.denies_macros(),
        None => false,
    }
}

/// Check the caller's edition before compiling or invoking a definition, exempting
/// sysroot library declarative macros (`core`, `alloc`, `std`) when `library_crate`
/// is true or `def.is_library_macro()` is set. Procedural macros are never exempted.
pub fn check_macro_allowed_in(
    def: &MacroDefinition<'_>,
    blaze_edition: Option<BlazeEdition>,
    library_crate: bool,
) -> Result<(), ExpandError> {
    let Some(edition) = blaze_edition.filter(|e| e.denies_macros()) else {
        return Ok(());
    };
    let is_library = library_crate || def.is_library_macro();
    let kind = match def.kind() {
        MacroKind::Rules | MacroKind::Macro2 if is_library => return Ok(()),
        MacroKind::Rules => ForbiddenMacroKind::MacroRules,
        MacroKind::Macro2 => ForbiddenMacroKind::Macro2,
        MacroKind::ProcMacro { kind, .. } => ForbiddenMacroKind::ProcMacro(kind),
        MacroKind::BuiltinFn(_) | MacroKind::BuiltinAttr(_) | MacroKind::BuiltinDerive(_) => {
            return Ok(());
        }
    };
    Err(ExpandError::MacrosForbiddenInBlazeEdition { edition, kind })
}

/// Check the caller's edition before compiling or invoking a definition.
pub fn check_macro_allowed(
    def: &MacroDefinition<'_>,
    blaze_edition: Option<BlazeEdition>,
) -> Result<(), ExpandError> {
    check_macro_allowed_in(def, blaze_edition, false)
}

/// Check the caller's edition and sysroot library exemption against `cx`.
pub fn check_macro_allowed_for_cx(
    def: &MacroDefinition<'_>,
    cx: &impl ExpandCx,
) -> Result<(), ExpandError> {
    check_macro_allowed_in(
        def,
        cx.blaze_edition(),
        cx.allows_library_macros(def.at().site.krate),
    )
}

/// Check definitions introduced by fresh or cached output, even from builtins like `include!`.
pub fn check_generated_macros(
    calls: &[NestedCall],
    blaze_edition: Option<BlazeEdition>,
) -> Result<(), ExpandError> {
    let Some(edition) = blaze_edition.filter(|e| e.denies_macros()) else {
        return Ok(());
    };
    if let Some(kind) = calls.iter().find_map(|call| match call.kind {
        NestedKind::MacroRules => Some(ForbiddenMacroKind::MacroRules),
        NestedKind::Macro2 => Some(ForbiddenMacroKind::Macro2),
        NestedKind::FnLike => None,
    }) {
        return Err(ExpandError::MacrosForbiddenInBlazeEdition { edition, kind });
    }
    Ok(())
}

/// Prepare a definition for a known calling edition, refusing forbidden macros up front.
pub fn prepare_for_edition<'d>(
    def: &'d MacroDefinition<'_>,
    blaze_edition: Option<BlazeEdition>,
) -> Result<Prepared<'d>, ExpandError> {
    check_macro_allowed(def, blaze_edition)?;
    prepare(def)
}

/// Compiles a declarative definition's rules; other kinds have nothing to prepare. A definition
/// whose streams cannot be read (unbalanced, or nested past the bound) is refused here; one whose
/// rules are wrong compiles to a program that reports that on each call.
pub fn prepare<'d>(def: &'d MacroDefinition<'_>) -> Result<Prepared<'d>, ExpandError> {
    let program = match def.kind() {
        MacroKind::Rules | MacroKind::Macro2 => Some(rules::compile(def)?),
        MacroKind::BuiltinFn(_)
        | MacroKind::BuiltinAttr(_)
        | MacroKind::BuiltinDerive(_)
        | MacroKind::ProcMacro { .. } => None,
    };
    Ok(Prepared { def, program })
}

/// Expands `call` of `def`: the expansion, or the nested calls an eager macro needs first.
/// Everything outside the tokens is asked of `cx` and recorded in the expansion.
pub fn expand<'a>(
    def: &MacroDefinition<'_>,
    call: &Call<'_>,
    cx: &impl ExpandCx,
    alloc: Alloc<'a>,
) -> Result<Expanded<'a>, ExpandError> {
    let edition = cx.blaze_edition();
    check_macro_allowed_for_cx(def, cx)?;
    let prepared = prepare(def)?;
    expand_allowed(&prepared, call, cx, alloc, edition)
}

/// [`expand`] of a definition [`prepare`]d once for many calls.
pub fn expand_prepared<'a>(
    prepared: &Prepared<'_>,
    call: &Call<'_>,
    cx: &impl ExpandCx,
    alloc: Alloc<'a>,
) -> Result<Expanded<'a>, ExpandError> {
    let edition = cx.blaze_edition();
    check_macro_allowed_for_cx(prepared.def, cx)?;
    expand_allowed(prepared, call, cx, alloc, edition)
}

/// Use the same edition for checking the definition and any definitions in its output.
fn expand_allowed<'a>(
    prepared: &Prepared<'_>,
    call: &Call<'_>,
    cx: &impl ExpandCx,
    alloc: Alloc<'a>,
    blaze_edition: Option<BlazeEdition>,
) -> Result<Expanded<'a>, ExpandError> {
    let def = prepared.def;
    if def.body().has_own_marks() {
        return Err(ExpandError::Unsealed { stream: Stream::Def });
    }
    if def.params().map_or(false, |params| params.has_own_marks()) {
        return Err(ExpandError::Unsealed { stream: Stream::Params });
    }
    if let Some(shape) = def.kind().shape().filter(|shape| shape != &call.shape()) {
        // Stream errors take precedence even when no matcher will run.
        call.check()?;
        return Err(ExpandError::WrongCallKind { def: shape, call: call.shape() });
    }
    // Only the matcher combines validation with indexing the call's groups.
    if prepared.program.is_none() {
        call.check()?;
    }
    let mut out = Out { exp: Expansion::new_in(alloc), def, call, alloc };
    match def.kind() {
        MacroKind::Rules | MacroKind::Macro2 => {
            match prepared.rules_program() {
                Some(program) => rules::expand(program, &mut out)?,
                None => rules::expand(&rules::compile(def)?, &mut out)?,
            }
        }
        MacroKind::BuiltinFn(which) => {
            if let builtin::Step::Needs = builtin::expand(which, &mut out, cx)? {
                return Ok(Expanded::NeedsExpanded(out.exp.nested));
            }
        }
        MacroKind::BuiltinDerive(which) => derive::expand(which, &mut out)?,
        MacroKind::BuiltinAttr(BuiltinAttr::GlobalAllocator) => global_allocator::expand(&mut out)?,
        MacroKind::BuiltinAttr(which) => {
            return Err(ExpandError::NotBuilt { what: Unbuilt::BuiltinAttr(which) });
        }
        MacroKind::ProcMacro { kind, .. } => proc_macro(kind, &mut out, cx)?,
    }
    out.finish(blaze_edition)
}

/// A proc macro's call, run by the context.
fn proc_macro(
    kind: ProcKind,
    out: &mut Out<'_, '_>,
    cx: &impl ExpandCx,
) -> Result<(), ExpandError> {
    // The call's file, for `Span::file` (D96: the same answer `file!()` gets here); a read of
    // the run only if the macro asks it.
    let file = match cx.place(PlaceOf::File) {
        Ok(Place::Text(file)) => Ok(file),
        Ok(Place::Number(_)) => Err(HostError { ask: HostAsk::Place, why: HostWhy::Unreadable }),
        Err(error) => Err(error),
    };
    let call_path = crate::cx::CallPath::of(out.call.site.ctx);
    let call = ProcCall { kind, input: out.call.input(), attr_args: out.call.attr_args(), file, call_path };
    let produced = cx.run_proc_macro(out.def, call, out.alloc)?;
    let (tokens, origins) = (produced.tokens.len(), produced.origins.len());
    let len = Table::Notes.index(produced.text.len())?;
    if tokens != origins {
        return Err(ExpandError::ProcMacroOutput {
            tokens: crate::tokens::index(tokens),
            origins: Table::Tokens.index(origins)?,
        });
    }
    if let Some(token) = produced.tokens.unbalanced() {
        return Err(ExpandError::Unbalanced { stream: Stream::Produced, token });
    }
    // The host's output is untrusted (a wasm module's): every origin and text is checked
    // before it is used, so none can index out of bounds.
    for origin in produced.origins.iter() {
        proc_origin(out.call, *origin)?;
    }
    out.exp.diagnostics.try_reserve(produced.diagnostics.len(), Table::Notes)?;
    out.exp.tokens.try_reserve(tokens, produced.tokens.text_table().len())?;
    out.exp.origins.try_reserve(tokens, Table::Tokens)?;
    for (token, origin) in produced.tokens.tokens().iter().zip(produced.origins.iter()) {
        out.push(token.kind, produced.tokens.text_of(token), *origin)?;
    }
    let rebase = |out: &mut Out<'_, '_>, text: Text| -> Result<Text, ExpandError> {
        let s = text.get(&produced.text).ok_or(ExpandError::ProcMacroText { text, len })?;
        out.note(s)
    };
    for diagnostic in produced.diagnostics.iter() {
        let diagnostic = match *diagnostic {
            ProcDiagnostic::Emitted { level, message, at } => {
                if let Some(origin) = at {
                    proc_origin(out.call, origin)?;
                }
                Diagnostic::ProcMacro { level, message: rebase(out, message)?, at }
            }
            ProcDiagnostic::Panicked { message } => {
                Diagnostic::ProcMacroPanicked { message: rebase(out, message)? }
            }
        };
        out.diagnose(diagnostic);
    }
    out.exp.reads.extend(&produced.reads)?;
    Ok(())
}

/// Whether a proc macro may give `origin`: a token of its input or its attribute's arguments,
/// or one made; never the definition's.
fn proc_origin(call: &Call<'_>, origin: TokenOrigin) -> Result<(), ExpandError> {
    let given = match origin {
        TokenOrigin::Input(i) => wide(i) < call.input().len(),
        TokenOrigin::AttrArgs(i) => call.attr_args().map_or(false, |args| wide(i) < args.len()),
        TokenOrigin::Def(_) | TokenOrigin::Params(_) => false,
        TokenOrigin::Made(_) => true,
    };
    match given {
        true => Ok(()),
        false => Err(ExpandError::ProcMacroOrigin { origin }),
    }
}

/// An expansion being written: each token pushed with its origin, its context made from it.
/// `'c` borrows the definition and the call; `'a` is the allocator the expansion is written in.
pub(crate) struct Out<'c, 'a> {
    pub(crate) exp: Expansion<'a>,
    pub(crate) def: &'c MacroDefinition<'c>,
    pub(crate) call: &'c Call<'c>,
    pub(crate) alloc: Alloc<'a>,
}

impl<'a> Out<'_, 'a> {
    /// Appends a token from `origin`: a token of the call's input keeps its context; one of the
    /// definition, or made, gets this expansion's mark.
    pub(crate) fn push(
        &mut self,
        kind: TokenKind,
        text: &str,
        origin: TokenOrigin,
    ) -> Result<(), ExpandError> {
        let ctx = self.ctx_for(origin)?;
        self.exp.origins.try_reserve(1, Table::Tokens)?;
        self.exp.tokens.push(kind, text, ctx)?;
        self.exp.origins.push(origin);
        Ok(())
    }


    /// [`Out::push`] with the context already made for `origin` ([`Out::ctx_for`]), of a text
    /// proved whole ([`crate::tokens::WholeText`]): a token's text copied with no UTF-8 check.
    pub(crate) fn push_whole_ctx(
        &mut self,
        kind: TokenKind,
        text: crate::tokens::WholeText<'_>,
        origin: TokenOrigin,
        ctx: Ctx,
    ) -> Result<(), ExpandError> {
        self.exp.origins.try_reserve(1, Table::Tokens)?;
        self.exp.tokens.push_whole(kind, text, ctx)?;
        self.exp.origins.push(origin);
        Ok(())
    }

    /// The context of this expansion a token from `origin` gets.
    pub(crate) fn ctx_for(&mut self, origin: TokenOrigin) -> Result<Ctx, ExpandError> {
        let (def, call) = (self.def, self.call);
        let foreign = ExpandError::ForeignOrigin { origin };
        let tokens = &mut self.exp.tokens;
        let ctx = match origin {
            TokenOrigin::Input(at) => {
                let input = call.input();
                let token = input.tokens().get(wide(at)).ok_or(foreign)?;
                tokens.import_ctx(input, token.ctx)?
            }
            TokenOrigin::AttrArgs(at) => {
                let args = call.attr_args().ok_or(foreign)?;
                let token = args.tokens().get(wide(at)).ok_or(foreign)?;
                tokens.import_ctx(args, token.ctx)?
            }
            TokenOrigin::Def(at) => {
                let body = def.body();
                let token = body.tokens().get(wide(at)).ok_or(foreign)?;
                let parent = tokens.import_ctx(body, token.ctx)?;
                tokens.context(CtxNode { parent, mark: def.mark(def.transparency()) })?
            }
            TokenOrigin::Params(at) => {
                let params = def.params().ok_or(foreign)?;
                let token = params.tokens().get(wide(at)).ok_or(foreign)?;
                let parent = tokens.import_ctx(params, token.ctx)?;
                tokens.context(CtxNode { parent, mark: def.mark(def.transparency()) })?
            }
            // rustc's `def_site`: the root, marked opaque; `call_site` and `mixed_site`: the
            // call's own context, marked.
            TokenOrigin::Made(Transparency::Opaque) => {
                let parent = Ctx::root(def.edition());
                tokens.context(CtxNode { parent, mark: def.mark(Transparency::Opaque) })?
            }
            TokenOrigin::Made(transparency) => {
                let parent = tokens.import_ctx(call.input(), call.site.ctx)?;
                tokens.context(CtxNode { parent, mark: def.mark(transparency) })?
            }
        };
        Ok(ctx)
    }

    /// Context for an explicit `$crate` token transcribed from `origin` (`token-mark-3`):
    /// 1. When the token in `def.body()`/`def.params()` already carries a non-transparent mark
    ///    from an enclosing expansion (e.g. `blaze-zir` `LocalForm::RulesExpanded`), keeps that
    ///    context without pushing this inner macro's mark on top.
    /// 2. Otherwise, when `def.dollar_crate()` overrides `def.site().krate` (a generated macro
    ///    lowered from text), stamps `def.dollar_crate_mark(...)` so `$crate` names the foreign
    ///    crate while non-`$crate` tokens (including `local_inner_macros` bare calls) keep
    ///    `def.site().krate`.
    /// 3. Otherwise returns `Ok(None)` so the caller uses [`Out::ctx_for`].
    pub(crate) fn dollar_crate_ctx(&mut self, origin: TokenOrigin) -> Result<Option<Ctx>, ExpandError> {
        let (src, at) = match origin {
            TokenOrigin::Def(at) => (self.def.body(), at),
            TokenOrigin::Params(at) => match self.def.params() {
                Some(params) => (params, at),
                None => return Err(ExpandError::ForeignOrigin { origin }),
            },
            TokenOrigin::Input(_) | TokenOrigin::AttrArgs(_) | TokenOrigin::Made(_) => return Ok(None),
        };
        let token = src.tokens().get(wide(at)).ok_or(ExpandError::ForeignOrigin { origin })?;
        if src.non_transparent_mark(token.ctx).is_some() {
            return Ok(Some(self.exp.tokens.import_ctx(src, token.ctx)?));
        }
        if self.def.dollar_crate().is_some() {
            let parent = self.exp.tokens.import_ctx(src, token.ctx)?;
            let mark = self.def.dollar_crate_mark(self.def.transparency());
            return Ok(Some(self.exp.tokens.context(CtxNode { parent, mark })?));
        }
        Ok(None)
    }

    /// A token the expansion makes.
    pub(crate) fn made(
        &mut self,
        kind: TokenKind,
        text: &str,
        transparency: Transparency,
    ) -> Result<(), ExpandError> {
        self.push(kind, text, TokenOrigin::Made(transparency))
    }

    /// Writes `code`, made with `transparency`: a run of letters, digits, `_` and `$` is an
    /// identifier (`$crate` one), each other character a punct, joined to the next when that is
    /// a punct too, and a bracket a group's delimiter. Spaces only separate. `code` is ASCII.
    pub(crate) fn made_code(
        &mut self,
        code: &str,
        transparency: Transparency,
    ) -> Result<(), ExpandError> {
        let bytes = code.as_bytes();
        let word = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'$';
        let delim = |byte: u8| b"()[]{}".contains(&byte);
        let mut at = 0;
        while let Some(&byte) = bytes.get(at) {
            if byte == b' ' {
                at += 1;
                continue;
            }
            if word(byte) {
                let start = at;
                while bytes.get(at).map_or(false, |&it| word(it)) {
                    at += 1;
                }
                let ident = TokenKind::Ident { raw: crate::tokens::Raw::No, spacing: Spacing::Alone };
                self.made(ident, code.get(start..at).ok_or(StreamError::TooLarge { table: Table::Text })?, transparency)?;
                continue;
            }
            let kind = match byte {
                b'(' => TokenKind::Open(Delim::Paren),
                b')' => TokenKind::Close(Delim::Paren),
                b'[' => TokenKind::Open(Delim::Bracket),
                b']' => TokenKind::Close(Delim::Bracket),
                b'{' => TokenKind::Open(Delim::Brace),
                b'}' => TokenKind::Close(Delim::Brace),
                _ => {
                    let joined = bytes.get(at + 1).map_or(false, |&next| {
                        next.is_ascii_punctuation() && !word(next) && !delim(next)
                    });
                    let spacing = if joined { Spacing::Joint } else { Spacing::Alone };
                    TokenKind::Punct { char: char::from(byte), spacing }
                }
            };
            self.made(kind, "", transparency)?;
            at += 1;
        }
        Ok(())
    }

    /// `#[automatically_derived]`, made def-site.
    pub(crate) fn automatically_derived(&mut self) -> Result<(), ExpandError> {
        let opaque = Transparency::Opaque;
        self.made(TokenKind::Punct { char: '#', spacing: Spacing::Alone }, "", opaque)?;
        self.made(TokenKind::Open(Delim::Bracket), "", opaque)?;
        let ident = TokenKind::Ident { raw: crate::tokens::Raw::No, spacing: Spacing::Alone };
        self.made(ident, "automatically_derived", opaque)?;
        self.made(TokenKind::Close(Delim::Bracket), "", opaque)
    }

    pub(crate) fn note(&mut self, text: &str) -> Result<Text, ExpandError> {
        Ok(self.exp.note(text)?)
    }

    pub(crate) fn note_display(
        &mut self,
        value: &impl core::fmt::Display,
    ) -> Result<Text, ExpandError> {
        Ok(self.exp.note_display(value)?)
    }

    pub(crate) fn diagnose(&mut self, diagnostic: Diagnostic) {
        self.exp.diagnostics.push(diagnostic);
    }

    /// The expansion: with an error ([`Diagnostic::is_error`]), no tokens (the call's error is all it makes); else
    /// its nested calls listed.
    fn finish(mut self, blaze_edition: Option<BlazeEdition>) -> Result<Expanded<'a>, ExpandError> {
        if self.exp.diagnostics.iter().any(Diagnostic::is_error) {
            self.exp.tokens.clear();
            self.exp.origins.truncate(0);
            self.exp.holes.truncate(0);
            return Ok(Expanded::Expansion(self.exp));
        }
        self.exp.nested = nested::find_calls(&self.exp.tokens, self.alloc)?;
        let calls = &mut self.exp.nested;
        check_generated_macros(calls.as_slice(), blaze_edition)?;
        if self.def.at().local_inner == LocalInner::Yes {
            for call in calls.iter_mut() {
                let single = call.path.end - call.path.start == 1;
                let from_def = matches!(self.exp.origins.get(wide(call.path.start)), Some(TokenOrigin::Def(_)));
                if single && from_def {
                    call.scope = PathScope::DefCrate;
                }
            }
        }
        Ok(Expanded::Expansion(self.exp))
    }
}

#[cfg(test)]
mod edition_policy_tests {
    use core::{cell::Cell, fmt::Write};

    use blaze_id::{ContentId, CrateItemKey};
    use blaze_own::{Alloc, HeapArena, testing::heap};

    use crate::{
        BlazeEdition, BuiltinDerive, BuiltinFn, Call, CallSite, DefAt, DefSite, DeriveFacts,
        Edition, ExpandCx, ExpandError, Expanded, Expansion, Export, ForbiddenMacroKind, GuardedString,
        GuardedVec, HostError, IncludeAs, Included, LitKind, LocalInner, MacroDefinition, NestedKind,
        Place, PlaceOf, ProcCall, ProcKind, Produced, Reads, Spacing, TokenKind, TokenOrigin,
        TokenStream, Transparency, check_macro_allowed, check_macro_allowed_for_cx, expand,
        expand_prepared, lex, prepare, prepare_for_edition,
    };

    const SITE: CallSite = CallSite::root(Edition::E2024);
    const SYNTAX: &str = "comptime fn id(comptime T: type) -> type { T } \
        fn f(x: u32) -> u32 { let y = x |> inc; y.match { v => v } }";

    fn at() -> DefAt {
        DefAt {
            site: DefSite { krate: CrateItemKey(ContentId([1; 32])), module: None },
            edition: SITE.edition,
            export: Export::Local,
            local_inner: LocalInner::No,
            transparency: None,
        }
    }

    const CORE_KRATE: CrateItemKey = CrateItemKey(ContentId([0xC0; 32]));

    struct Cx {
        edition: Option<BlazeEdition>,
        ran: Cell<bool>,
    }

    impl ExpandCx for Cx {
        fn blaze_edition(&self) -> Option<BlazeEdition> { self.edition }
        fn allows_library_macros(&self, krate: CrateItemKey) -> bool { krate == CORE_KRATE }
        fn env(&self, _: &str) -> Result<Option<&str>, HostError> { Ok(None) }
        fn cfg(&self, _: &TokenStream<'_>) -> Result<bool, HostError> { Ok(false) }
        fn place(&self, _: PlaceOf) -> Result<Place<'_>, HostError> { Ok(Place::Text("lib.rs")) }

        fn include(&self, path: &str, how: IncludeAs) -> Result<Included<'_>, HostError> {
            assert_eq!(how, IncludeAs::Tokens);
            Ok(match path {
                "rules.rs" => Included::Bytes(b"macro_rules! hidden { () => {} }"),
                "macro.rs" => Included::Bytes(b"macro hidden() {}"),
                "syntax.rs" => Included::Bytes(SYNTAX.as_bytes()),
                "call.rs" => Included::Bytes(b"make!(x);"),
                "cycle.rs" => Included::Bytes(br#"include!("cycle.rs")"#),
                _ => Included::Missing,
            })
        }

        fn run_proc_macro<'a>(
            &self,
            _: &MacroDefinition<'_>,
            _: ProcCall<'_>,
            alloc: Alloc<'a>,
        ) -> Result<Produced<'a>, HostError> {
            self.ran.set(true);
            let tokens = crate::ok(lex("Made", SITE.edition, alloc));
            with alloc = alloc {
                let mut origins = GuardedVec::empty();
                origins.push(TokenOrigin::Made(Transparency::Transparent));
                Ok(Produced {
                    tokens,
                    origins,
                    reads: Reads::new_in(alloc),
                    diagnostics: GuardedVec::empty(),
                    text: GuardedVec::empty(),
                })
            }
        }
    }

    fn clean(result: Result<Expanded<'_>, ExpandError>) {
        assert!(matches!(result, Ok(Expanded::Expansion(exp))
            if !exp.tokens.is_empty() && exp.diagnostics.is_empty()));
    }

    #[test]
    fn clone_in_copies_macro_definitions_into_the_target_arena() {
        let target = HeapArena::new();
        let alloc = target.alloc();
        let (derive, declarative) = {
            let source = HeapArena::new();
            let src = source.alloc();
            let proc_def = crate::ok(MacroDefinition::proc_macro(
                at().site.krate, ProcKind::Derive, "Make", &["first", "second"], at(), src,
            ));
            let before = target.used();
            let derive = proc_def.clone_in(alloc);
            // The proc macro has no tokens, so only its name table needs storage.
            assert!(target.used() > before);
            assert_eq!(derive.content(), proc_def.content());

            let params = crate::ok(lex("$x:expr", SITE.edition, src));
            let body = crate::ok(lex("$crate::make($x)", SITE.edition, src));
            let def = MacroDefinition::macro2(Some(params), body, at())
                .with_dollar_crate(Some(CORE_KRATE))
                .with_library_macro(true);
            let declarative = def.clone_in(alloc);
            assert_eq!(declarative.content(), def.content());
            (derive, declarative)
        };
        assert_eq!(derive.proc_name(), Some("Make"));
        assert!(derive.helpers().eq(["first", "second"]));
        assert_eq!(declarative.dollar_crate(), Some(CORE_KRATE));
        assert!(declarative.is_library_macro());
        assert!(declarative.body().allocator().same(alloc));
        assert!(declarative.params().is_some_and(|p| p.allocator().same(alloc)));
    }

    #[test]
    fn rust_2024_macros_expand_only_for_legacy_callers_even_when_already_prepared() {
        let alloc = heap().alloc();
        let rules = || crate::ok(lex("() => { Made }", SITE.edition, alloc));
        let proc_def = |kind| {
            crate::ok(MacroDefinition::proc_macro(at().site.krate, kind, "make", &[], at(), alloc))
        };
        let args = TokenStream::new_in(alloc);
        let item = crate::ok(lex("struct Input;", SITE.edition, alloc));
        let bang = Call::fn_like(&args, SITE);
        let derive = Call::derive(&item, DeriveFacts::PLAIN, SITE);
        let attr = Call::attr(None, &item, SITE);
        use ForbiddenMacroKind::{Macro2, MacroRules, ProcMacro};
        for (def, call, kind, construct) in [
            (MacroDefinition::rules(rules(), at()), &bang, MacroRules, "macro_rules!"),
            (MacroDefinition::macro2(None, rules(), at()), &bang, Macro2, "`macro`"),
            (proc_def(ProcKind::FnLike), &bang, ProcMacro(ProcKind::FnLike), "function-like"),
            (proc_def(ProcKind::Derive), &derive, ProcMacro(ProcKind::Derive), "#[derive(...)]"),
            (proc_def(ProcKind::Attr), &attr, ProcMacro(ProcKind::Attr), "proc-macro attribute"),
        ] {
            let legacy = Cx { edition: None, ran: Cell::new(false) };
            let prepared = crate::ok(prepare_for_edition(&def, None));
            clean(expand(&def, call, &legacy, alloc));
            assert_eq!(legacy.ran.get(), matches!(kind, ProcMacro(_)));

            for edition in BlazeEdition::ALL {
                let cx = Cx { edition: Some(edition), ran: Cell::new(false) };
                let expected = ExpandError::MacrosForbiddenInBlazeEdition { edition, kind };
                assert_eq!(prepare_for_edition(&def, Some(edition)).err(), Some(expected));
                assert_eq!(expand(&def, call, &cx, alloc).err(), Some(expected));
                assert_eq!(expand_prepared(&prepared, call, &cx, alloc).err(), Some(expected));
                assert!(!cx.ran.get());

                let mut message = GuardedString::new_in(alloc);
                crate::ok(write!(message, "{expected}"));
                for hint in [
                    edition.manifest(), construct, "#[blaze::reflect]", "inline for", "comptime fn(...) -> type",
                ] {
                    assert!(message.as_str().contains(hint), "{}", message.as_str());
                }
            }
        }
    }

    fn builtin<'a>(which: BuiltinFn, args: &TokenStream<'_>, cx: &Cx, alloc: Alloc<'a>) -> Expansion<'a> {
        let def = MacroDefinition::builtin_fn(which, at(), alloc);
        let call = Call::fn_like(args, SITE);
        let Expanded::Expansion(exp) = crate::ok(expand(&def, &call, cx, alloc)) else {
            panic!("unexpected eager input");
        };
        assert!(exp.diagnostics.is_empty());
        exp
    }

    #[test]
    fn blaze_include_and_stringify_preserve_type_functions_pipes_and_postfix_match() {
        let alloc = heap().alloc();
        let path = crate::ok(lex(r#""syntax.rs""#, SITE.edition, alloc));
        let source = crate::ok(lex(SYNTAX, SITE.edition, alloc));
        for edition in BlazeEdition::ALL {
            let cx = Cx { edition: Some(edition), ran: Cell::new(false) };
            let included = builtin(BuiltinFn::Include, &path, &cx, alloc);
            assert!(included.nested.is_empty());
            let tokens = &included.tokens;
            assert_eq!(tokens.tokens(), source.tokens());
            assert_eq!(tokens.text_table(), source.text_table());
            // The parser glues the pipe from two punctuations. The dot touches an identifier.
            assert!(tokens.tokens().windows(2).any(|pair| matches!(
                (pair[0].kind, pair[1].kind),
                (TokenKind::Punct { char: '|', spacing: Spacing::Joint }, TokenKind::Punct { char: '>', .. })
            )));
            assert!(tokens.tokens().windows(2).any(|pair| {
                matches!(pair[0].kind, TokenKind::Punct { char: '.', spacing: Spacing::JointHidden })
                    && tokens.text_of(&pair[1]) == "match"
            }));
            let printed = builtin(BuiltinFn::Stringify, tokens, &cx, alloc);
            assert_eq!(printed.tokens.len(), 1);
            assert!(matches!(printed.tokens.tokens()[0].kind, TokenKind::Literal { kind: LitKind::Str, .. }));
            assert_eq!(printed.tokens.text_at(0), SYNTAX);
        }
    }

    #[test]
    fn cyclic_include_and_recursive_rule_stop_at_the_callers_limit() {
        use crate::{Depth, LimitReached, RecursionLimit};
        let alloc = heap().alloc();
        let cx = Cx { edition: None, ran: Cell::new(false) };
        let limit = RecursionLimit { most: 3 };
        for edition in [Edition::E2015, Edition::E2018, Edition::E2021, Edition::E2024] {
            let site = CallSite::root(edition);
            let location = DefAt { edition, ..at() };
            let body = crate::ok(lex("() => { again!() }", edition, alloc));
            for (def, name, args) in [
                (MacroDefinition::builtin_fn(BuiltinFn::Include, location, alloc), "include", r#""cycle.rs""#),
                (MacroDefinition::rules(body, location), "again", ""),
            ] {
                let mut input = crate::ok(lex(args, edition, alloc));
                let mut depth = Depth::SOURCE;
                for step in 0..=limit.most {
                    let call = Call::fn_like(&input, site);
                    let Expanded::Expansion(mut exp) = crate::ok(expand(&def, &call, &cx, alloc)) else {
                        panic!("literal arguments need no eager calls");
                    };
                    let [next] = exp.nested.as_slice() else { panic!("one recursive call") };
                    assert_eq!(exp.tokens.text_at(next.path.to_usize().start), name);
                    if step == limit.most {
                        assert_eq!(depth.deeper(limit), Err(LimitReached { limit }));
                        break;
                    }
                    depth = crate::ok(depth.deeper(limit));
                    exp.tokens.seal(ContentId([crate::ok(u8::try_from(step)); 32]));
                    input = crate::ok(exp.tokens.copy_in(next.inner().to_usize(), alloc));
                }
            }
        }
        let max = RecursionLimit { most: u32::MAX };
        assert_eq!(Depth(u32::MAX).deeper(max), Err(LimitReached { limit: max }));
    }

    #[test]
    fn included_call_is_refused_when_resolved_to_a_prepared_proc_macro() {
        let alloc = heap().alloc();
        let path = crate::ok(lex(r#""call.rs""#, SITE.edition, alloc));
        let kind = ProcKind::FnLike;
        let def = crate::ok(MacroDefinition::proc_macro(at().site.krate, kind, "make", &[], at(), alloc));
        let prepared = crate::ok(prepare_for_edition(&def, None));
        for edition in BlazeEdition::ALL {
            let cx = Cx { edition: Some(edition), ran: Cell::new(false) };
            let included = builtin(BuiltinFn::Include, &path, &cx, alloc);
            let [nested] = included.nested.as_slice() else { panic!("expected one nested call") };
            assert_eq!(nested.kind, NestedKind::FnLike);
            assert_eq!(included.tokens.text_at(nested.path.to_usize().start), "make");
            let input = crate::ok(included.tokens.copy_in(nested.inner().to_usize(), alloc));
            assert_eq!(input.text_at(0), "x");
            let call = Call::fn_like(&input, SITE);
            assert_eq!(
                expand_prepared(&prepared, &call, &cx, alloc).err(),
                Some(ExpandError::MacrosForbiddenInBlazeEdition { edition, kind: ForbiddenMacroKind::ProcMacro(kind) }),
            );
            assert!(!cx.ran.get());
        }
    }

    #[test]
    fn blaze_keeps_compiler_functions_and_derives() {
        let alloc = heap().alloc();
        let args = crate::ok(lex(r#""a", "b""#, SITE.edition, alloc));
        let predicate = crate::ok(lex("unix", SITE.edition, alloc));
        let copy = MacroDefinition::builtin_derive(BuiltinDerive::Copy, at(), alloc);
        let item = crate::ok(lex("struct Value;", SITE.edition, alloc));
        for edition in BlazeEdition::ALL {
            let cx = Cx { edition: Some(edition), ran: Cell::new(false) };
            for which in [BuiltinFn::Stringify, BuiltinFn::Concat] {
                assert!(!builtin(which, &args, &cx, alloc).tokens.is_empty());
            }
            let cfg = builtin(BuiltinFn::Cfg, &predicate, &cx, alloc);
            assert_eq!(cfg.tokens.len(), 1);
            assert_eq!(cfg.tokens.text_at(0), "false");
            clean(expand(&copy, &Call::derive(&item, DeriveFacts::PLAIN, SITE), &cx, alloc));
            assert!(!cx.ran.get());
        }
    }

    #[test]
    fn include_cannot_introduce_declarative_macros_in_blaze() {
        let alloc = heap().alloc();
        let def = MacroDefinition::builtin_fn(BuiltinFn::Include, at(), alloc);
        for (path, expression, kind) in [
            (r#""rules.rs""#, r#"concat!("rules", ".rs")"#, ForbiddenMacroKind::MacroRules),
            (r#""macro.rs""#, r#"concat!("macro", ".rs")"#, ForbiddenMacroKind::Macro2),
        ] {
            let input = crate::ok(lex(path, SITE.edition, alloc));
            let call = Call::fn_like(&input, SITE);
            let rust = Cx { edition: None, ran: Cell::new(false) };
            let cached = builtin(BuiltinFn::Include, &input, &rust, alloc);
            assert!(!cached.tokens.is_empty());
            assert_eq!(crate::check_generated_macros(cached.nested.as_slice(), None), Ok(()));
            let nested = crate::ok(lex(expression, SITE.edition, alloc));
            let answers = [&input];
            for edition in BlazeEdition::ALL {
                let cx = Cx { edition: Some(edition), ran: Cell::new(false) };
                let expected = Some(ExpandError::MacrosForbiddenInBlazeEdition { edition, kind });
                assert_eq!(crate::check_generated_macros(cached.nested.as_slice(), Some(edition)).err(), expected);
                assert_eq!(expand(&def, &call, &cx, alloc).err(), expected);
                let mut eager = Call::fn_like(&nested, SITE);
                assert!(matches!(
                    expand(&def, &eager, &cx, alloc),
                    Ok(Expanded::NeedsExpanded(calls)) if calls.len() == 1
                ));
                eager.eager.answers = &answers;
                assert_eq!(expand(&def, &eager, &cx, alloc).err(), expected);
            }
        }
    }

    #[test]
    fn blaze_edition_allows_stdlib_declarative_macros_but_refuses_user_macros() {
        let alloc = heap().alloc();
        let core_at = DefAt {
            site: DefSite { krate: CORE_KRATE, module: None },
            export: Export::Exported,
            ..at()
        };
        let user_at = at();
        let cases = [
            (
                "($left:expr, $right:expr $(,)?) => { if !($left == $right) { panic!() } }",
                "1, 1",
            ),
            (
                "($dst:expr, $($arg:tt)*) => { $dst.write_fmt($crate::format_args!($($arg)*)) }",
                "f, \"hi\"",
            ),
            (
                "($expression:expr, $pattern:pat $(,)?) => { match $expression { $pattern => true, _ => false } }",
                "x, Some(_)",
            ),
        ];

        for (body, args_src) in cases {
            let args = crate::ok(lex(args_src, SITE.edition, alloc));
            let call = Call::fn_like(&args, SITE);

            // Via ExpandCx::allows_library_macros (matching blaze-ladder's core/alloc/std check):
            let core_def = MacroDefinition::rules(crate::ok(lex(body, SITE.edition, alloc)), core_at);
            let core_prepared = crate::ok(prepare(&core_def));

            // Via MacroDefinition::with_library_macro(true) (for check_macro_allowed / prepare_for_edition):
            let marked_def = MacroDefinition::rules(crate::ok(lex(body, SITE.edition, alloc)), user_at)
                .with_library_macro(true);
            let marked_prepared = crate::ok(prepare(&marked_def));

            // Same body in a user crate must remain strictly refused:
            let user_def = MacroDefinition::rules(crate::ok(lex(body, SITE.edition, alloc)), user_at);
            let user_prepared = crate::ok(prepare(&user_def));

            for edition in BlazeEdition::ALL {
                let cx = Cx { edition: Some(edition), ran: Cell::new(false) };

                assert_eq!(check_macro_allowed_for_cx(&core_def, &cx), Ok(()));
                clean(expand(&core_def, &call, &cx, alloc));
                clean(expand_prepared(&core_prepared, &call, &cx, alloc));

                assert_eq!(check_macro_allowed(&marked_def, Some(edition)), Ok(()));
                assert!(prepare_for_edition(&marked_def, Some(edition)).is_ok());
                clean(expand(&marked_def, &call, &cx, alloc));
                clean(expand_prepared(&marked_prepared, &call, &cx, alloc));

                let expected = Some(ExpandError::MacrosForbiddenInBlazeEdition {
                    edition,
                    kind: ForbiddenMacroKind::MacroRules,
                });
                assert_eq!(check_macro_allowed(&user_def, Some(edition)).err(), expected);
                assert_eq!(check_macro_allowed_for_cx(&user_def, &cx).err(), expected);
                assert_eq!(prepare_for_edition(&user_def, Some(edition)).err(), expected);
                assert_eq!(expand(&user_def, &call, &cx, alloc).err(), expected);
                assert_eq!(expand_prepared(&user_prepared, &call, &cx, alloc).err(), expected);
            }
        }

        // Proc macros are NEVER exempted even if originating from a library crate or marked.
        let core_proc = crate::ok(MacroDefinition::proc_macro(CORE_KRATE, ProcKind::FnLike, "p", &[], core_at, alloc))
            .with_library_macro(true);
        let empty = TokenStream::new_in(alloc);
        let call = Call::fn_like(&empty, SITE);
        for edition in BlazeEdition::ALL {
            let cx = Cx { edition: Some(edition), ran: Cell::new(false) };
            let expected = Some(ExpandError::MacrosForbiddenInBlazeEdition {
                edition,
                kind: ForbiddenMacroKind::ProcMacro(ProcKind::FnLike),
            });
            assert_eq!(check_macro_allowed(&core_proc, Some(edition)).err(), expected);
            assert_eq!(check_macro_allowed_for_cx(&core_proc, &cx).err(), expected);
            assert_eq!(expand(&core_proc, &call, &cx, alloc).err(), expected);
            assert!(!cx.ran.get());
        }
    }
}
