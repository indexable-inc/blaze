//! The builtin fn-like macros `println!` and its kin need, written here on the portable form.
//!
//! The eager ones (`concat!`, `concat_bytes!`, `env!`, `option_env!`, `include!`,
//! `include_str!`, `include_bytes!`, `compile_error!`, and the `format_args!` family's template) first list the macro calls in
//! their input as [`Expanded::NeedsExpanded`](crate::Expanded::NeedsExpanded); re-entered with
//! the answers, they read the input with each call replaced by its answer, whose tokens take
//! the origin of the call's path.

use blaze_own::Alloc;
use blaze_own::cap::Vec;
use crate::atoms::wide;
use crate::guarded::{Guarded, guard};
use crate::limit::reserve_table;

use crate::{
    call::Inside,
    cfg::{CfgPredicateError, TrailingComma},
    cx::{ExpandCx, HostAsk, HostError, HostWhy, IncludeAs, Included, Place, PlaceOf, Recorder, RecorderOpts},
    def::BuiltinFn,
    error::{ExpandError, Stream, StreamError, Table, Unbuilt},
    expand::Out,
    expansion::{Diagnostic, Hole, HoleOf, IncludeFailure, NestedKind, Reads, TokenOrigin},
    extent::{After, ExtentError, ExtentWhy, Prefix, Tree, Words},
    literal::{self, Buf, LitError},
    nested,
    tokens::{Delim, Ident, LitKind, Raw, Spacing, TokenKind, TokenStream, Transparency, index},
};

/// What a builtin did: its expansion is in `out`, or it needs its nested calls expanded.
pub(crate) enum Step {
    Done,
    /// The requests are in the expansion's nested column.
    Needs,
}

/// The tokens builtins make: call-site names, def-site `$crate` (rustc's `mixed_site`).
const MADE: Transparency = Transparency::SemiOpaque;

/// Runs the builtin `which`. The expansion's reads go to a [`Recorder`] over `cx` for the run
/// and back after it: the builtins below are given the recorder, never `cx`, so every answer
/// they hold was recorded when it was asked.
pub(crate) fn expand<'a>(
    which: BuiltinFn,
    out: &mut Out<'_, 'a>,
    cx: &impl ExpandCx,
) -> Result<Step, ExpandError> {
    let alloc = out.alloc;
    let mut reads = blaze_own::replace_linear(&mut out.exp.reads, Reads::new_in(alloc));
    let edition = out.call.site.edition;
    let step = {
        let mut rec = Recorder::new(RecorderOpts { cx, reads: &mut reads, edition, scratch: alloc });
        run(which, out, &mut rec)
    };
    out.exp.reads = reads;
    step
}

fn run<'a>(
    which: BuiltinFn,
    out: &mut Out<'_, 'a>,
    rec: &mut Recorder<'_, '_, impl ExpandCx>,
) -> Result<Step, ExpandError> {
    match which {
        BuiltinFn::Concat
        | BuiltinFn::ConcatBytes
        | BuiltinFn::Env
        | BuiltinFn::OptionEnv
        | BuiltinFn::Include
        | BuiltinFn::IncludeStr
        | BuiltinFn::IncludeBytes
        | BuiltinFn::CompileError
        | BuiltinFn::FormatArgs
        | BuiltinFn::FormatArgsNl
        | BuiltinFn::ConstFormatArgs => {
            return with alloc = out.alloc { eager(which, out, rec) };
        }
        BuiltinFn::Stringify => stringify(out)?,
        BuiltinFn::Cfg => cfg(out, rec)?,
        BuiltinFn::CfgSelect => cfg_select(out, rec)?,
        BuiltinFn::Assert => assert(out)?,
        BuiltinFn::Line => place(out, rec, HoleOf::Line)?,
        BuiltinFn::Column => place(out, rec, HoleOf::Column)?,
        BuiltinFn::File => place(out, rec, HoleOf::File)?,
        BuiltinFn::ModulePath => place(out, rec, HoleOf::ModulePath)?,
        BuiltinFn::Panic => panic(out, "panic")?,
        BuiltinFn::Unreachable => panic(out, "unreachable")?,
        BuiltinFn::PatternType => pattern_type(out)?,
        BuiltinFn::Asm => asm(out, "asm")?,
        BuiltinFn::GlobalAsm => asm(out, "global_asm")?,
        BuiltinFn::NakedAsm => asm(out, "naked_asm")?,
        BuiltinFn::TraceMacros | BuiltinFn::LogSyntax => {
            return Err(ExpandError::NotBuilt { what: Unbuilt::BuiltinFn(which) });
        }
    }
    Ok(Step::Done)
}

/// A builtin's input: a stream and, when nested calls were replaced by their answers, each
/// token's origin.
struct Args<'s> {
    stream: &'s TokenStream<'s>,
    from: Option<&'s [TokenOrigin]>,
}

impl Args<'_> {
    /// The `,`-separated arguments, each an expression (rustc's `get_exprs_from_tts`) without
    /// the invisible groups around it, a trailing `,` taken: the parser's list
    /// ([`Words::list`]), so `f::<A, B>()` is one argument.
    fn split<'b>(&self) -> Result<Guarded<'b, Vec<core::ops::Range<usize>>>, ExtentError> using alloc: Alloc<'b> {
        let words = Words::new(self.stream, alloc);
        let mut pieces = words.list(Prefix::Expr, 0..self.stream.len())?;
        for piece in pieces.0.iter_mut() {
            *piece = self.stream.peel_invisible(piece.clone());
        }
        Ok(pieces)
    }

    /// The inside of the `[..]` group that is all of `range`.
    fn bracketed(&self, range: &core::ops::Range<usize>) -> Option<core::ops::Range<usize>> {
        let tokens = self.stream.tokens();
        let whole = range.len() >= 2
            && tokens.get(range.start)?.kind == TokenKind::Open(Delim::Bracket)
            && self.stream.close_of(range.start) == Some(range.end - 1);
        whole.then(|| range.start + 1..range.end - 1)
    }

    /// Where the expression that starts the input ends (rustc's `parse_expr`, as
    /// `expand_assert` reads its condition): a comma in `f::<A, B>()` is in no delimiter but
    /// ends no argument. `None` when the input does not start with an expression, or it is
    /// followed by something other than a `,`.
    fn expr_end(&self, alloc: Alloc<'_>) -> Option<usize> {
        let words = Words::new(self.stream, alloc);
        let end = words.extent(Prefix::Expr, 0, alloc).ok()?;
        match words.after(end) {
            After::End | After::Comma => Some(end),
            After::Other => None,
        }
    }

    /// What one argument is, for the builtins that take literals.
    fn atom(&self, range: core::ops::Range<usize>) -> Atom<'_> {
        let Some(tokens) = self.stream.tokens().get(range.clone()) else {
            return Atom::Other { at: range.start };
        };
        match tokens {
            [token] => match token.kind {
                TokenKind::Literal { kind, suffix_len, .. } => Atom::Lit {
                    kind, text: self.stream.text_of(token), suffix_len, negative: false, at: range.start,
                },
                TokenKind::Ident { raw: Raw::No, .. } => match self.stream.text_of(token) {
                    "true" => Atom::Bool(true),
                    "false" => Atom::Bool(false),
                    _ => Atom::Other { at: range.start },
                },
                TokenKind::Ident { raw: Raw::Yes, .. } | TokenKind::Punct { .. }
                | TokenKind::Open(_) | TokenKind::Close(_) => Atom::Other { at: range.start },
            },
            [minus, number] if matches!(minus.kind, TokenKind::Punct { char: '-', .. }) => {
                let TokenKind::Literal { kind: kind @ (LitKind::Integer | LitKind::Float), suffix_len, .. } = number.kind else {
                    return Atom::Other { at: range.start };
                };
                Atom::Lit { kind, text: self.stream.text_of(number), suffix_len, negative: true, at: range.start + 1 }
            }
            [] | [_, _] | [_, _, _, ..] => Atom::Other { at: range.start },
        }
    }
}

enum Atom<'s> {
    Lit {
        kind: LitKind,
        text: &'s str,
        suffix_len: u32,
        negative: bool,
        at: usize,
    },
    Bool(bool),
    /// Anything else, starting at `at` (the end of the input for an empty argument).
    Other {
        at: usize,
    },
}

/// An eager builtin: its nested calls first, then the builtin on the input with the answers.
fn eager<'a>(
    which: BuiltinFn,
    out: &mut Out<'_, 'a>,
    rec: &mut Recorder<'_, '_, impl ExpandCx>,
) -> Result<Step, ExpandError> using alloc: Alloc<'a> {
    let call = out.call;
    let input = call.input();
    let end = if matches!(which, BuiltinFn::FormatArgs | BuiltinFn::FormatArgsNl | BuiltinFn::ConstFormatArgs)
    {
        // Only the template is expanded first (`format_args!(concat!(..), x)`): the first
        // argument, an expression; one that is none is refused here, where it stops.
        match Words::new(input, alloc).extent(Prefix::Expr, 0, alloc) {
            Ok(first) => first,
            Err(error) => {
                let (message, at) = args_refused(&Args { stream: input, from: None }, error);
                refuse(out, message, at)?;
                return Ok(Step::Done);
            }
        }
    } else {
        input.len()
    };
    let answers = call.eager.answers;
    let mut calls = guard(Vec::new(), alloc);
    nested::visit_calls(input, |nested| {
        if nested.kind == NestedKind::FnLike && wide(nested.args.end) <= end {
            if answers.is_empty() {
                out.exp.nested.try_reserve(1, Table::Tokens)?;
                out.exp.nested.push(nested);
            } else {
                reserve_table(&mut calls.0, 1, Table::Tokens)?;
                calls.0.push(nested);
            }
        }
        Ok(())
    })?;
    if answers.is_empty() {
        if !out.exp.nested.is_empty() {
            return Ok(Step::Needs);
        }
        run_eager(which, &Args { stream: input, from: None }, out, rec)?;
        return Ok(Step::Done);
    }
    let given = index(answers.len());
    let wanted = index(calls.0.len());
    if wanted != given {
        return Err(ExpandError::EagerAnswers { wanted, given });
    }
    let mut stream = TokenStream::new_in(alloc);
    let mut from = guard(Vec::new(), alloc);
    let mut at = 0;
    for (n, (nested, answer)) in calls.0.iter().zip(answers.iter()).enumerate() {
        while at < wide(nested.path.start) {
            reserve_table(&mut from.0, 1, Table::Tokens)?;
            stream.push_from(input, at)?;
            from.0.push(TokenOrigin::Input(index(at)));
            at += 1;
        }
        let in_answer =
            |error| ExpandError::Stream { stream: Some(Stream::Answer(index(n))), error };
        stream.try_reserve(answer.len(), answer.text_table().len()).map_err(in_answer)?;
        reserve_table(&mut from.0, answer.len(), Table::Tokens).map_err(in_answer)?;
        for token in 0..answer.len() {
            stream.push_from(*answer, token).map_err(in_answer)?;
            from.0.push(TokenOrigin::Input(nested.path.start));
        }
        at = wide(nested.args.end);
    }
    while at < input.len() {
        reserve_table(&mut from.0, 1, Table::Tokens)?;
        stream.push_from(input, at)?;
        from.0.push(TokenOrigin::Input(index(at)));
        at += 1;
    }
    run_eager(which, &Args { stream: &stream, from: Some(from.0.as_slice()) }, out, rec)?;
    Ok(Step::Done)
}

fn run_eager(
    which: BuiltinFn,
    args: &Args<'_>,
    out: &mut Out<'_, '_>,
    rec: &mut Recorder<'_, '_, impl ExpandCx>,
) -> Result<(), ExpandError> {
    match which {
        BuiltinFn::Concat => concat(args, out),
        BuiltinFn::ConcatBytes => concat_bytes(args, out),
        BuiltinFn::Env => env(args, out, rec, Optional::No),
        BuiltinFn::OptionEnv => env(args, out, rec, Optional::Yes),
        BuiltinFn::Include => include(args, out, rec, Inclusion::Tokens),
        BuiltinFn::IncludeStr => include(args, out, rec, Inclusion::Str),
        BuiltinFn::IncludeBytes => include(args, out, rec, Inclusion::Bytes),
        BuiltinFn::CompileError => compile_error(args, out),
        BuiltinFn::FormatArgs | BuiltinFn::ConstFormatArgs => format_args(args, out, Newline::No),
        BuiltinFn::FormatArgsNl => format_args(args, out, Newline::Yes),
        BuiltinFn::Stringify | BuiltinFn::Cfg | BuiltinFn::CfgSelect | BuiltinFn::Assert
        | BuiltinFn::Line | BuiltinFn::Column | BuiltinFn::File | BuiltinFn::ModulePath
        | BuiltinFn::Panic | BuiltinFn::Unreachable | BuiltinFn::PatternType | BuiltinFn::Asm
        | BuiltinFn::GlobalAsm | BuiltinFn::NakedAsm | BuiltinFn::TraceMacros | BuiltinFn::LogSyntax => {
            Err(ExpandError::NotBuilt { what: Unbuilt::BuiltinFn(which) })
        }
    }
}

/// A builtin's own error about its arguments.
fn refuse(
    out: &mut Out<'_, '_>,
    message: &str,
    at: Option<TokenOrigin>,
) -> Result<(), ExpandError> {
    let message = out.note(message)?;
    out.diagnose(Diagnostic::Builtin { message, at });
    Ok(())
}

/// The refusal of arguments that are no `,`-separated list of expressions, and where the
/// parser stops.
fn args_refused(args: &Args<'_>, error: ExtentError) -> (&'static str, Option<TokenOrigin>) {
    let message = match error.why {
        ExtentWhy::Unseparated => "expected `,` between the arguments",
        ExtentWhy::Refused | ExtentWhy::Trailing | ExtentWhy::Unbalanced => "an argument is not an expression",
    };
    (message, at_token(args, wide(error.token)))
}

/// The builtin's arguments ([`Args::split`]), or `None` with their refusal diagnosed.
fn arguments<'b>(
    args: &Args<'_>,
    out: &mut Out<'_, 'b>,
) -> Result<Option<Guarded<'b, Vec<core::ops::Range<usize>>>>, ExpandError> {
    let split = with alloc = out.alloc { args.split() };
    match split {
        Ok(pieces) => Ok(Some(pieces)),
        Err(error) => {
            let (message, at) = args_refused(args, error);
            refuse(out, message, at)?;
            Ok(None)
        }
    }
}

/// Where argument token `at` is, or the end of the input.
fn at_token(args: &Args<'_>, at: usize) -> Option<TokenOrigin> {
    args.stream.tokens().get(at)?;
    match args.from {
        Some(from) => from.get(at).copied(),
        None => Some(TokenOrigin::Input(index(at))),
    }
}

/// The value of a string literal argument, into `value`.
fn string_arg(
    args: &Args<'_>,
    range: core::ops::Range<usize>,
    value: &mut Buf<'_>,
) -> Result<(), (LitError, Option<TokenOrigin>)> {
    match args.atom(range) {
        Atom::Lit { kind, text, suffix_len, negative: false, at } => {
            literal::string_value(kind, text, suffix_len, value)
                .map_err(|it| (it, at_token(args, at)))
        }
        Atom::Lit { at, .. } | Atom::Other { at } => {
            Err((LitError::NotAString, at_token(args, at)))
        }
        Atom::Bool(_) => Err((LitError::NotAString, None)),
    }
}

/// Pushes a made string literal whose value is `value`.
fn push_str_literal(
    out: &mut Out<'_, '_>,
    value: &str,
) -> Result<(), ExpandError> {
    let mut text = Buf::new_in(out.alloc);
    literal::escape_str(value, &mut text)?;
    let kind = TokenKind::Literal { kind: LitKind::Str, suffix_len: 0, spacing: Spacing::Alone };
    out.made(kind, text.as_str(), MADE)
}

fn ident(out: &mut Out<'_, '_>, name: &str) -> Result<(), ExpandError> {
    out.made(TokenKind::Ident { raw: Raw::No, spacing: Spacing::Alone }, name, MADE)
}

fn punct(
    out: &mut Out<'_, '_>,
    char: char,
    spacing: Spacing,
) -> Result<(), ExpandError> {
    out.made(TokenKind::Punct { char, spacing }, "", MADE)
}

/// `::name` for each name, after `$crate`.
fn crate_path(
    out: &mut Out<'_, '_>,
    names: &[&str],
) -> Result<(), ExpandError> {
    ident(out, "$crate")?;
    for name in names {
        punct(out, ':', Spacing::Joint)?;
        punct(out, ':', Spacing::Alone)?;
        ident(out, name)?;
    }
    Ok(())
}

fn concat(
    args: &Args<'_>,
    out: &mut Out<'_, '_>,
) -> Result<(), ExpandError> {
    let mut value = Buf::new_in(out.alloc);
    let Some(pieces) = arguments(args, out)? else { return Ok(()) };
    for range in pieces.0.iter().cloned() {
        match args.atom(range) {
            Atom::Lit { kind, text, suffix_len, negative, at } => {
                if let Err(error) =
                    literal::concat_piece(kind, text, suffix_len, negative, &mut value)
                {
                    return refuse(out, error.message(), at_token(args, at));
                }
            }
            Atom::Bool(value_of) => {
                let text = if value_of { "true" } else { "false" };
                value.push_output(text)?;
            }
            Atom::Other { at } => {
                return refuse(out, "expected a literal", at_token(args, at));
            }
        }
    }
    push_str_literal(out, value.as_str())
}

/// `concat_bytes!`: byte and byte string literals, and arrays (`[1, b'a']`, `[b'a'; 3]`) of
/// byte and `u8` literals, as one byte string literal (rustc's `expand_concat_bytes`).
fn concat_bytes(
    args: &Args<'_>,
    out: &mut Out<'_, '_>,
) -> Result<(), ExpandError> {
    with alloc = out.alloc {
        concat_bytes_in(args, out)
    }
}

fn concat_bytes_in(args: &Args<'_>, out: &mut Out<'_, '_>) -> Result<(), ExpandError> using alloc: Alloc<'_> {
    let mut value = Buf::new_in(alloc);
    let words = Words::new(args.stream, alloc);
    // Syntax errors anywhere in the argument list take priority over the first
    // invalid byte. Consume each expression's tree while the parser has it.
    let mut bytes: Result<(), (&'static str, Option<TokenOrigin>)> = Ok(());
    let parsed = words.visit_list(Prefix::Expr, 0..args.stream.len(), |piece, tree| {
        if bytes.is_err() {
            return;
        }
        let range = args.stream.peel_invisible(piece);
        bytes = if args.bracketed(&range).is_some() {
            bytes_array(args, tree, range, &mut value)
        } else {
            match args.atom(range) {
                Atom::Lit { kind, text, suffix_len, negative: false, at } => {
                    literal::bytes_piece(kind, text, suffix_len, &mut value)
                        .map_err(|error| (error.message(), at_token(args, at)))
                }
                Atom::Lit { at, .. } | Atom::Other { at } => Err(("expected a byte literal", at_token(args, at))),
                Atom::Bool(_) => Err(("cannot concatenate a boolean literal", None)),
            }
            Atom::Lit { at, .. } | Atom::Other { at } => Err(("expected a byte literal", at_token(args, at))),
            Atom::Bool(_) => Err(("cannot concatenate a boolean literal", None)),
        };
    });
    if let Err(error) = parsed {
        let (message, at) = args_refused(args, error);
        return refuse(out, message, at);
    }
    if let Err((message, at)) = bytes {
        return refuse(out, message, at);
    }
    let kind =
        TokenKind::Literal { kind: LitKind::ByteStr, suffix_len: 0, spacing: Spacing::Alone };
    out.made(kind, value.as_str(), MADE)
}

/// The bytes of the `concat_bytes!` array `[..]` that is all of `array`, appended to `value`;
/// or the refusal and where. Its elements are the parser's (`ARRAY_EXPR`'s children), a
/// repeat `[b; n]` the one with a `;`.
fn bytes_array(
    args: &Args<'_>,
    tree: &Tree<'_>,
    array: core::ops::Range<usize>,
    value: &mut Buf<'_>,
) -> Result<(), (&'static str, Option<TokenOrigin>)> {
    let element = |range: core::ops::Range<usize>| -> Result<u8, (&'static str, Option<TokenOrigin>)> {
        if args.bracketed(&range).is_some() {
            return Err(("cannot concatenate a doubly nested array", at_token(args, range.start)));
        }
        match args.atom(range) {
            Atom::Lit { kind, text, suffix_len, negative: false, at } => {
                literal::byte_element(kind, text, suffix_len)
                    .map_err(|error| (error.message(), at_token(args, at)))
            }
            Atom::Lit { at, .. } | Atom::Other { at } => {
                Err(("expected a byte or a `u8` literal", at_token(args, at)))
            }
            Atom::Bool(_) => Err(("cannot concatenate a boolean literal", None)),
        }
    };
    let root = 0;
    let mut elements = tree.children(root).filter(|&child| !tree.is_token(child)).map(|child| args.stream.peel_invisible(tree.range(child)));
    if tree.child(root, parser::SyntaxKind::SEMICOLON).is_some() {
        let (Some(byte), Some(count)) = (elements.next(), elements.next()) else {
            return Err(("the repeated array does not parse", at_token(args, array.start)));
        };
        let byte = element(byte)?;
        let count_at = at_token(args, count.start);
        let too_large = ("the repeated array is too large", count_at);
        let invalid = ("the repeat count is not an integer literal", count_at);
        let count = match args.atom(count) {
            Atom::Lit { kind: LitKind::Integer, text, suffix_len, negative: false, .. } => {
                literal::integer_of(text, suffix_len).map_err(|error| {
                    if error == LitError::IntegerTooLarge { too_large } else { invalid }
                })?
            }
            Atom::Lit { .. } | Atom::Bool(_) | Atom::Other { .. } => return Err(invalid),
        };
        let count = usize::try_from(count).map_err(|_| too_large)?;
        // Charge the entire escaped repeat before materializing any copies.
        let mut escaped = Buf::new_in(value.allocator());
        literal::escape_bytes(&[byte], &mut escaped).map_err(|_| too_large)?;
        let additional = count.checked_mul(escaped.len()).ok_or(too_large)?;
        value.check_output(additional).map_err(|_| too_large)?;
        for _ in 0..count {
            value.push_str(escaped.as_str());
        }
        return Ok(());
    }
    for range in elements {
        let at = range.start;
        literal::escape_bytes(&[element(range)?], value)
            .map_err(|_| ("the array is too large", at_token(args, at)))?;
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Optional {
    No,
    Yes,
}

fn env(
    args: &Args<'_>,
    out: &mut Out<'_, '_>,
    rec: &mut Recorder<'_, '_, impl ExpandCx>,
    optional: Optional,
) -> Result<(), ExpandError> {
    let Some(pieces) = arguments(args, out)? else { return Ok(()) };
    let (name_range, message_range) = match pieces.0.as_slice() {
        [name] => (name, None),
        [name, message] if optional == Optional::No => (name, Some(message)),
        [] | [_, _] | [_, _, _, ..] => {
            let message = if optional == Optional::Yes {
                "`option_env!` takes 1 argument"
            } else {
                "`env!` takes 1 or 2 arguments"
            };
            return refuse(out, message, None);
        }
    };
    let mut name = Buf::new_in(out.alloc);
    if let Err((error, at)) = string_arg(args, name_range.clone(), &mut name) {
        return refuse(out, error.message(), at);
    }
    let mut message = Buf::new_in(out.alloc);
    if let Some(range) = message_range {
        if let Err((error, at)) = string_arg(args, range.clone(), &mut message) {
            return refuse(out, error.message(), at);
        }
    }
    let value = rec.env(name.as_str())?;
    match (value, optional) {
        (Some(value), Optional::No) => push_str_literal(out, value),
        (None, Optional::No) => {
            let name = out.note(name.as_str())?;
            let message = if message_range.is_some() { Some(out.note(message.as_str())?) } else { None };
            out.diagnose(Diagnostic::EnvNotDefined { name, message });
            Ok(())
        }
        // `$crate::option::Option::Some::<&'static str>("value")`, or `None::<..>`.
        (value, Optional::Yes) => {
            crate_path(out, &["option", "Option", if value.is_some() { "Some" } else { "None" }])?;
            punct(out, ':', Spacing::Joint)?;
            punct(out, ':', Spacing::Alone)?;
            // astlog-ignore: expand-hand-extent (a token the expansion writes)
            punct(out, '<', Spacing::Alone)?;
            // `&` is not joined to the lifetime after it: `&'` is no operator.
            punct(out, '&', Spacing::Alone)?;
            punct(out, '\'', Spacing::Joint)?;
            ident(out, "static")?;
            ident(out, "str")?;
            // astlog-ignore: expand-hand-extent (a token the expansion writes)
            punct(out, '>', Spacing::Alone)?;
            if let Some(value) = value {
                out.made(TokenKind::Open(Delim::Paren), "", MADE)?;
                push_str_literal(out, value)?;
                out.made(TokenKind::Close(Delim::Paren), "", MADE)?;
            }
            Ok(())
        }
    }
}

/// What an include makes of its file.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Inclusion {
    /// `include!`: the file's tokens.
    Tokens,
    /// `include_str!`: a string literal.
    Str,
    /// `include_bytes!`: a byte string literal.
    Bytes,
}

fn include(
    args: &Args<'_>,
    out: &mut Out<'_, '_>,
    rec: &mut Recorder<'_, '_, impl ExpandCx>,
    inclusion: Inclusion,
) -> Result<(), ExpandError> {
    let Some(pieces) = arguments(args, out)? else { return Ok(()) };
    let [range] = pieces.0.as_slice() else {
        return refuse(out, "expected one string literal: the path", None);
    };
    let mut path = Buf::new_in(out.alloc);
    if let Err((error, at)) = string_arg(args, range.clone(), &mut path) {
        return refuse(out, error.message(), at);
    }
    let how = match inclusion {
        Inclusion::Tokens => IncludeAs::Tokens,
        Inclusion::Str => IncludeAs::Str,
        Inclusion::Bytes => IncludeAs::Bytes,
    };
    // The recorder has recorded the read (under the root-relative path, D60) by now.
    let bytes = match rec.include(path.as_str(), how)? {
        Included::Bytes(bytes) | Included::At { bytes, .. } => bytes,
        Included::Missing | Included::MissingAt { .. } => {
            let path = out.note(path.as_str())?;
            out.diagnose(Diagnostic::Include { path, why: IncludeFailure::Missing });
            return Ok(());
        }
        Included::Outside => {
            let path = out.note(path.as_str())?;
            out.diagnose(Diagnostic::Include { path, why: IncludeFailure::Outside });
            return Ok(());
        }
    };
    let not_utf8 = |out: &mut Out<'_, '_>| -> Result<(), ExpandError> {
        let path = out.note(path.as_str())?;
        out.diagnose(Diagnostic::Include { path, why: IncludeFailure::NotUtf8 });
        Ok(())
    };
    match inclusion {
        Inclusion::Str => match core::str::from_utf8(bytes) {
            Ok(text) => push_str_literal(out, text),
            Err(_) => not_utf8(out),
        },
        Inclusion::Tokens => match core::str::from_utf8(bytes) {
            Ok(text) => included_tokens(out, path.as_str(), text),
            Err(_) => not_utf8(out),
        },
        Inclusion::Bytes => {
            let mut text = Buf::new_in(out.alloc);
            literal::escape_bytes(bytes, &mut text)?;
            let kind = TokenKind::Literal {
                kind: LitKind::ByteStr,
                suffix_len: 0,
                spacing: Spacing::Alone,
            };
            out.made(kind, text.as_str(), MADE)
        }
    }
}

/// `include!`'s tokens: the file's text without a byte order mark or a `#!` line, lexed in the
/// call's edition, each token placed directly at the call site's context (`out.call.site.ctx`)
/// without pushing `core::include`'s mark: rustc parses the file with its own spans, which no
/// `include!` expansion marks, so its names and any `macro_rules! { ... $crate ... }` inside it
/// resolve where the call is.
fn included_tokens(
    out: &mut Out<'_, '_>,
    path: &str,
    text: &str,
) -> Result<(), ExpandError> {
    // Match all three BOM bytes even during bootstrap. LexedStr already
    // distinguishes shebangs from inner attributes with intervening comments.
    let text = text.strip_prefix("\u{feff}").unwrap_or(text);
    let tokens = match crate::tokens::lex(text, out.call.site.edition, out.alloc) {
        Ok(tokens) => tokens,
        Err(crate::error::LexError::Refused { .. }) => {
            let path = out.note(path)?;
            out.diagnose(Diagnostic::Include { path, why: IncludeFailure::DoesNotLex });
            return Ok(());
        }
        Err(crate::error::LexError::Stream(error)) => return Err(error.into()),
    };
    let mut site_ctx = out.call.site.ctx;
    while let Some(node) = out.call.input().node(site_ctx) {
        if node.mark.transparency != Transparency::Transparent {
            break;
        }
        site_ctx = node.parent;
    }
    let ctx = out.exp.tokens.import_ctx(out.call.input(), site_ctx)?;
    for (at, token) in tokens.tokens().iter().enumerate() {
        out.push_whole_ctx(
            token.kind,
            tokens.whole_at(at),
            TokenOrigin::Made(Transparency::Transparent),
            ctx,
        )?;
    }
    Ok(())
}

/// `assert!(cond)` as `if !(cond) { $crate::panicking::panic("assertion failed: cond") }`, and
/// `assert!(cond, args..)` as `if !(cond) { $crate::panic::panic_2021!(args..) }` (or
/// `panic_2015!` by the call's panic edition), as rustc's `expand_assert`.
fn assert(out: &mut Out<'_, '_>) -> Result<(), ExpandError> {
    let input = out.call.input();
    let args = Args { stream: input, from: None };
    let Some(end) = args.expr_end(out.alloc) else {
        return refuse(out, "`assert!` takes a boolean expression, then optionally `,` and a message", None);
    };
    let cond = args.stream.peel_invisible(0..end);
    if cond.is_empty() {
        return refuse(out, "`assert!` takes a boolean expression", None);
    }
    // `assert!(cond,)` has no message.
    let message = (end + 1 < input.len()).then(|| end + 1..input.len());
    ident(out, "if")?;
    punct(out, '!', Spacing::Alone)?;
    out.made(TokenKind::Open(Delim::Paren), "", MADE)?;
    for at in cond.clone() {
        let origin = TokenOrigin::Input(index(at));
        let token = input.tokens().get(at).ok_or(ExpandError::ForeignOrigin { origin })?;
        out.push(token.kind, input.text_of(token), origin)?;
    }
    out.made(TokenKind::Close(Delim::Paren), "", MADE)?;
    out.made(TokenKind::Open(Delim::Brace), "", MADE)?;
    match message {
        Some(message) => {
            let which = if out.call.site.panic_edition >= crate::tokens::Edition::E2021 {
                "panic_2021"
            } else {
                "panic_2015"
            };
            crate_path(out, &["panic", which])?;
            punct(out, '!', Spacing::Alone)?;
            out.made(TokenKind::Open(Delim::Paren), "", MADE)?;
            for at in message {
                let origin = TokenOrigin::Input(index(at));
                let token = input.tokens().get(at).ok_or(ExpandError::ForeignOrigin { origin })?;
                out.push(token.kind, input.text_of(token), origin)?;
            }
            out.made(TokenKind::Close(Delim::Paren), "", MADE)?;
        }
        None => {
            let cond = input.copy_in(cond, out.alloc)?;
            let mut text = Buf::new_in(out.alloc);
            text.push_str("assertion failed: ");
            stringified(&cond, out.alloc, &mut text)?;
            crate_path(out, &["panicking", "panic"])?;
            out.made(TokenKind::Open(Delim::Paren), "", MADE)?;
            push_str_literal(out, text.as_str())?;
            out.made(TokenKind::Close(Delim::Paren), "", MADE)?;
        }
    }
    out.made(TokenKind::Close(Delim::Brace), "", MADE)
}

/// Whether the expression `range` of `stream` is one that ends a statement with no `;`
/// (rustc's `classify::expr_is_complete`: a block-like expression, `if`, `match`, `loop`,
/// `while`, `for`, `unsafe { .. }`, a labeled block), read by its first token and its last
/// being a `}`: such an arm of `cfg_select!` may be followed by the next arm with no `,`.
fn block_like(stream: &TokenStream<'_>, range: &core::ops::Range<usize>) -> bool {
    let tokens = stream.tokens();
    let closes = range.end > range.start && matches!(tokens.get(range.end - 1).map(|t| t.kind), Some(TokenKind::Close(Delim::Brace)));
    let opens = match tokens.get(range.start).map(|t| t.kind) {
        Some(TokenKind::Ident { raw: Raw::No, .. }) => matches!(stream.text_at(range.start), "if" | "match" | "loop" | "while" | "for" | "unsafe"),
        // A label: its `'` (a lifetime is a joint `'` and an identifier).
        Some(TokenKind::Punct { char: '\'', .. }) => true,
        Some(TokenKind::Ident { raw: Raw::Yes, .. } | TokenKind::Punct { .. } | TokenKind::Open(_)
            | TokenKind::Close(_) | TokenKind::Literal { .. }) | None => false,
    };
    closes && opens
}

/// `cfg_select! { pred => { tokens } .. _ => expr }`: the tokens inside the braces of the
/// first arm whose predicate holds (`_` always does), or its expression up to its `,`. Every
/// arm is read; the predicates are evaluated in order up to the first that holds, each atom's
/// outcome recorded ([`Recorder::cfg`]).
fn cfg_select(
    out: &mut Out<'_, '_>,
    rec: &mut Recorder<'_, '_, impl ExpandCx>,
) -> Result<(), ExpandError> {
    let input = out.call.input();
    let tokens = input.tokens();
    let words = Words::new(input, out.alloc);
    let mut chosen = None;
    let mut at = 0;
    while at < tokens.len() {
        let start = at;
        let mut depth = 0u32;
        let arrow = loop {
            let Some(token) = tokens.get(at) else { break None };
            match token.kind {
                TokenKind::Open(_) => depth += 1,
                TokenKind::Close(_) => {
                    depth = depth.checked_sub(1).ok_or(ExpandError::Unbalanced {
                        stream: Stream::Input, token: index(at),
                    })?;
                }
                // A cfg predicate (`unix`, `any(..)`, `feature = ".."`) holds no `<` or `>`:
                // the first `=>` outside its groups ends it, exactly.
                TokenKind::Punct { char: '=', spacing: Spacing::Joint }
                    if depth == 0
                        && matches!(
                            tokens.get(at + 1).map(|it| it.kind),
                            Some(TokenKind::Punct { char: '>', .. }) // astlog-ignore: expand-hand-extent (the `=>` after a cfg predicate)
                        ) =>
                {
                    break Some(at);
                }
                TokenKind::Punct { .. } | TokenKind::Ident { .. } | TokenKind::Literal { .. } => {}
            }
            at += 1;
        };
        let input_at = |at: usize| (at < tokens.len()).then(|| TokenOrigin::Input(index(at)));
        let Some(arrow) = arrow else {
            let message = "expected `=>` after a `cfg_select!` predicate";
            return refuse(out, message, input_at(start));
        };
        if arrow == start {
            return refuse(out, "expected a cfg predicate or `_` before `=>`", input_at(arrow));
        }
        let open = arrow + 2;
        // An arm is `{ tokens }`, or an EXPRESSION, as the parser reads one (rustc_parse
        // cfg_select.rs `parse_cfg_select_branch_rhs`: `parse_expr_res_after_attrs`, then
        // `expect(Comma)` unless `classify::expr_is_complete` or the input ends): never "up to
        // the next `,`", which split core's quicksort.rs `feature = "optimize_for_size" =>
        // partition_lomuto_branchless_simple::<T, F>,` at the turbofish's comma (t1800: "no cfg
        // predicate: it stops at token 1", the predicate read was `F> , _`).
        let body = match tokens.get(open).map(|it| it.kind) {
            Some(TokenKind::Open(Delim::Brace)) => match input.close_of(open) {
                Some(close) => {
                    at = close + 1;
                    open + 1..close
                }
                None => return refuse(out, "a `{` in `cfg_select!` that does not close", input_at(open)),
            },
            None => return refuse(out, "expected an arm after `=>` in `cfg_select!`", input_at(arrow)),
            Some(_) => {
                let Ok(end) = words.extent(Prefix::Expr, open, out.alloc) else {
                    return refuse(out, "expected an expression or a `{ .. }` arm after `=>` in `cfg_select!`", input_at(open));
                };
                let complete = block_like(input, &(open..end));
                match words.after(end) {
                    After::End | After::Comma => {}
                    After::Other if complete => {}
                    After::Other => return refuse(out, "expected `,` after a `cfg_select!` arm's expression", input_at(end)),
                }
                at = end;
                open..end
            }
        };
        if words.after(at) == After::Comma {
            at += 1;
        }
        let wildcard = arrow == start + 1
            && match tokens.get(start).ok_or(ExpandError::ForeignOrigin {
                origin: TokenOrigin::Input(index(start)),
            })?.kind {
                TokenKind::Ident { raw: Raw::No, .. } => input.text_at(start) == "_",
                TokenKind::Punct { char: '_', .. } => true,
                TokenKind::Ident { raw: Raw::Yes, .. } | TokenKind::Punct { .. }
                | TokenKind::Open(_) | TokenKind::Close(_) | TokenKind::Literal { .. } => false,
            };
        let holds = if wildcard {
            true
        } else if chosen.is_some() {
            // The remaining arms still have to parse. Ignore feature gates and
            // atom values here so they add no dependencies to the expansion.
            if let Err(error) = crate::cfg::cfg_predicate_with_version_hook(
                input, start..arrow, TrailingComma::Deny, true, out.alloc,
                &mut |_, _, _| Ok(false), &mut || {},
            ) {
                return refuse_predicate(out, error);
            }
            false
        } else {
            match rec.cfg(input, start..arrow, TrailingComma::Deny) {
                Ok(outcome) => outcome,
                Err(error) => return refuse_predicate(out, error),
            }
        };
        if holds && chosen.is_none() {
            chosen = Some(body);
        }
    }
    let Some(body) = chosen else {
        return refuse(out, "none of the predicates in this `cfg_select!` holds", None);
    };
    for at in body {
        let origin = TokenOrigin::Input(index(at));
        let token = tokens.get(at).ok_or(ExpandError::ForeignOrigin { origin })?;
        out.push(token.kind, input.text_of(token), origin)?;
    }
    Ok(())
}

fn compile_error(
    args: &Args<'_>,
    out: &mut Out<'_, '_>,
) -> Result<(), ExpandError> {
    let Some(pieces) = arguments(args, out)? else { return Ok(()) };
    let mut message = Buf::new_in(out.alloc);
    let [range] = pieces.0.as_slice() else {
        return refuse(out, "`compile_error!` takes 1 string literal", None);
    };
    if let Err((error, at)) = string_arg(args, range.clone(), &mut message) {
        return refuse(out, error.message(), at);
    }
    let message = out.note(message.as_str())?;
    out.diagnose(Diagnostic::CompileError { message });
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Newline {
    No,
    Yes,
}

/// `builtin # format_args ( args )`, the form the parser reads `format_args!` in; for
/// `format_args_nl!`, the template with `\n` added.
fn format_args(
    args: &Args<'_>,
    out: &mut Out<'_, '_>,
    newline: Newline,
) -> Result<(), ExpandError> {
    let template = if newline == Newline::Yes {
        let Some(pieces) = arguments(args, out)? else { return Ok(()) };
        let Some(first) = pieces.0.first().cloned() else {
            return refuse(out, "`format_args_nl!` takes a format string", None);
        };
        match args.atom(first.clone()) {
            Atom::Lit {
                kind: kind @ (LitKind::Str | LitKind::StrRaw(_) | LitKind::DocStrRaw(_)),
                text,
                suffix_len: 0,
                negative: false,
                at,
            } => {
                let mut with_newline = Buf::new_in(out.alloc);
                if kind == LitKind::Str {
                    with_newline.push_output(text)?;
                } else {
                    literal::escape_str(text, &mut with_newline)?;
                }
                with_newline.push_output("\\n")?;
                Some((first, at, with_newline))
            }
            Atom::Lit { at, .. } | Atom::Other { at } => {
                return refuse(out, "a format string must be a string literal", at_token(args, at));
            }
            Atom::Bool(_) => return refuse(out, "a format string must be a string literal", None),
        }
    } else {
        None
    };
    ident(out, "builtin")?;
    punct(out, '#', Spacing::Alone)?;
    ident(out, "format_args")?;
    out.made(TokenKind::Open(Delim::Paren), "", MADE)?;
    let mut at = 0;
    while let Some(token) = args.stream.tokens().get(at) {
        if let Some((range, literal_at, text)) = template.as_ref().filter(|(range, _, _)| at == range.start) {
            let kind =
                TokenKind::Literal { kind: LitKind::Str, suffix_len: 0, spacing: Spacing::Alone };
            let origin = at_token(args, *literal_at).ok_or(ExpandError::ForeignOrigin {
                origin: TokenOrigin::Input(index(*literal_at)),
            })?;
            out.push(kind, text.as_str(), origin)?;
            at = range.end;
            continue;
        }
        let origin = at_token(args, at).ok_or(ExpandError::ForeignOrigin {
            origin: TokenOrigin::Input(index(at)),
        })?;
        out.push(token.kind, args.stream.text_of(token), origin)?;
        at += 1;
    }
    out.made(TokenKind::Close(Delim::Paren), "", MADE)
}

/// `asm!(..)`, `global_asm!(..)` and `naked_asm!(..)` as `builtin # asm ( input )` (and
/// `global_asm`, `naked_asm`): the one typed form of inline assembly is the parser's
/// `ASM_EXPR` (the template pieces, then each operand as `ASM_OPERAND_NAMED` over an
/// `ASM_REG_OPERAND` with its `ASM_DIR_SPEC` (`in`, `out`, `inout`, `lateout`, `inlateout`) and
/// `ASM_REG_SPEC`, or an `ASM_CONST`, `ASM_SYM` or `ASM_LABEL`; `ASM_OPTIONS`;
/// `ASM_CLOBBER_ABI`), so nothing here reads the operands a second time. The input's tokens
/// are kept, each from its place, so an operand's expression lowers and type-checks where it
/// is written. The pinned core (library/core/src/arch.rs): "`pub macro asm("assembly
/// template", $(operands,)* $(options($(option),*))?) { /* compiler built-in */ }`"; rustc
/// refuses a call with no template ("requires at least a template string argument").
fn asm(out: &mut Out<'_, '_>, keyword: &str) -> Result<(), ExpandError> {
    let input = out.call.input();
    if input.is_empty() {
        return refuse(out, "requires at least a template string argument", None);
    }
    ident(out, "builtin")?;
    punct(out, '#', Spacing::Alone)?;
    ident(out, keyword)?;
    out.made(TokenKind::Open(Delim::Paren), "", MADE)?;
    for (at, token) in input.tokens().iter().enumerate() {
        out.push(token.kind, input.text_of(token), TokenOrigin::Input(index(at)))?;
    }
    out.made(TokenKind::Close(Delim::Paren), "", MADE)
}

/// `builtin # pattern_type ( input )`, the form the parser reads a pattern type in
/// (`T is PAT`; library/core/src/pat.rs: "Creates a pattern type. `type Positive =
/// std::pat::pattern_type!(i32 is 1..);`"): the input's tokens kept, each from its place, so
/// the base and the pattern lower as written and the parser refuses what is no pattern type.
fn pattern_type(out: &mut Out<'_, '_>) -> Result<(), ExpandError> {
    let input = out.call.input();
    if input.is_empty() {
        return refuse(out, "`pattern_type!` takes a type, `is` and a pattern", None);
    }
    ident(out, "builtin")?;
    punct(out, '#', Spacing::Alone)?;
    ident(out, "pattern_type")?;
    out.made(TokenKind::Open(Delim::Paren), "", MADE)?;
    for (at, token) in input.tokens().iter().enumerate() {
        out.push(token.kind, input.text_of(token), TokenOrigin::Input(index(at)))?;
    }
    out.made(TokenKind::Close(Delim::Paren), "", MADE)
}

/// `stringify!` prints NFC identifiers and preserves literal contents.
fn stringify(out: &mut Out<'_, '_>) -> Result<(), ExpandError> {
    let input = out.call.input();
    let mut text = Buf::new_in(out.alloc);
    stringified(input, out.alloc, &mut text)?;
    push_str_literal(out, text.as_str())
}

/// The text of `stream` appended to `into`, spaced as rustc's `print_tts` spaces it: a space
/// goes after a token the stream has `Alone`, unless it is one of the places rustc never puts
/// one (`space_between`); after a joint one, only between two identifiers. A brace group is
/// written `{ .. }` when its opening brace is `Alone` and it is not empty.
///
/// One pass over the tokens, the trees of each level paired on an explicit stack: the space
/// between two trees is decided when the second one starts. Also what an attribute's
/// `= stringify!(..)` value reads to ([`crate::attr_value`]).
pub(crate) fn stringified(
    stream: &TokenStream<'_>,
    alloc: Alloc<'_>,
    into: &mut Buf<'_>,
) -> Result<(), ExpandError> {
    if let Some(token) = stream.unbalanced() {
        return Err(ExpandError::Unbalanced { stream: Stream::Input, token });
    }
    let tokens = stream.tokens();
    // Per open group: whether its brace was written spaced. The tree before a group is not
    // needed once the group starts, so it is not kept.
    let mut levels = guard(Vec::<bool>::new(), alloc);
    let mut scratch = Buf::new_in(alloc);
    let mut prev: Option<Printed> = None;
    let mut prev_joint_dot = false;
    for (at, token) in tokens.iter().enumerate() {
        let next = match token.kind {
            TokenKind::Close(delim) => {
                let spaced = levels.0.pop().ok_or(ExpandError::Unbalanced {
                    stream: Stream::Input, token: index(at),
                })?;
                into.push_output(match (delim, spaced) {
                    (Delim::Brace, true) => " }",
                    (Delim::Brace, false) => "}",
                    (Delim::Bracket, _) => "]",
                    (Delim::Paren, _) => ")",
                    (Delim::Invisible, _) => "",
                })?;
                prev = Some(Printed::Group { delim, joint: token.kind.spacing() != Spacing::Alone });
                prev_joint_dot = false;
                continue;
            }
            TokenKind::Open(delim) => Printed::Group { delim, joint: false },
            TokenKind::Punct { char, spacing } => {
                let compound = match char {
                    '.' => {
                        prev_joint_dot
                            || (spacing == Spacing::Joint
                                && matches!(
                                    tokens.get(at + 1).map(|t| t.kind),
                                    Some(TokenKind::Punct { char: '.', .. })
                                ))
                    }
                    '!' => {
                        spacing == Spacing::Joint
                            && matches!(
                                tokens.get(at + 1).map(|t| t.kind),
                                Some(TokenKind::Punct { char: '=', .. })
                            )
                    }
                    _ => false,
                };
                Printed::Punct { char, joint: spacing != Spacing::Alone, compound }
            }
            TokenKind::Ident { raw, spacing } => Printed::Ident {
                keyword: raw == Raw::No && is_keyword(stream.text_of(token)),
                joint: spacing != Spacing::Alone,
            },
            TokenKind::Literal { spacing, .. } => Printed::Literal { joint: spacing != Spacing::Alone },
        };
        if matches!(prev, Some(prev) if prev.space_before(next)) {
            into.push_output(" ")?;
        }
        match token.kind {
            TokenKind::Open(delim) => {
                let empty = matches!(tokens.get(at + 1), Some(t) if matches!(t.kind, TokenKind::Close(_)));
                let spaced = delim == Delim::Brace && !empty && token.kind.spacing() == Spacing::Alone;
                into.push_output(match (delim, spaced) {
                    (Delim::Brace, true) => "{ ",
                    (Delim::Brace, false) => "{",
                    (Delim::Bracket, _) => "[",
                    (Delim::Paren, _) => "(",
                    (Delim::Invisible, _) => "",
                })?;
                with alloc = alloc {
                    levels.0.try_reserve(1).map_err(|_| StreamError::TooLarge { table: Table::Tokens })?;
                    levels.0.push(spaced);
                }
                prev = None;
                prev_joint_dot = false;
                continue;
            }
            TokenKind::Punct { char, .. } => {
                into.check_output(char.len_utf8())?;
                into.push_char(char);
            }
            TokenKind::Ident { raw, .. } => {
                if raw == Raw::Yes {
                    into.push_output("r#")?;
                }
                into.push_output(Ident(stream.text_of(token)).nfc(&mut scratch)?)?;
            }
            TokenKind::Literal { kind, suffix_len, .. } => {
                let (body, suffix) = Ident::literal(stream.text_of(token), suffix_len);
                crate::rules::write_literal(into, kind, body, 0)
                    .map_err(|_| StreamError::TooLarge { table: Table::Text })?;
                into.push_output(suffix.nfc(&mut scratch)?)?;
            }
            TokenKind::Close(_) => return Err(ExpandError::Unbalanced { stream: Stream::Input, token: index(at) }),
        }
        prev = Some(next);
        prev_joint_dot = matches!(token.kind, TokenKind::Punct { char: '.', spacing: Spacing::Joint });
    }
    Ok(())
}

/// What `stringified` needs of the tree before: its kind, and whether rustc's token for its
/// end is joint with what follows (a group's: its closing delimiter's).
#[derive(Clone, Copy)]
enum Printed {
    /// `compound` is true when `.` or `!` is part of a multi-character operator (`..`, `..=`,
    /// `...`, `!=`), so single-punct `space_between` rules do not fire on it.
    Punct { char: char, joint: bool, compound: bool },
    Ident { keyword: bool, joint: bool },
    Literal { joint: bool },
    Group { delim: Delim, joint: bool },
}

/// The words `space_between` writes no space between and a parenthesis.
fn is_keyword(word: &str) -> bool {
    matches!(
        word,
        "as" | "break" | "const" | "continue" | "crate" | "else" | "enum" | "extern" | "false"
            | "for" | "if" | "impl" | "in" | "let" | "loop" | "match" | "mod" | "move" | "mut"
            | "ref" | "return" | "self" | "static" | "struct" | "super" | "trait" | "true"
            | "type" | "unsafe" | "use" | "where" | "while" | "async" | "await" | "dyn"
            | "abstract" | "become" | "box" | "do" | "final" | "macro" | "override" | "priv"
            | "typeof" | "unsized" | "virtual" | "yield" | "try" | "gen"
    )
}

impl Printed {
    fn punct(self) -> Option<char> {
        match self {
            Printed::Punct { char, .. } => Some(char),
            Printed::Ident { .. } | Printed::Literal { .. } | Printed::Group { .. } => None,
        }
    }

    /// Whether a space goes between `self` and `next`, the tree after it at its level.
    fn space_before(self, next: Printed) -> bool {
        let joined = match self {
            // A lifetime is one token to rustc.
            Printed::Punct { char: '\'', .. } if matches!(next, Printed::Ident { .. }) => true,
            Printed::Group { delim: Delim::Invisible, .. } => false,
            Printed::Punct { joint, .. }
            | Printed::Ident { joint, .. }
            | Printed::Literal { joint }
            | Printed::Group { joint, .. } => joint,
        };
        if joined {
            // rustc's `idents_would_merge`.
            return matches!((self, next), (Printed::Ident { .. }, Printed::Ident { .. }));
        }
        // rustc's `space_between`.
        match (self, next) {
            (Printed::Punct { char: '.', compound: false, .. }, _) if next.punct().is_none() => false,
            (_, Printed::Ident { .. }) if self.punct() == Some('$') => false,
            // astlog-ignore: expand-hand-extent (stringify's spacing between printed tokens)
            (_, Printed::Punct { char: ',' | ';', .. }) if self.punct().is_none() => false,
            (_, Printed::Punct { char: '.', compound: false, .. }) if self.punct().is_none() => false,
            (
                Printed::Ident { keyword: false, .. } | Printed::Group { .. },
                Printed::Punct { char: '!', compound: false, .. },
            ) => false,
            (Printed::Ident { keyword, .. }, Printed::Group { delim: Delim::Paren, .. }) => keyword,
            (_, Printed::Group { delim, .. }) if self.punct() == Some('#') => delim != Delim::Bracket,
            (Printed::Ident { .. } | Printed::Literal { .. } | Printed::Group { .. } | Printed::Punct { .. }, _) => true,
        }
    }
}

/// `cfg!(predicate)`: `true` or `false`, each atom's outcome read ([`Recorder::cfg`]).
fn cfg(out: &mut Out<'_, '_>, rec: &mut Recorder<'_, '_, impl ExpandCx>) -> Result<(), ExpandError> {
    let input = out.call.input();
    if input.is_empty() {
        return refuse(out, "`cfg!` takes a cfg predicate", None);
    }
    let outcome = match rec.cfg(input, 0..input.len(), TrailingComma::Allow) {
        Ok(outcome) => outcome,
        Err(error) => return refuse_predicate(out, error),
    };
    ident(out, if outcome { "true" } else { "false" })
}

/// A cfg predicate that is none (`cfg!(unix windows)`, `not(a, b)`): the builtin's own error
/// at its input token. A failed ask stops the expansion instead.
fn refuse_predicate(
    out: &mut Out<'_, '_>,
    error: CfgPredicateError<ExpandError>,
) -> Result<(), ExpandError> {
    let token = match error {
        CfgPredicateError::Malformed { token }
        | CfgPredicateError::NotTakesOne { token }
        | CfgPredicateError::UnstableCfgVersion { token } => token,
        CfgPredicateError::Atom(error) => return Err(error),
    };
    let at = wide(token);
    let at = (at < out.call.input().len()).then(|| TokenOrigin::Input(index(at)));
    let message = out.note_display(&error)?;
    out.diagnose(Diagnostic::Builtin { message, at });
    Ok(())
}

/// `line!()`, `column!()`, `file!()`, `module_path!()`: a placeholder and a [`Hole`] where the
/// call is written; inside eager input, the value read.
fn place(
    out: &mut Out<'_, '_>,
    rec: &mut Recorder<'_, '_, impl ExpandCx>,
    of: HoleOf,
) -> Result<(), ExpandError> {
    if !out.call.input().is_empty() {
        return refuse(out, "takes no arguments", Some(TokenOrigin::Input(0)));
    }
    let number = matches!(of, HoleOf::Line | HoleOf::Column);
    if out.call.eager.inside == Inside::Plain {
        let token = index(out.exp.tokens.len());
        if number {
            let kind = TokenKind::Literal {
                kind: LitKind::Integer,
                suffix_len: 3,
                spacing: Spacing::Alone,
            };
            out.made(kind, "0u32", MADE)?;
        } else {
            push_str_literal(out, "")?;
        }
        out.exp.holes.push(Hole { token, of });
        return Ok(());
    }
    let ask = match of {
        HoleOf::Line => PlaceOf::Line,
        HoleOf::Column => PlaceOf::Column,
        HoleOf::File => PlaceOf::File,
        HoleOf::ModulePath => PlaceOf::ModulePath,
    };
    let wrong = HostError { ask: HostAsk::Place, why: HostWhy::Unreadable };
    // Recorded by now; an answer of the wrong kind stops the expansion, its reads with it.
    match (rec.place(ask)?, number) {
        (Place::Number(value), true) => {
            let mut text = Buf::new_in(out.alloc);
            text.format_output(format_args!("{value}u32"))?;
            let kind = TokenKind::Literal {
                kind: LitKind::Integer,
                suffix_len: 3,
                spacing: Spacing::Alone,
            };
            out.made(kind, text.as_str(), MADE)
        }
        (Place::Text(value), false) => {
            push_str_literal(out, value)
        }
        // The context answered a number for a path or a path for a number.
        (Place::Number(_), false) | (Place::Text(_), true) => Err(wrong.into()),
    }
}

/// `panic!(..)` as `$crate::panic::panic_2021!(..)` or `panic_2015!`, by the call's panic
/// edition; `unreachable!` alike.
fn panic(out: &mut Out<'_, '_>, name: &str) -> Result<(), ExpandError> {
    let edition = out.call.site.panic_edition;
    let which = match (name, edition >= crate::tokens::Edition::E2021) {
        ("panic", true) => "panic_2021",
        ("panic", false) => "panic_2015",
        (_, true) => "unreachable_2021",
        (_, false) => "unreachable_2015",
    };
    crate_path(out, &["panic", which])?;
    punct(out, '!', Spacing::Alone)?;
    out.made(TokenKind::Open(Delim::Paren), "", MADE)?;
    let input = out.call.input();
    for (at, token) in input.tokens().iter().enumerate() {
        out.push(token.kind, input.text_of(token), TokenOrigin::Input(index(at)))?;
    }
    out.made(TokenKind::Close(Delim::Paren), "", MADE)
}

#[cfg(test)]
fn test_builtin(which: BuiltinFn, alloc: Alloc<'_>) -> crate::MacroDefinition<'_> {
    use blaze_id::{ContentId, CrateItemKey};
    use crate::{DefAt, DefSite, Edition, Export, LocalInner, MacroDefinition};

    let at = DefAt {
        site: DefSite { krate: CrateItemKey(ContentId([7; 32])), module: None },
        edition: Edition::E2021,
        export: Export::Local,
        local_inner: LocalInner::No,
        transparency: None,
    };
    MacroDefinition::builtin_fn(which, at, alloc)
}

#[cfg(test)]
#[test]
fn stringify_normalizes_only_identifiers_and_retains_rawness() {
    let alloc = blaze_own::testing::heap().alloc();
    let input = crate::ok(crate::lex("cafe\u{301} r#e\u{301} \"e\u{301}\"e\u{301}", crate::Edition::E2021, alloc));
    let mut text = Buf::new_in(alloc);
    crate::ok(stringified(&input, alloc, &mut text));
    assert_eq!(text.as_str(), "café r#é \"e\u{301}\"é");
    assert_eq!(input.text_at(0), "cafe\u{301}");
}

#[cfg(test)]
#[test]
fn concat_bytes_charges_the_escaped_repeat_and_prior_arguments() {
    use crate::{Call, CallSite, Edition, Expansion};

    let alloc = blaze_own::testing::heap().alloc();
    let edition = Edition::E2021;
    let def = test_builtin(BuiltinFn::ConcatBytes, alloc);
    // A zero byte spells four bytes. The repeat alone would fit exactly.
    let mut source = Buf::new_in(alloc);
    crate::ok(source.format_output(format_args!("b'A', [0; {}]", crate::limit::OUTPUT_BYTES / 4)));
    let input = crate::ok(crate::lex(source.as_str(), edition, alloc));
    let call = Call::fn_like(&input, CallSite::root(edition));
    let mut out = Out { exp: Expansion::new_in(alloc), def: &def, call: &call, alloc };
    crate::ok(concat_bytes(&Args { stream: &input, from: None }, &mut out));
    assert!(out.exp.tokens.is_empty());
    assert!(matches!(out.exp.diagnostics.as_slice(), [Diagnostic::Builtin { at: Some(_), .. }]));
}

#[cfg(test)]
#[test]
fn concat_bytes_consumes_many_distinct_array_trees() {
    use crate::{Call, CallSite, Edition, Expansion};

    let alloc = blaze_own::testing::heap().alloc();
    let edition = Edition::E2021;
    let def = test_builtin(BuiltinFn::ConcatBytes, alloc);
    let mut source = Buf::new_in(alloc);
    let mut expected = Buf::new_in(alloc);
    // The first array alone crosses both the 16- and 32-word parser windows.
    source.push_char('[');
    for _ in 0..24 {
        source.push_str("90, ");
        expected.push_char('Z');
    }
    source.push_str("], ");
    for _ in 0..128 {
        source.push_str("[65, b'B'], [], [67u8; 2usize], b'D', ");
        expected.push_str("ABCCD");
    }
    let input = crate::ok(crate::lex(source.as_str(), edition, alloc));
    let call = Call::fn_like(&input, CallSite::root(edition));
    let mut out = Out { exp: Expansion::new_in(alloc), def: &def, call: &call, alloc };
    crate::ok(concat_bytes(&Args { stream: &input, from: None }, &mut out));
    assert!(out.exp.diagnostics.is_empty());
    assert_eq!(out.exp.tokens.text_at(0), expected.as_str());

    for rejected in [
        "[1; 2bogus]", "[1; 2f32]", "[1; -1]", "[1; 2 + 1]", "[1; 340282366920938463463374607431768211456]",
        "[-1]", "[1i8]", "[1 + 2 + 3 + 4 + 5 + 6 + 7 + 8 + 9 + 10], b'a'",
    ] {
        let input = crate::ok(crate::lex(rejected, edition, alloc));
        let call = Call::fn_like(&input, CallSite::root(edition));
        let mut out = Out { exp: Expansion::new_in(alloc), def: &def, call: &call, alloc };
        crate::ok(concat_bytes(&Args { stream: &input, from: None }, &mut out));
        assert!(matches!(out.exp.diagnostics[..], [Diagnostic::Builtin { .. }]), "{rejected}");
    }
}

#[cfg(test)]
#[test]
fn include_preserves_inner_attributes_after_a_bom() {
    use crate::{Call, CallSite, Edition, Expansion};

    let alloc = blaze_own::testing::heap().alloc();
    let edition = Edition::E2021;
    let def = test_builtin(BuiltinFn::Include, alloc);
    let input = TokenStream::new_in(alloc);
    let call = Call::fn_like(&input, CallSite::root(edition));
    for source in [
        "\u{feff}#! /* comment */ [test]\nfn f() {}",
        "\u{feff}#!/bin/blaze\n#! /* comment */ [test]\nfn f() {}",
    ] {
        let mut out = Out { exp: Expansion::new_in(alloc), def: &def, call: &call, alloc };
        crate::ok(included_tokens(&mut out, "m.rs", source));
        let expected = crate::ok(crate::lex("#! /* comment */ [test]\nfn f() {}", edition, alloc));
        assert_eq!(out.exp.tokens, expected);
        assert_eq!(out.exp.tokens.text_at(3), "test");
    }
}
