//! The one pass: an item's own bytes lexed once, each significant token dispatched to the rules
//! registered for its kind, a block stack and the test attributes tracked on the way, and the
//! candidates filtered by test code and written out at the end.
//!
//! Every rule here is a port of its script under `scripts/src/bin/` with the same matches and
//! exemptions, read over tokens instead of bytes; where the two read differently, the comment at
//! the rule says how (docs/plan/design/lints-stage.md lists them all).

use blaze_lex::{Cpu, FrontmatterAllowed, LiteralKind, TokenKind, tokenize};
use blaze_memchr::{memchr, memrchr};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_zir::{Edition, RangeU32, SyntaxKind, ZirView, word_kind};

use crate::rules::prefer_bstd_battery::{ScopeImports, cap_exports, parse_collection_bit};
use crate::sequences::{
    ArgOf, BANG, BAR, BRACE, CLOSE, Cut, DOT, DOTDOT, Guard, LT, NE, NO_WORD, OPEN, OTHER,
    SAW_AMP, SAW_ATTR_SPECIAL, SAW_BUCKET_VEC, SAW_CAPABILITY, SAW_CELL, SAW_COLLECT,
    SAW_COMPILE_PAT, SAW_FMT_MAGIC, SAW_HASH, SAW_IO, SAW_LEN, SAW_LINEAR_OP, SAW_LIT,
    SAW_MAP_SET, SAW_MATCH, SAW_MUT, SAW_QUERY, SAW_SEQ, SAW_TOO_MANY_ARGS, SAW_USE, SAW_VEC,
    SAW_ZIP, SEP, SEQ_DFA, SEQ_TOK_LEN, SEQ_WORD_COUNT, SEQS, W_ALLOC, W_ALLOC_TYPE, W_ALLOW,
    W_ARC, W_AS, W_ASM, W_BLAZE_SYS, W_BLOCK_ON, W_BREAK, W_CLONE,
    W_CONST, W_CRATE, W_EXPECT, W_EXPORT_NAME, W_EXTERN, W_FALSE, W_FILE, W_FIND, W_FN, W_FOR,
    W_GET, W_GLOBAL, W_GLOBAL_ASM, W_GLOBAL_FN, W_IMPL, W_IN, W_INSTANT, W_IS_SOME_AND, W_JOIN,
    W_LEAK, W_LEN, W_LET, W_LIBC, W_LINK_SECTION, W_LOCK, W_LOOP, W_MATCH, W_MOD,
    W_MUT, W_NAKED_ASM, W_NO_MANGLE, W_ORDERING, W_PROC_MACRO, W_PROC_MACRO_ATTRIBUTE,
    W_PROC_MACRO_DERIVE, W_RECV, W_REF, W_RETURN, W_RUSTIX, W_SELF, W_SEQCST, W_SOME,
    W_STARTS_WITH, W_STD, W_STRING, W_STRUCT, W_SYSTEM_TIME, W_THREAD_LOCAL, W_TRAIT, W_TRUE,
    W_TRY_INTO, W_TYPE, W_UNIQ, W_UNSAFE, W_UNWRAP, W_USE, W_VEC, W_WAIT, W_WHILE,
    WC_COLLECTION, WC_DECL_INTRO, WC_DEFINING, WC_DISPATCHED, WC_IO_MODULE, WC_IO_TYPE,
    WC_LOCK_TYPE, WC_MOD_ALLOC_LOOP, WC_MOD_ANY, WC_MOD_COLLECT, WC_MOD_COMPILE_PAT,
    WC_MOD_CORE_ASSERT, WC_MOD_DISCARDED, WC_MOD_FREESTANDING, WC_MOD_HOST_TARGET,
    WC_MOD_PTR_CHASE, WC_MOD_SHARED_LOCK, WC_MOD_SPELLING_KW, WC_MOD_SPELLING_METHOD,
    WC_MOD_STORE_DROP, WC_MOD_SWALLOWED_ERROR, WC_MOD_ZIP,
    WC_PRINT_MACRO, WC_RENAME, WC_SANS_IO, WC_STATIC, WORD_CLASS, WORD_MASK, WORD_TRIGGERS,
    lookup_word_in,
};
use crate::{
    Arg, Block, Cost, Finding, Findings, Fix, LintError, Mark, ONLY_OWN, Owner, Rule, RuleSet, Run, Scope, Span,
    Template, TestBits, Unit, Walk, count, low_u32,
};

/// Single-word function modifiers. Callers handle visibility and `extern "ABI"` groups.
pub(crate) fn is_fn_modifier(word: &str) -> bool {
    matches!(
        word,
        "default" | "const" | "async" | "unsafe" | "safe" | "gen" | "final"
            | "pure" | "comptime" | "spec" | "proof" | "ghost"
    )
}

/// The capability vector supports only the shift and swap entries in the vector rename table.
#[derive(Clone, Copy, PartialEq, Eq)]
enum RenameReceiver {
    Named(Owner),
    CapabilityVector,
}

/// The rules that have sequences in `sequences::SEQS`: when none of them runs, the matcher's
/// pass is not made.
const SEQUENCE_RULES: [Rule; 11] = [
    Rule::Stops,
    Rule::FormatMacro,
    Rule::AmbientHeap,
    Rule::NoAsync,
    Rule::AmbientRead,
    Rule::LeftUndone,
    Rule::UnboundedWait,
    Rule::AmbientHasher,
    Rule::RawSync,
    Rule::BlockingOnPool,
    Rule::Transmute,
];

/// Precomputed bitmask of [`SEQUENCE_RULES`] for O(1) check in [`Pass::walk`].
const SEQUENCE_RULES_MASK: crate::RuleMask = RuleSet::only(&SEQUENCE_RULES).enabled_bits();

/// Sentinel in `Scratch::match_pos` for non-delimiter or unmatched delimiter tokens.
pub(crate) const NO_MATCH_POS: u32 = u32::MAX;

/// Lex-time context flag bits packed into the top 7 bits of `Tok::wf`.
const TF_IN_COMPTIME: u16 = 1 << 9;
pub(crate) const TF_IN_LOOP: u16 = 1 << 10;
pub(crate) const TF_AFTER_DOT: u16 = 1 << 11;
pub(crate) const TF_AFTER_COLONS: u16 = 1 << 12;
pub(crate) const TF_DECL_NAME: u16 = 1 << 13;
pub(crate) const TF_IN_ATTR: u16 = 1 << 14;
pub(crate) const TF_IN_IMPL_HDR: u16 = 1 << 15;

/// A token's kind, as the rules tell kinds apart.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum K {
    Ident,
    /// `r#name` or `k#name`: never a keyword.
    Raw,
    Life,
    Int,
    Float,
    /// Any other literal: strings, characters, byte strings.
    Lit,
    /// A one-character punctuation token.
    P(u8),
    /// A child item's range, left out of this item's own bytes.
    Hole,
    Other,
}

/// Map non-trivia lexer tokens to the kinds shared by the lint passes.
#[inline]
pub(crate) fn token_kind(kind: TokenKind) -> K {
    match kind {
        TokenKind::Ident => K::Ident,
        TokenKind::RawIdent | TokenKind::ForcedKeywordIdent => K::Raw,
        TokenKind::Lifetime { .. } | TokenKind::RawLifetime => K::Life,
        TokenKind::Literal { kind: LiteralKind::Int { .. }, .. } => K::Int,
        TokenKind::Literal { kind: LiteralKind::Float { .. }, .. } => K::Float,
        TokenKind::Literal {
            kind: LiteralKind::Char { .. } | LiteralKind::Byte { .. } | LiteralKind::Str { .. }
                | LiteralKind::ByteStr { .. } | LiteralKind::CStr { .. } | LiteralKind::RawStr { .. }
                | LiteralKind::RawByteStr { .. } | LiteralKind::RawCStr { .. },
            ..
        } => K::Lit,
        TokenKind::Semi => K::P(b';'),
        TokenKind::Comma => K::P(b','),
        TokenKind::Dot => K::P(b'.'),
        TokenKind::OpenParen => K::P(b'('),
        TokenKind::CloseParen => K::P(b')'),
        TokenKind::OpenBrace => K::P(b'{'),
        TokenKind::CloseBrace => K::P(b'}'),
        TokenKind::OpenBracket => K::P(b'['),
        TokenKind::CloseBracket => K::P(b']'),
        TokenKind::At => K::P(b'@'),
        TokenKind::Pound => K::P(b'#'),
        TokenKind::Tilde => K::P(b'~'),
        TokenKind::Question => K::P(b'?'),
        TokenKind::Colon => K::P(b':'),
        TokenKind::Dollar => K::P(b'$'),
        TokenKind::Eq => K::P(b'='),
        TokenKind::Bang => K::P(b'!'),
        TokenKind::Lt => K::P(b'<'),
        TokenKind::Gt => K::P(b'>'),
        TokenKind::Minus => K::P(b'-'),
        TokenKind::And => K::P(b'&'),
        TokenKind::Or => K::P(b'|'),
        TokenKind::Plus => K::P(b'+'),
        TokenKind::Star => K::P(b'*'),
        TokenKind::Slash => K::P(b'/'),
        TokenKind::Caret => K::P(b'^'),
        TokenKind::Percent => K::P(b'%'),
        TokenKind::LineComment { .. } | TokenKind::BlockComment { .. } | TokenKind::Whitespace
        | TokenKind::Frontmatter { .. } | TokenKind::InvalidIdent | TokenKind::UnknownPrefix
        | TokenKind::UnknownPrefixLifetime | TokenKind::GuardedStrPrefix | TokenKind::Unknown
        | TokenKind::Eof => K::Other,
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Tok {
    pub(crate) start: u32,
    pub(crate) end: u32,
    pub(crate) k: K,
    /// Low 9 bits: identifier number in `sequences::WORDS` or `NO_WORD`.
    /// High 7 bits: lex-time context flags (`TF_*`), keeping `size_of::<Tok>() == 12`.
    pub(crate) wf: u16,
}

const _: () = assert!(core::mem::size_of::<Tok>() == 12, "Tok stays 12 bytes with packed flags");

impl Tok {
    #[inline(always)]
    pub(crate) const fn new(start: u32, end: u32, k: K, word: u16, flags: u16) -> Tok {
        Tok { start, end, k, wf: (word & WORD_MASK) | flags }
    }

    #[inline(always)]
    pub(crate) const fn word(self) -> u16 {
        self.wf & WORD_MASK
    }

    #[inline(always)]
    pub(crate) const fn in_loop(self) -> bool {
        (self.wf & TF_IN_LOOP) != 0
    }

    /// In a `comptime` block or function body. Unrolling `inline for` alone does
    /// not imply that its body runs at compile time.
    #[inline(always)]
    pub(crate) const fn in_comptime(self) -> bool {
        (self.wf & TF_IN_COMPTIME) != 0
    }

    #[inline(always)]
    pub(crate) const fn after_dot(self) -> bool {
        (self.wf & TF_AFTER_DOT) != 0
    }

    #[inline(always)]
    pub(crate) const fn after_colons(self) -> bool {
        (self.wf & TF_AFTER_COLONS) != 0
    }

    #[inline(always)]
    pub(crate) const fn is_decl_name(self) -> bool {
        (self.wf & TF_DECL_NAME) != 0
    }

    #[inline(always)]
    pub(crate) const fn in_attr(self) -> bool {
        (self.wf & TF_IN_ATTR) != 0
    }

    /// Stops require executable syntax, including when delivered by the DFA.
    fn stop_site(self, at: usize, quoted_until: usize) -> bool {
        at >= quoted_until && !self.in_attr()
    }

    #[inline(always)]
    pub(crate) const fn in_impl_hdr(self) -> bool {
        (self.wf & TF_IN_IMPL_HDR) != 0
    }
}

/// A `{` open, and what opened it.
#[derive(Clone, Copy)]
struct Frame {
    block: Block,
    import_prefix: Option<bool>,
    in_module: bool,
    assoc: bool,
    in_is_empty: bool,
    in_const: bool,
    saved_const_depth: Option<u32>,
    /// A trait's braces whose attributes say `#[blaze::query]`: the fns directly in it are
    /// facts `query-option` reads ([`crate::Scope::query`]).
    query: bool,
    /// Token index of the `{` that opened this frame, for O(1) enclosing-scope bounds via
    /// `match_pos[open_tok]`.
    open_tok: u32,
    /// Enclosing scope's locally-bound battery names (`mod <name>` / non-battery `use ...::<name>`),
    /// restored on leaving a module/function/impl/trait block.
    saved_battery_bound: u128,
    saved_cap_types: u16,
    saved_digest_context: bool,
    saved_impl_copy_params: u32,
    /// True when this `{` opened a `where const { ... }` or `using { ... }` group inside a `fn` signature (so its
    /// matching `}` decrements `Sig::depth` rather than ending a function body).
    in_sig: bool,
}

/// A function seen by the recursion and unproven-unsafe rules.
#[derive(Clone, Copy)]
struct FnRec {
    /// Its `fn` token's index: where its bindings are looked for from.
    at: u32,
    name: Span,
    assoc: bool,
    has_self: bool,
    recursive: bool,
    /// `// recursion: calls another impl` within three lines above its `fn`.
    marked: bool,
    /// Carries a `requires`/`ensures` or `where` refinement contract on its signature.
    has_contract: bool,
}

/// A signature being read (recursion.rs's): its function and its `(`/`[` depth.
#[derive(Clone, Copy)]
struct Sig {
    item: u32,
    fn_at: usize,
    depth: u32,
}

#[derive(Clone, Copy)]
struct MutBinding {
    previous: Option<usize>,
    range: Span,
    name: Tok,
    mut_start: u32,
    depth: u32,
    borrowed: bool,
    rebound: bool,
    shadowed: bool,
}

struct MutBorrows<'u> {
    names: blaze_hash::cap::Map<&'u str, usize>,
    delimiter_depth: u32,
    brace_depth: u32,
    pending: Vec<MutBinding>,
    active: Vec<MutBinding>,
}

/// A fix a candidate carries, written out with it.
#[derive(Clone, Copy)]
pub(crate) enum Plan {
    None,
    /// The method name at `name` becomes row `row`'s new name, and when the row has a suffix,
    /// it goes at `after` (the call's `)` end).
    Rename { row: u32, name: Span, after: u32 },
    /// These four tokens deleted, each a whole token (`dbg`, `!`, `(`, `)` around a value).
    Strip { tokens: [Span; 4] },
    /// Replace one token span with fixed text (e.g. `mut` -> `uniq` in `&mut` / `ref mut`).
    Replace { range: Span, text: &'static str },
    /// Replace a path and remove its allocator argument, leaving the element
    /// type available for independent edits.
    ReplaceAndDelete { range: Span, text: &'static str, delete: Span },
    /// Rewrite `&recv[..N] == RHS` -> `recv.starts_with(RHS)` in three disjoint edits:
    /// delete `&`, replace `[..N] == ` with `.starts_with(`, and insert `)` after `RHS`.
    WrapStartsWith { amp: Span, middle: Span, after_rhs: u32 },
    /// Rewrite `expr as T` -> `T::from(expr)` (or `(expr) as T` -> `T::from(expr)` without double
    /// parens when `parens` is false).
    WrapFrom { before_expr: u32, after_expr: u32, as_end: u32, prefix: &'static str, add_close: bool },
    /// Insert `!` at `bang_at` and replace `range` with `text` (e.g. `x.len() > 0` -> `!x.is_empty()`).
    NegateReplace { bang_at: u32, range: Span, text: &'static str },
    /// `range` replaced by the UTF-8 slice `text` in `Pass::fix_buf` (empty for deletion).
    ReplaceBuf { range: Span, text: Run },
    /// Keep the signature available for independent type edits.
    MoveEffects { delete: Span, at: u32, text: Run },
}

/// A finding before test code is known.
#[derive(Clone, Copy)]
pub(crate) struct Cand {
    pub(crate) template: Template,
    pub(crate) range: Span,
    pub(crate) arg: Option<Arg>,
    pub(crate) plan: Plan,
}

/// How many lines above a clone or an `unsafe` its comment is looked for (clones.rs's `LOOK_UP`).
const LOOK_UP: u8 = 8;
/// How many lines above its `fn` a recursion's mark may be (recursion.rs's `LOOK_UP`).
const RECURSION_LOOK_UP: u8 = 3;
const CLONE_MARK: &str = "// clone:";
const RECURSION_MARK: &str = "// recursion: calls another impl";

const INTEGERS: [&str; 12] = ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"];
const ALLOCATING: [(&str, usize); 9] = [
    ("Vec", 2),
    ("VecDeque", 2),
    ("Box", 2),
    ("Rc", 2),
    ("Arc", 2),
    ("BTreeMap", 3),
    ("BTreeSet", 2),
    ("BinaryHeap", 2),
    ("LinkedList", 2),
];
#[derive(Clone, Copy, PartialEq, Eq)]
enum HandleKind {
    /// A handle name alone does not establish whether a sharing method exists.
    Unknown,
    /// The capability handle has an inherent share method.
    Capability,
}

/// Clone calls arrive in token order. Fields can be declared after their uses,
/// but locals can only be resolved from the current function prefix.
struct HandleIndex<'u> {
    index_uses: Option<blaze_hash::cap::Map<usize, usize>>,
    owners: blaze_hash::cap::Map<(usize, &'u str), Option<RenameReceiver>>,
    fields: blaze_hash::cap::Map<&'u str, usize>,
    fields_ready: bool,
    locals: blaze_hash::cap::Map<&'u str, (usize, usize)>,
    local_cursor: usize,
}

fn classify_handle(word: &str) -> Option<HandleKind> {
    match word {
        "Rc" | "Arc" | "ThinArc" | "ThinArcSlice" | "ThinStr" => Some(HandleKind::Unknown),
        _ => None,
    }
}
const HANDLE_WORDS: [&str; 11] =
    ["refcount", "refcounts", "count", "counts", "handle", "handles", "arc", "rc", "interned", "cursor", "cursors"];
const HANDLE_PHRASES: [&str; 2] = ["allocates nothing", "no allocation"];
const ERROR_WORDS: [&str; 4] = ["error", "errors", "diagnostic", "diagnostics"];
const ERROR_PHRASES: [&str; 1] = ["error path"];
const DEEP_WORDS: [&str; 19] = [
    "vec", "vecs", "vector", "vectors", "string", "strings", "map", "maps", "set", "sets", "list", "lists", "box", "copy",
    "copies", "deep", "allocates", "allocation", "allocations",
];
const NOT_BEFORE_INDEX: [&str; 22] = [
    "in", "let", "return", "break", "mut", "for", "where", "impl", "dyn", "as", "else", "match", "if", "while", "move", "yield",
    "unsafe", "const", "static", "ref", "box", "type",
];
pub(crate) const COLLECTIONS: [&str; 11] =
    ["Vec", "Box", "String", "Rc", "Arc", "BTreeMap", "BTreeSet", "VecDeque", "BinaryHeap", "HashMap", "HashSet"];
pub(crate) const DEFINING: [&str; 5] = ["struct", "enum", "union", "trait", "type"];
/// The formatting macros `format-macro` finds (its sequences are in `sequences::SEQS`).
pub(crate) const FORMAT_MACROS: [&str; 8] =
    ["format", "format_args", "write", "writeln", "print", "println", "eprint", "eprintln"];
/// Every word [`Pass::on_word`] matches on by name: each must be in `sequences::WORDS`, which a
/// compile-time check there holds, since a word not in the table is never dispatched.
pub(crate) const DISPATCHED: [&str; 39] = [
    "use", "as", "clone", "Global", "fn", "type", "impl", "trait", "mod", "for", "while", "self", "unwrap", "expect", "std",
    "alloc", "unsafe", "struct", "Ordering", "ref", "let", "get", "starts_with", "len", "find", "Alloc", "extern",
    "leak", "match", "proc_macro", "proc_macro_derive", "proc_macro_attribute", "blaze_sys", "no_mangle",
    "export_name", "link_section", "asm", "global_asm", "naked_asm",
];
/// The words `process-static` starts at ([`Pass::process_static`]).
pub(crate) const STATIC_WORDS: [&str; 2] = ["static", "thread_local"];
/// The words `sans-io-core` starts at in a core ([`Pass::sans_io_word`]): the IO modules, the
/// IO types and crates, the blocking calls, the clock types, the print macros.
pub(crate) const SANS_IO_WORDS: [&str; 25] = [
    "fs", "net", "process", "io", "os", "thread", "env", "File", "TcpStream", "TcpListener", "UdpSocket", "libc", "rustix",
    "recv", "join", "wait", "lock", "block_on", "Instant", "SystemTime", "print", "println", "eprint", "eprintln", "dbg",
];
/// The modules of `std` a core never names: a path through one is IO, a thread or the process.
/// Their order is [`crate::OwnHeads`]'s bits.
pub(crate) const IO_MODULES: [&str; 7] = ["fs", "net", "process", "io", "os", "thread", "env"];
/// The IO types a core never names, and the system-call crates.
pub(crate) const IO_TYPES: [&str; 5] = ["TcpStream", "TcpListener", "UdpSocket", "libc", "rustix"];
/// What a `File::` call does that is IO.
const FILE_CALLS: [&str; 4] = ["open", "create", "create_new", "options"];
pub(crate) const PRINT_MACROS: [&str; 5] = ["print", "println", "eprint", "eprintln", "dbg"];
/// The lock types `lock-without-reason` starts at ([`Pass::lock_ctor`]): blaze-core's lock.rs
/// (`Lock`, `ReadLock`), bstd's (`Lock`, `RwLock`, `RankedLock`) and `SharedMap`.
pub(crate) const LOCK_TYPES: [&str; 5] = ["Lock", "ReadLock", "RwLock", "RankedLock", "SharedMap"];
/// The values of a `lock_exception`'s `tried`: D179's three shapes, as written.
const LOCK_SHAPES: [&str; 3] = ["\"published\"", "\"gathered\"", "\"claimed\""];

/// Furthest end of each kind of test code starting at or before this attribute.
#[derive(Clone, Copy)]
pub(crate) struct TestRegion {
    start: u32,
    cfg_end: u32,
    attr_end: u32,
}

/// Reusable per-pass work buffers, kept across units by [`crate::Units::lint_all`] and
/// [`crate::lint_in_with`] / [`crate::lint_own_with`] to eliminate per-unit heap allocations.
pub struct Scratch<'a> {
    pub(crate) alloc: Alloc<'a>,
    buffers: LinearGuard<(ScratchBuffers, Alloc<'a>), fn((ScratchBuffers, Alloc<'a>))>,
}

struct ScratchBuffers {
    line_comments: Vec<Span>,
    toks: Vec<Tok>,
    match_pos: Vec<u32>,
    local_allows: Vec<crate::RuleMask>,
    delim_stack: Vec<u32>,
    lex_blocks: Vec<LexBlock>,
    cands: Vec<Cand>,
    fix_buf: Vec<u8>,
    regions: Vec<TestRegion>,
    frames: Vec<Frame>,
    bodies: Vec<u32>,
    fns: Vec<FnRec>,
    children: Vec<Scope>,
}

impl<'a> Scratch<'a> {
    /// Allocates an empty scratch workspace backed by `alloc`.
    pub fn new_in(alloc: Alloc<'a>) -> Scratch<'a> {
        let buffers = ScratchBuffers {
            line_comments: Vec::new(),
            toks: Vec::new(),
            match_pos: Vec::new(),
            local_allows: Vec::new(),
            delim_stack: Vec::new(),
            lex_blocks: Vec::new(),
            cands: Vec::new(),
            fix_buf: Vec::new(),
            regions: Vec::new(),
            frames: Vec::new(),
            bodies: Vec::new(),
            fns: Vec::new(),
            children: Vec::new(),
        };
        Scratch { alloc, buffers: LinearGuard::new((buffers, alloc), ScratchBuffers::release) }
    }

    /// Empties every work buffer while retaining allocated capacities for the next unit.
    pub fn clear(&mut self) {
        self.buffers.0.clear();
    }

    /// The child scopes produced by the most recent pass run with this scratch.
    #[inline]
    pub fn children(&self) -> &[Scope] {
        &self.buffers.0.children
    }
}

impl ScratchBuffers {
    fn clear(&mut self) {
        self.line_comments.clear();
        self.toks.clear();
        self.match_pos.clear();
        self.local_allows.clear();
        self.delim_stack.clear();
        self.lex_blocks.clear();
        self.cands.clear();
        self.fix_buf.clear();
        self.regions.clear();
        self.frames.clear();
        self.bodies.clear();
        self.fns.clear();
        self.children.clear();
    }

    fn release((buffers, alloc): (Self, Alloc<'_>)) {
        let Self {
            line_comments,
            toks, match_pos, local_allows, delim_stack, lex_blocks, cands, fix_buf, regions,
            frames, bodies, fns, children,
        } = buffers;
        line_comments.drop_with(alloc);
        toks.drop_with(alloc);
        match_pos.drop_with(alloc);
        local_allows.drop_with(alloc);
        delim_stack.drop_with(alloc);
        lex_blocks.drop_with(alloc);
        cands.drop_with(alloc);
        fix_buf.drop_with(alloc);
        regions.drop_with(alloc);
        frames.drop_with(alloc);
        bodies.drop_with(alloc);
        fns.drop_with(alloc);
        children.drop_with(alloc);
    }
}

/// Non-allocating summary returned by [`run_with`]; child scopes live in `scratch.children()`.
#[derive(Clone, Copy)]
pub(crate) struct PassDone {
    pub(crate) findings: Run,
    pub(crate) test_at_end: TestBits,
    pub(crate) cost: Cost,
    pub(crate) tokens: u32,
    #[cfg(test)]
    pub(crate) walk_visits: usize,
}

pub(crate) fn run_with<'a>(
    rules: &RuleSet,
    unit: &Unit<'_>,
    scratch: &mut Scratch<'a>,
    out: &mut Findings<'a>,
) -> Result<PassDone, LintError> using alloc: Alloc<'_> {
    run_with_wave1(rules, unit, scratch, out, &mut crate::wave1::Stream::disabled())
}

pub(crate) fn run_with_wave1<'a>(
    rules: &RuleSet,
    unit: &Unit<'_>,
    scratch: &mut Scratch<'a>,
    out: &mut Findings<'a>,
    wave1: &mut crate::wave1::Stream<'_, '_>,
) -> Result<PassDone, LintError> using alloc: Alloc<'_> {
    run(rules, unit, scratch, out, wave1, None)
}

pub(crate) fn run_with_zir<'a>(
    rules: &RuleSet,
    unit: &Unit<'_>,
    scratch: &mut Scratch<'a>,
    out: &mut Findings<'a>,
    tokens: ZirTokens<'_>,
) -> Result<PassDone, LintError> using alloc: Alloc<'_> {
    run(rules, unit, scratch, out, &mut crate::wave1::Stream::disabled(), Some(tokens))
}

fn run<'a>(
    rules: &RuleSet,
    unit: &Unit<'_>,
    scratch: &mut Scratch<'a>,
    out: &mut Findings<'a>,
    wave1: &mut crate::wave1::Stream<'_, '_>,
    tokens: Option<ZirTokens<'_>>,
) -> Result<PassDone, LintError> using alloc: Alloc<'_> {
    if u32::try_from(unit.text.len()).is_err() {
        return Err(LintError::TooLong { len: unit.text.len() });
    }
    let pass_alloc = scratch.alloc;
    let scratch = &mut scratch.buffers.0;
    scratch.clear();
    // Sized by the unit's own bytes (about one token per five), not its children's; only grows
    // when a unit exceeds the high-water mark already held by `scratch`.
    // Every real token consumes a byte or more, but an empty hole also gets
    // a token. Keep even its index below the u32::MAX delimiter sentinel.
    let bytes = own_bytes(unit);
    count(bytes.checked_add(unit.holes.len()).ok_or(LintError::TooMany)?)?;
    let need_toks = bytes / 5 + 8;
    if scratch.toks.capacity() < need_toks {
        scratch.toks.try_reserve(need_toks)?;
    }
    if scratch.match_pos.capacity() < need_toks {
        scratch.match_pos.try_reserve(need_toks)?;
    }
    if scratch.children.capacity() < unit.holes.len() {
        scratch.children.try_reserve(unit.holes.len())?;
    }
    let mut pass = Pass {
        refused: None,
        line_comments: &mut scratch.line_comments,
        line_cache: None,
        attr_cache: None,
        const_depth: None,
        exit_cursor: 0,
        rules,
        alloc: pass_alloc,
        text: unit.text,
        bytes: unit.text.as_bytes(),
        scope: unit.scope,
        toks: &mut scratch.toks,
        match_pos: &mut scratch.match_pos,
        local_allows: &mut scratch.local_allows,
        delim_stack: &mut scratch.delim_stack,
        lex_blocks: &mut scratch.lex_blocks,
        cands: &mut scratch.cands,
        fix_buf: &mut scratch.fix_buf,
        regions: &mut scratch.regions,
        lock_until: 0,
        ct_until: 0,
        ct_expect_until: 0,
        proof_until: 0,
        trust_until: 0,
        frames: &mut scratch.frames,
        bodies: &mut scratch.bodies,
        fns: &mut scratch.fns,
        children: &mut scratch.children,
        header: None,
        header_query: false,
        sig: None,
        in_use: false,
        defining: false,
        last_fn: None,
        cost: Cost::NONE,
        #[cfg(test)]
        walk_visits: 0,
        saw: 0,
        saw_in_loop: 0,
        saw_allow_attr: false,
        saw_let_mut: false,
        vec_count: 0,
        cap_skip_until: 0,
        tbc_skip_until: 0,
        fmt_skip_until: 0,
        sd_skip_until: 0,
        pm_skip_until: 0,
        pb_skip_until: 0,
        nema_skip_until: 0,
        has_holes: !unit.holes.is_empty(),
        battery_reported: 0,
        battery_bound: unit.scope.battery_bound,
        cap_types: unit.scope.cap_types,
    };
    pass.lex(unit.holes, tokens)?;
    if unit.scope.blaze_edition && (rules.runs(Rule::AmbiguousPositionalArgs) || rules.runs(Rule::UncheckedIntArith)) {
        let view = crate::rules::View {
            text: pass.text,
            toks: pass.toks,
            match_pos: pass.match_pos,
            saw_allow_attr: pass.saw_allow_attr,
            local_allows: pass.local_allows,
            scope: pass.scope,
        };
        crate::rules::edition_unit(rules, &view, pass.cands, pass.fix_buf)?;
    }
    match wave1.active.waves() {
        (false, false) => pass.walk::<false, false>(false, wave1),
        (true, false) => pass.walk::<true, false>(false, wave1),
        (false, true) => pass.walk::<false, true>(false, wave1),
        (true, true) => pass.walk::<true, true>(false, wave1),
    }?;
    crate::large_result::record_cost(rules, unit.scope, &mut pass.cost);
    let test_at_end = pass.test_at(low_u32(unit.text.len().saturating_sub(1)));
    let from = count(out.list.len())?;
    with alloc = out.allocator() { pass.emit(out.columns_mut())?; }
    let to = count(out.list.len())?;
    // Holes are tokens of the walk too, but not of the lex: the item's own tokens alone.
    let tokens = count(pass.toks.len().saturating_sub(unit.holes.len()))?;
    Ok(PassDone {
        findings: Run { from, to }, test_at_end, cost: pass.cost, tokens,
        #[cfg(test)]
        walk_visits: pass.walk_visits,
    })
}

/// Whole-file top-level `use` pass for [`Rule::UnusedImport`], separate from [`run_with`] so
/// per-item passes remain strictly independent of sibling items.
pub(crate) fn run_file_imports<'a>(
    text: &str,
    scope: Scope,
    scratch: &mut Scratch<'a>,
    out: &mut Findings<'a>,
) -> Result<PassDone, LintError> using alloc: Alloc<'_> {
    if u32::try_from(text.len()).is_err() {
        return Err(LintError::TooLong { len: text.len() });
    }
    let only = RuleSet::only(&[Rule::UnusedImport]);
    let pass_alloc = scratch.alloc;
    let scratch = &mut scratch.buffers.0;
    scratch.clear();
    let mut pass = Pass {
        refused: None,
        line_comments: &mut scratch.line_comments,
        line_cache: None,
        attr_cache: None,
        const_depth: None,
        exit_cursor: 0,
        rules: &only,
        alloc: pass_alloc,
        text,
        bytes: text.as_bytes(),
        scope,
        toks: &mut scratch.toks,
        match_pos: &mut scratch.match_pos,
        local_allows: &mut scratch.local_allows,
        delim_stack: &mut scratch.delim_stack,
        lex_blocks: &mut scratch.lex_blocks,
        cands: &mut scratch.cands,
        fix_buf: &mut scratch.fix_buf,
        regions: &mut scratch.regions,
        lock_until: 0,
        ct_until: 0,
        ct_expect_until: 0,
        proof_until: 0,
        trust_until: 0,
        frames: &mut scratch.frames,
        bodies: &mut scratch.bodies,
        fns: &mut scratch.fns,
        children: &mut scratch.children,
        header: None,
        header_query: false,
        sig: None,
        in_use: false,
        defining: false,
        last_fn: None,
        cost: Cost::NONE,
        #[cfg(test)]
        walk_visits: 0,
        saw: 0,
        saw_in_loop: 0,
        saw_allow_attr: false,
        saw_let_mut: false,
        vec_count: 0,
        cap_skip_until: 0,
        tbc_skip_until: 0,
        fmt_skip_until: 0,
        sd_skip_until: 0,
        pm_skip_until: 0,
        pb_skip_until: 0,
        nema_skip_until: 0,
        has_holes: false,
        battery_reported: 0,
        battery_bound: scope.battery_bound,
        cap_types: scope.cap_types,
    };
    pass.lex(&[], None)?;
    pass.walk::<false, false>(true, &mut crate::wave1::Stream::disabled())?;
    let from = count(out.list.len())?;
    with alloc = out.allocator() { pass.emit(out.columns_mut())?; }
    let to = count(out.list.len())?;
    let tokens = count(pass.toks.len())?;
    Ok(PassDone {
        findings: Run { from, to }, test_at_end: TestBits::NONE, cost: pass.cost, tokens,
        #[cfg(test)]
        walk_visits: pass.walk_visits,
    })
}

/// The bytes of `unit` outside its holes (holes not yet checked: a bad one only mis-sizes).
fn own_bytes(unit: &Unit<'_>) -> usize {
    // This reservation estimate precedes validation of potentially overlapping holes.
    unit.holes.iter().fold(unit.text.len(), |n, h| n.saturating_sub(crate::index(h.end.saturating_sub(h.start))))
}

pub(crate) struct Pass<'u, 's, 'a> {
    /// Rule callbacks latch the first refusal until the walk releases its scratch state.
    pub(crate) refused: Option<blaze_own::AllocFailure>,
    line_comments: &'s mut Vec<Span>,
    line_cache: Option<(Span, crate::Context)>,
    /// First non-attribute token and byte end of the target of a stacked attribute list.
    attr_cache: Option<(usize, u32)>,
    /// Group depth in a const or static item. Only a top-level semicolon ends it.
    const_depth: Option<u32>,
    exit_cursor: usize,
    rules: &'u RuleSet,
    pub(crate) alloc: Alloc<'a>,
    pub(crate) text: &'u str,
    pub(crate) bytes: &'u [u8],
    pub(crate) scope: Scope,
    pub(crate) toks: &'s mut Vec<Tok>,
    pub(crate) match_pos: &'s mut Vec<u32>,
    pub(crate) local_allows: &'s mut Vec<crate::RuleMask>,
    delim_stack: &'s mut Vec<u32>,
    /// Loop membership immediately outside each open brace. Restore it on close,
    /// including across nested item boundaries, without a saturating depth counter.
    lex_blocks: &'s mut Vec<LexBlock>,
    pub(crate) cands: &'s mut Vec<Cand>,
    pub(crate) fix_buf: &'s mut Vec<u8>,
    /// Test code: each region's range, flavor, and prefix-max end.
    regions: &'s mut Vec<TestRegion>,
    /// Attributes are recorded and queried only at the current token, in source order.
    /// Each maximum exclusive end covers all still-active scopes, including outer ones.
    lock_until: u32,
    ct_until: u32,
    ct_expect_until: u32,
    proof_until: u32,
    trust_until: u32,
    frames: &'s mut Vec<Frame>,
    /// The functions whose bodies are open, innermost last (indices of `fns`).
    bodies: &'s mut Vec<u32>,
    fns: &'s mut Vec<FnRec>,
    children: &'s mut Vec<Scope>,
    /// From `impl`, `trait` or `mod` to the `{` or `;` after it: the block it opens.
    header: Option<Block>,
    /// The `header` is a trait's whose attributes say `#[blaze::query]` (read only while
    /// `query-option` runs): what its braces' [`Frame::query`] is.
    header_query: bool,
    sig: Option<Sig>,
    /// From the word `use` to its `;`.
    in_use: bool,
    /// The word before was `struct`, `enum`, `union`, `trait` or `type`.
    defining: bool,
    /// The last `fn` read: where a local's declaration is looked for from.
    last_fn: Option<usize>,
    /// The sites each rule tried ([`Cost`]): one count at each dispatch into a rule.
    pub(crate) cost: Cost,
    #[cfg(test)]
    walk_visits: usize,
    saw: u64,
    saw_in_loop: u64,
    pub(crate) saw_allow_attr: bool,
    saw_let_mut: bool,
    vec_count: u8,
    cap_skip_until: usize,
    tbc_skip_until: usize,
    fmt_skip_until: usize,
    sd_skip_until: usize,
    pm_skip_until: usize,
    pb_skip_until: usize,
    nema_skip_until: usize,
    has_holes: bool,
    battery_reported: u128,
    battery_bound: u128,
    cap_types: u16,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LoopHeader {
    None,
    ForPattern,
    Iterator,
    While,
    Loop,
}

#[derive(Clone, Copy)]
struct LexBlock {
    in_loop_body: bool,
    in_comptime: bool,
    pending_item: bool,
    comptime_item: bool,
    item_group_depth: u32,
    header: LoopHeader,
    prefix_matches: u32,
    loop_group_depth: u32,
}

/// Lightweight streaming state kept across `lex_run` gaps between holes to populate `Tok::wf`
/// context flags (`TF_*`) and `saw_in_loop` / `saw_allow_attr` / `saw_let_mut` in the single lex.
struct LexState {
    prev_end: u32,
    prev_dot: u8,
    prev_colon: u8,
    prev_decl_intro: bool,
    prev_let: bool,
    attr_pending: u8,
    attr_bracket_depth: u32,
    in_loop_body: bool,
    in_comptime: bool,
    comptime_item: bool,
    pending_item: bool,
    after_fn: bool,
    item_group_depth: u32,
    in_impl_header: bool,
    impl_group_depth: u32,
    header: LoopHeader,
    after_for: bool,
    after_loop: bool,
    prefix_matches: u32,
    loop_group_depth: u32,
}

pub(crate) struct ZirTokens<'t> {
    unit: usize,
    words: &'t [u32],
    ranges: &'t [RangeU32],
    edition: Edition,
    base: u32,
}

impl<'t> ZirTokens<'t> {
    pub(crate) fn new(view: ZirView<'t>, unit: usize, base: u32) -> Result<Self, LintError> {
        let bad = LintError::BadZirUnit { unit };
        let range = match unit.checked_sub(1) {
            None => 0..view.raw_tokens.len(),
            Some(item) => view.item_tokens.get(item).ok_or(bad)?.as_range(),
        };
        Ok(Self {
            unit,
            words: view.raw_tokens.get(range.clone()).ok_or(bad)?,
            ranges: view.token_ranges.get(range).ok_or(bad)?,
            edition: view.edition,
            base,
        })
    }
}

impl LexState {
    const fn new() -> LexState {
        LexState {
            prev_end: 0,
            prev_dot: 0,
            prev_colon: 0,
            prev_decl_intro: false,
            prev_let: false,
            attr_pending: 0,
            attr_bracket_depth: 0,
            in_loop_body: false,
            in_comptime: false,
            comptime_item: false,
            pending_item: false,
            after_fn: false,
            item_group_depth: 0,
            in_impl_header: false,
            impl_group_depth: 0,
            header: LoopHeader::None,
            after_for: false,
            after_loop: false,
            prefix_matches: 0,
            loop_group_depth: 0,
        }
    }
}

impl<'u, 's, 'a> Pass<'u, 's, 'a> {
    // ---- the lex ------------------------------------------------------------------------

    fn lex(&mut self, holes: &[Span], mut tokens: Option<ZirTokens<'_>>) -> Result<(), LintError> using alloc: Alloc<'_> {
        let len = self.text.len();
        let mut at = 0usize;
        let mut st = LexState::new();
        for (index, hole) in holes.iter().enumerate() {
            let (start, end) = (crate::index(hole.start), crate::index(hole.end));
            let fits = start >= at
                && end >= start
                && end <= len
                && self.text.is_char_boundary(start)
                && self.text.is_char_boundary(end);
            if !fits {
                return Err(LintError::BadHole { index, hole: *hole });
            }
            self.read_run(at, start, &mut st, tokens.as_mut())?;
            self.toks.try_push(Tok::new(hole.start, hole.end, K::Hole, NO_WORD, 0))?;
            self.match_pos.try_push(NO_MATCH_POS)?;
            st.prev_dot = 0;
            st.prev_colon = 0;
            st.prev_decl_intro = false;
            st.prev_let = false;
            st.after_fn = false;
            st.after_for = false;
            st.after_loop = false;
            st.prev_end = hole.end;
            at = end;
        }
        self.read_run(at, len, &mut st, tokens.as_mut())?;
        self.delim_stack.clear();
        self.index_angles()?;
        if self.saw_allow_attr {
            let view = crate::rules::View {
                text: self.text,
                toks: self.toks,
                match_pos: self.match_pos,
                saw_allow_attr: true,
                local_allows: &[],
                scope: self.scope,
            };
            crate::rules::scope_track::index(&view, self.local_allows)?;
        }
        Ok(())
    }

    fn read_run(
        &mut self,
        from: usize,
        to: usize,
        st: &mut LexState,
        tokens: Option<&mut ZirTokens<'_>>,
    ) -> Result<(), LintError> using alloc: Alloc<'_> {
        if from >= to {
            return Ok(());
        }
        let Some(tokens) = tokens else {
            return self.lex_run(from, to, st);
        };
        let bad = LintError::BadZirUnit { unit: tokens.unit };
        let file_start = tokens.base.checked_add(low_u32(from)).ok_or(bad)?;
        let file_end = tokens.base.checked_add(low_u32(to)).ok_or(bad)?;
        let skipped = if tokens.ranges.first().is_some_and(|range| range.start < file_start) {
            tokens.ranges.partition_point(|range| range.start < file_start)
        } else {
            0
        };
        let mut consumed = skipped;
        let mut at = from;
        for (&word, range) in tokens.words[skipped..].iter().zip(&tokens.ranges[skipped..]) {
            if range.start >= file_end {
                break;
            }
            // A ZIR view can be supplied independently of the unit plan. Check once
            // before publishing spans used to slice text throughout the rule walk.
            if range.start < file_start || range.end <= range.start || range.end > file_end {
                return Err(bad);
            }
            let start = range.start - tokens.base;
            let end = range.end - tokens.base;
            let text = self.text.get(crate::index(start)..crate::index(end)).ok_or(bad)?;
            if crate::index(start) < at {
                return Err(bad);
            }
            self.read_zir_trivia(at, crate::index(start), st)?;
            let kind = word_kind(word);
            if matches!(kind, SyntaxKind::INNER_DOC_COMMENT | SyntaxKind::OUTER_DOC_COMMENT | SyntaxKind::COMMENT) {
                self.read_zir_trivia(crate::index(start), crate::index(end), st)?;
            } else if matches!(kind, SyntaxKind::FRONTMATTER | SyntaxKind::SHEBANG)
                || (text.len() > 1 && kind.is_punct())
            {
                // Grouped operators like `..=` need individual punctuation spans.
                self.lex_run(crate::index(start), crate::index(end), st)?;
            } else {
                let k = if kind == SyntaxKind::IDENT && (text.starts_with("r#") || text.starts_with("k#")) {
                    K::Raw
                } else if matches!(kind, SyntaxKind::IDENT | SyntaxKind::UNDERSCORE) || kind.is_keyword(tokens.edition) {
                    K::Ident
                } else if kind == SyntaxKind::LIFETIME_IDENT {
                    K::Life
                } else if kind == SyntaxKind::INT_NUMBER {
                    K::Int
                } else if kind == SyntaxKind::FLOAT_NUMBER {
                    K::Float
                } else if kind.is_literal() {
                    K::Lit
                } else if kind.is_punct() && text.len() == 1 {
                    K::P(text.as_bytes()[0])
                } else {
                    K::Other
                };
                self.push_token(k, start, end, st)?;
            }
            at = crate::index(end);
            consumed += 1;
        }
        tokens.words = &tokens.words[consumed..];
        tokens.ranges = &tokens.ranges[consumed..];
        self.read_zir_trivia(at, to, st)?;
        Ok(())
    }

    // Whitespace and ordinary comments aren't included in the packed parser words.
    // The lexer distinguishes line comments
    // from `//` inside a block comment, and visits only gaps containing a comment opener.
    fn read_zir_trivia(&mut self, from: usize, to: usize, st: &mut LexState) -> Result<(), LintError> using alloc: Alloc<'_> {
        if memchr(b'/', &self.bytes[from..to]).is_some() {
            self.lex_run(from, to, st)?;
        }
        Ok(())
    }

    fn lex_run(&mut self, from: usize, to: usize, st: &mut LexState) -> Result<(), LintError> using alloc: Alloc<'_> {
        if from >= to {
            return Ok(());
        }
        let slice = &self.bytes[from..to];
        if is_ignorable_gap(slice) {
            if memchr(b'/', slice).is_some() {
                self.scan_gap_comments(from, to)?;
            }
            return Ok(());
        }
        let mut pos = low_u32(from);
        for token in tokenize(&self.text[from..to], FrontmatterAllowed::No, Cpu::BASELINE) {
            let start = pos;
            let end = pos + token.len;
            pos = end;
            let k = match token.kind {
                TokenKind::Whitespace | TokenKind::BlockComment { .. } => continue,
                TokenKind::LineComment { .. } => {
                    self.line_comment(start, end)?;
                    continue;
                }
                TokenKind::Eof => break,
                kind => token_kind(kind),
            };
            self.push_token(k, start, end, st)?;
        }
        Ok(())
    }

    #[inline]
    fn push_token(&mut self, k: K, start: u32, end: u32, st: &mut LexState) -> Result<(), LintError> using alloc: Alloc<'_> {
        // The one probe per identifier: its number in the rules' word table, or none.
        let mut trig = 0u64;
        let word = match k {
            K::Ident => {
                let at = crate::index(start);
                let len = crate::index(end - start);
                let w = lookup_word_in(self.bytes, at, len);
                // `using { cap: Custom }` can introduce a capability without
                // mentioning any of the built-in capability names.
                if w == NO_WORD && len == 5 && self.text.get(at..crate::index(end)) == Some("using") {
                    self.saw |= SAW_CAPABILITY;
                }
                if w != NO_WORD {
                    trig = WORD_TRIGGERS[usize::from(w)];
                    self.saw |= trig;
                    if (trig & SAW_VEC) != 0 {
                        self.vec_count = self.vec_count.saturating_add(1);
                    }
                }
                w
            }
            K::Int | K::Float => {
                if (self.saw & SAW_FMT_MAGIC) == 0 {
                    let raw = &self.text[crate::index(start)..crate::index(end)];
                    if crate::rules::fmt_idiom::is_magic_number_token(k, raw) {
                        self.saw |= SAW_FMT_MAGIC;
                    }
                }
                NO_WORD
            }
            K::P(b'.') => {
                self.saw |= SAW_SEQ;
                NO_WORD
            }
            K::P(b'>') if self.toks.last().is_some_and(|t| t.k == K::P(b'|') && t.end == start) => {
                // A pipe can stand in for the only method dot in the item.
                self.saw |= SAW_SEQ;
                NO_WORD
            }
            K::P(b'#') => {
                self.saw |= SAW_HASH;
                NO_WORD
            }
            K::P(b'&') => {
                self.saw |= SAW_AMP;
                NO_WORD
            }
            K::Lit => {
                self.saw |= SAW_LIT;
                NO_WORD
            }
            K::Raw | K::Life | K::P(_) | K::Hole | K::Other => NO_WORD,
        };

        // Compute O(1) context flags (`TF_*`) packed directly into `Tok::wf`.
        let mut flags = 0u16;
        if st.prev_dot == 1 && k != K::P(b'.') {
            flags |= TF_AFTER_DOT;
        }
        if st.prev_colon == 2 && k != K::P(b':') {
            flags |= TF_AFTER_COLONS;
        }
        if st.prev_decl_intro {
            flags |= TF_DECL_NAME;
        }
        if st.prev_let && word == W_MUT {
            self.saw_let_mut = true;
        }

        // Track attribute bracket nesting `#[...]` / `#![...]`.
        let in_attr = if st.attr_bracket_depth > 0 {
            flags |= TF_IN_ATTR;
            if k == K::P(b'[') {
                st.attr_bracket_depth += 1;
            } else if k == K::P(b']') {
                st.attr_bracket_depth -= 1;
            } else if word == W_ALLOW || word == W_EXPECT
                || (k == K::Ident && self.text.get(crate::index(start)..crate::index(end)) == Some("allow_unsafe"))
            {
                self.saw_allow_attr = true;
            }
            true
        } else {
            match k {
                K::P(b'#') => {
                    st.attr_pending = 1;
                    false
                }
                K::P(b'!') if st.attr_pending == 1 => {
                    st.attr_pending = 2;
                    false
                }
                K::P(b'[') if st.attr_pending != 0 => {
                    st.attr_pending = 0;
                    st.attr_bracket_depth = 1;
                    flags |= TF_IN_ATTR;
                    true
                }
                K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {
                    st.attr_pending = 0;
                    false
                }
            }
        };

        // Resolve 1-token lookahead for `fn name` vs `fn(...)` and `for<'a>` / `for const`.
        if !in_attr {
            if st.after_fn {
                st.after_fn = false;
                if matches!(k, K::Ident | K::Raw) {
                    st.pending_item = true;
                    st.comptime_item = self.comptime_fn(self.toks.len().saturating_sub(1));
                    st.item_group_depth = 0;
                }
            }
            if st.after_for {
                st.after_for = false;
                if k != K::P(b'<') && word != W_CONST {
                    st.header = LoopHeader::ForPattern;
                    st.prefix_matches = 0;
                    st.loop_group_depth = 0;
                }
            }
            if st.after_loop {
                st.after_loop = false;
                if k == K::P(b'{') {
                    st.header = LoopHeader::Loop;
                    st.prefix_matches = 0;
                    st.loop_group_depth = 0;
                }
            }

            if st.in_impl_header && st.impl_group_depth == 0 {
                flags |= TF_IN_IMPL_HDR;
            }

            match k {
                K::P(b'(' | b'[') => {
                    if st.pending_item {
                        st.item_group_depth = st.item_group_depth.saturating_add(1);
                    }
                    if st.in_impl_header {
                        st.impl_group_depth = st.impl_group_depth.saturating_add(1);
                    }
                    if st.header != LoopHeader::None {
                        st.loop_group_depth = st.loop_group_depth.saturating_add(1);
                    }
                }
                K::P(b')' | b']') => {
                    if st.pending_item {
                        st.item_group_depth = st.item_group_depth.saturating_sub(1);
                    }
                    if st.in_impl_header {
                        st.impl_group_depth = st.impl_group_depth.saturating_sub(1);
                    }
                    if st.header != LoopHeader::None {
                        st.loop_group_depth = st.loop_group_depth.saturating_sub(1);
                    }
                }
                K::P(b';') => {
                    if st.pending_item && st.item_group_depth == 0 {
                        st.pending_item = false;
                    }
                    if st.in_impl_header && st.impl_group_depth == 0 {
                        st.in_impl_header = false;
                    }
                    if st.loop_group_depth == 0 {
                        st.header = LoopHeader::None;
                        st.prefix_matches = 0;
                    }
                }
                K::P(b'{') => {
                    let at = self.toks.len();
                    let item = st.pending_item && st.item_group_depth == 0 && !self.signature_group(at);
                    let prev = self.toks.last().copied();
                    let comptime = self.is_word(prev, "comptime")
                        && !prev.is_some_and(|p| p.after_dot() || p.after_colons());
                    // A block-valued operand belongs to the header. A for
                    // iterator runs once, while a while condition repeats.
                    let operand = prev.is_some_and(|p| matches!(p.word(),
                        W_MATCH | W_IN | W_WHILE | W_CONST | W_UNSAFE)
                        || (p.k == K::P(b'!') && self.back(at, 2)
                            .is_some_and(|name| matches!(name.k, K::Ident | K::Raw))));
                    // A pattern can have its own braces before `in`. Each
                    // prefix match also consumes one arm group before the body.
                    let candidate = matches!(st.header, LoopHeader::Iterator | LoopHeader::While | LoopHeader::Loop)
                        && st.loop_group_depth == 0
                        && !operand && !comptime;
                    let loop_body = candidate && st.prefix_matches == 0;
                    if candidate && !loop_body {
                        st.prefix_matches -= 1;
                    }
                    let resume = !loop_body && !item;
                    self.lex_blocks.try_push(LexBlock {
                        in_loop_body: st.in_loop_body,
                        in_comptime: st.in_comptime,
                        pending_item: st.pending_item && !item,
                        comptime_item: st.comptime_item,
                        item_group_depth: st.item_group_depth,
                        header: if resume { st.header } else { LoopHeader::None },
                        prefix_matches: if resume { st.prefix_matches } else { 0 },
                        loop_group_depth: st.loop_group_depth,
                    })?;
                    st.in_loop_body |= st.header == LoopHeader::While;
                    st.header = LoopHeader::None;
                    st.prefix_matches = 0;
                    st.loop_group_depth = 0;
                    st.pending_item = false;
                    if item {
                        st.in_loop_body = false;
                        st.in_comptime = st.comptime_item;
                        st.in_impl_header = false;
                    } else if comptime {
                        st.in_comptime = true;
                    } else if loop_body {
                        st.in_loop_body = true;
                    } else if st.in_impl_header && st.impl_group_depth == 0 {
                        st.in_impl_header = false;
                    }
                }
                K::P(b'}') => {
                    if let Some(saved) = self.lex_blocks.pop() {
                        st.in_loop_body = saved.in_loop_body;
                        st.in_comptime = saved.in_comptime;
                        st.pending_item = saved.pending_item;
                        st.comptime_item = saved.comptime_item;
                        st.item_group_depth = saved.item_group_depth;
                        st.header = saved.header;
                        st.prefix_matches = saved.prefix_matches;
                        st.loop_group_depth = saved.loop_group_depth;
                    }
                }
                K::Ident if (flags & TF_AFTER_DOT) == 0 => match word {
                    W_FN => {
                        st.after_fn = true;
                    }
                    W_IMPL if !st.pending_item => {
                        st.pending_item = true;
                        st.comptime_item = false;
                        st.item_group_depth = 0;
                        st.in_impl_header = true;
                        st.impl_group_depth = 0;
                    }
                    W_TRAIT | W_MOD => {
                        st.pending_item = true;
                        st.comptime_item = false;
                        st.item_group_depth = 0;
                    }
                    W_FOR => {
                        if st.in_impl_header && st.impl_group_depth == 0 {
                            st.in_impl_header = false;
                        } else {
                            st.after_for = !matches!(self.word(self.toks.last().copied()), Some("inline" | "comptime"));
                        }
                    }
                    W_IN if st.header == LoopHeader::ForPattern && st.loop_group_depth == 0 => {
                        st.header = LoopHeader::Iterator;
                    }
                    W_MATCH if matches!(st.header, LoopHeader::Iterator | LoopHeader::While)
                        && st.loop_group_depth == 0 && !self.after_pipe(self.toks.len()) =>
                    {
                        st.prefix_matches += 1;
                    }
                    W_WHILE => {
                        st.header = LoopHeader::While;
                        st.prefix_matches = 0;
                        st.loop_group_depth = 0;
                    }
                    W_LOOP => {
                        st.after_loop = true;
                    }
                    _ => {}
                },
                K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
            }

            if st.in_comptime {
                flags |= TF_IN_COMPTIME;
            } else if st.in_loop_body || st.header == LoopHeader::While {
                flags |= TF_IN_LOOP;
                if trig != 0 {
                    self.saw_in_loop |= trig;
                }
            }
        }

        // Record O(1) delimiter match positions (`(` `[` `{` <-> `)` `]` `}`).
        let tok_idx = self.toks.len();
        self.toks.try_push(Tok::new(start, end, k, word, flags))?;
        self.match_pos.try_push(NO_MATCH_POS)?;
        match k {
            K::P(b'(' | b'[' | b'{') => {
                self.delim_stack.try_push(low_u32(tok_idx))?;
            }
            K::P(close_ch @ (b')' | b']' | b'}')) => {
                let want_open = match close_ch {
                    b')' => b'(',
                    b']' => b'[',
                    _ => b'{',
                };
                if let Some(open) = self.delim_stack.pop() {
                    // A stray closer invalidates the group even if a matching closer follows.
                    if self.toks[crate::index(open)].k == K::P(want_open) {
                        self.match_pos[crate::index(open)] = low_u32(tok_idx);
                        self.match_pos[tok_idx] = open;
                    } else {
                        self.delim_stack.clear();
                    }
                }
            }
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }

        // Update 1-token lookbehind state for the next token.
        st.prev_dot = if k == K::P(b'.') {
            if st.prev_dot >= 1 && st.prev_end == start { 2 } else { 1 }
        } else {
            0
        };
        st.prev_colon = if k == K::P(b':') {
            if st.prev_colon == 1 && st.prev_end == start { 2 } else { 1 }
        } else {
            0
        };
        st.prev_decl_intro =
            word != NO_WORD && (WORD_CLASS[usize::from(word)] & WC_DECL_INTRO) != 0;
        st.prev_let = word == W_LET;
        st.prev_end = end;
        Ok(())
    }

    fn comptime_fn(&self, fn_at: usize) -> bool {
        let mut at = fn_at;
        while let Some(t) = self.back(at, 1) {
            if self.is_word(Some(t), "comptime") {
                return true;
            }
            if t.k != K::Lit && t.word() != W_EXTERN
                && !(t.k == K::Ident && is_fn_modifier(self.str_of(t)))
            {
                break;
            }
            at -= 1;
        }
        false
    }

    fn line_comment(&mut self, start: u32, end: u32) -> Result<(), LintError> using alloc: Alloc<'_> {
        self.line_comments.try_push(Span::new(start, end))?;
        if self.rules.runs(Rule::Allocs) {
            self.cost.add(Rule::Allocs);
            self.alloc_comment(start, end);
        }
        if let Some(why) = self.refused {
            return Err(LintError::Refused(why));
        }
        Ok(())
    }

    /// Records each `//` line comment inside a gap already verified by
    /// `is_ignorable_gap` to contain only ASCII whitespace and `//` line comments.
    fn scan_gap_comments(&mut self, from: usize, to: usize) -> Result<(), LintError> using alloc: Alloc<'_> {
        let mut i = from;
        // Bounded: each turn advances `i` past whitespace or one line comment.
        while i < to {
            match self.bytes[i] {
                b' ' | b'\n' | b'\r' | b'\t' => i += 1,
                b'/' => {
                    let Some(rest) = self.bytes.get(i + 2..to) else { break };
                    let end = memchr(b'\n', rest).map_or(to, |nl| i + 2 + nl);
                    self.line_comment(low_u32(i), low_u32(end))?;
                    i = if end < to { end + 1 } else { to };
                }
                _ => break,
            }
        }
        Ok(())
    }

    // ---- token access -------------------------------------------------------------------

    #[inline]
    fn tok(&self, i: usize) -> Option<Tok> {
        self.toks.get(i).copied()
    }

    #[inline]
    fn back(&self, i: usize, n: usize) -> Option<Tok> {
        i.checked_sub(n).and_then(|j| self.tok(j))
    }

    #[inline]
    fn str_of(&self, t: Tok) -> &'u str {
        &self.text[crate::index(t.start)..crate::index(t.end)]
    }

    #[inline]
    fn word(&self, t: Option<Tok>) -> Option<&'u str> {
        t.filter(|t| t.k == K::Ident).map(|t| self.str_of(t))
    }

    #[inline]
    fn is_word(&self, t: Option<Tok>, w: &str) -> bool {
        self.word(t) == Some(w)
    }

    /// `::` starting at token `i`.
    #[inline]
    fn colons_at(&self, i: usize) -> bool {
        let (Some(a), Some(b)) = (self.tok(i), self.tok(i + 1)) else { return false };
        a.k == K::P(b':') && b.k == K::P(b':') && a.end == b.start
    }

    /// `::` just before token `i`.
    #[inline]
    fn colons_before(&self, i: usize) -> bool {
        i >= 2 && self.colons_at(i - 2)
    }

    /// The word at `i` follows a `.` that is not a range's `..` (O(1) via `Tok::flags`).
    #[inline]
    fn method(&self, i: usize) -> bool {
        self.tok(i).is_some_and(|t| t.after_dot())
    }

    #[inline]
    fn token_view(&self) -> crate::rules::View<'u, '_> {
        crate::rules::View {
            text: self.text,
            toks: self.toks,
            match_pos: self.match_pos,
            saw_allow_attr: self.saw_allow_attr,
            local_allows: self.local_allows,
            scope: self.scope,
        }
    }

    #[inline]
    pub(crate) fn after_pipe(&self, i: usize) -> bool {
        self.token_view().after_pipe(i)
    }

    /// A bare pipe target invokes the path. Exclude intermediate path
    /// segments and macro invocations, but keep comparisons like `|> f != 0`.
    pub(crate) fn piped_call(&self, i: usize) -> bool {
        let view = self.token_view();
        crate::loop_tokens::terminal_target(&view, i) && crate::rules::scope_track::piped_path(&view, i)
    }

    /// The `)`, `]` or `}` that closes the bracket at `open`, resolved in O(1) via `match_pos`.
    #[inline]
    pub(crate) fn closing(&self, open: usize) -> Option<usize> {
        let t = self.tok(open)?;
        if !matches!(t.k, K::P(b'(' | b'[' | b'{')) {
            return None;
        }
        let m = *self.match_pos.get(open)?;
        if m != NO_MATCH_POS { Some(crate::index(m)) } else { None }
    }

    /// The closing `}` token index of the innermost open `{` frame in O(1) via `match_pos`, or
    /// `None` if unclosed / outside any brace frame.
    #[inline]
    pub(crate) fn enclosing_brace_end(&self) -> Option<usize> {
        let open = crate::index(self.frames.last()?.open_tok);
        let m = *self.match_pos.get(open)?;
        if m != NO_MATCH_POS { Some(crate::index(m)) } else { None }
    }

    // ---- lines --------------------------------------------------------------------------

    #[inline]
    fn line_start(&self, pos: usize) -> usize {
        memrchr(b'\n', &self.bytes[..pos]).map_or(0, |n| n + 1)
    }

    #[inline]
    fn line_end(&self, pos: usize) -> usize {
        memchr(b'\n', &self.bytes[pos..]).map_or(self.bytes.len(), |n| pos + n)
    }

    /// Return only lexer-proven comments. Text in raw strings or block comments
    /// cannot justify an unsafe operation, even on a line beginning with `//`.
    fn comment_on_line(&self, start: usize, end: usize) -> Option<&'u str> {
        let i = self.line_comments.partition_point(|s| crate::index(s.start) < start);
        let span = self.line_comments.get(i)?;
        if crate::index(span.start) >= end {
            return None;
        }
        self.text.get(crate::index(span.start)..crate::index(span.end))
    }

    /// Sites arrive in token order, so every line and its bounded lookback
    /// are classified once, including when a line has many child items.
    fn line_context(&mut self, pos: u32) -> crate::Context {
        if let Some((line, context)) = self.line_cache {
            if line.start <= pos && pos <= line.end {
                return context;
            }
        }
        let start = self.line_start(crate::index(pos));
        let end = self.line_end(crate::index(pos));
        let context = self.classify_line(start, end);
        self.line_cache = Some((Span::new(low_u32(start), low_u32(end)), context));
        context
    }

    /// Whether only spaces are before `pos` on its line.
    fn first_on_line(&self, pos: usize) -> bool {
        self.bytes[..pos].iter().rev().take_while(|&&b| b != b'\n').all(u8::is_ascii_whitespace)
    }

    // ---- scope --------------------------------------------------------------------------

    #[inline]
    fn innermost(&self) -> Block {
        self.frames.last().map_or(self.scope.block, |f| f.block)
    }

    fn in_module(&self) -> bool {
        self.frames.last().map_or(self.scope.in_module, |f| f.in_module)
    }

    /// Whether the nearest function body or container is a container (recursion.rs's `assoc`).
    fn assoc_now(&self) -> bool {
        self.frames.last().map_or(self.scope.assoc, |f| f.assoc)
    }

    #[inline]
    fn push_region(&mut self, span: Span, flavor: TestBits) using alloc: Alloc<'_> {
        let mut region = self.regions.last().copied().unwrap_or(TestRegion { start: 0, cfg_end: 0, attr_end: 0 });
        region.start = span.start;
        if flavor.meets(TestBits::CFG) {
            region.cfg_end = region.cfg_end.max(span.end);
        }
        if flavor.meets(TestBits::ATTR) {
            region.attr_end = region.attr_end.max(span.end);
        }
        if let Err(blaze_own::Refused { why, .. }) = self.regions.try_push(region) {
            self.refused.get_or_insert(why);
        }
    }

    #[inline]
    fn test_at(&self, pos: u32) -> TestBits {
        let mut bits = self.scope.test;
        if self.regions.is_empty() || bits == TestBits::ANY {
            return bits;
        }
        let j = self.regions.partition_point(|r| r.start <= pos);
        if j > 0 {
            let region = self.regions[j - 1];
            if pos < region.cfg_end {
                bits = bits.union(TestBits::CFG);
            }
            if pos < region.attr_end {
                bits = bits.union(TestBits::ATTR);
            }
        }
        bits
    }

    // ---- the walk -----------------------------------------------------------------------

    fn walk<const WAVE1: bool, const WAVE2: bool>(
        &mut self,
        top_level_imports: bool,
        wave1: &mut crate::wave1::Stream<'_, '_>,
    ) -> Result<(), LintError> using alloc: Alloc<'_> {
        let n = self.toks.len();
        self.enter_import_scope(0, n, false);
        let run_seqs = (self.saw & SAW_SEQ) != 0
            && (self.rules.runs_any(SEQUENCE_RULES_MASK) || (WAVE1 && wave1.runs_sequences()));
        let run_attr = (self.saw & SAW_ATTR_SPECIAL) != 0;
        let run_map_err = self.rules.runs(Rule::SwallowedErrorCause) || self.rules.runs(Rule::LossyMapErr);
        let run_nema = (self.saw & (SAW_HASH | SAW_TOO_MANY_ARGS)) == (SAW_HASH | SAW_TOO_MANY_ARGS)
            && self.rules.runs(Rule::NoExpectTooManyArgs);
        let run_spelling = (self.saw & SAW_LIT) != 0
            && self.rules.runs(Rule::PathBySpelling)
            && !self.scope.marks.has(crate::rules::SPELLING_TABLE);
        let run_fmt_idiom = !self.scope.in_fmt_impl && self.rules.runs(Rule::FmtIdiom);
        let run_battery = self.rules.runs(Rule::PreferBstdBattery);
        let run_module_stream = !top_level_imports && crate::large_result::Stream::enabled(self.rules);
        let read_impl_bounds = !top_level_imports && (self.has_holes || self.rules.runs(Rule::UncheckedSliceCopyCast));
        let run_edition = !top_level_imports && self.scope.blaze_edition
            && self.rules.runs_any(RuleSet::BLAZE_EDITION_ONLY_MASK);
        // Item declarations can shadow uses that precede them in the same scope.
        let wrappers = if run_edition && self.rules.runs(Rule::LegacyContainerWrapper) {
            crate::rules::WrapperLocals::collect(&self.token_view())?
        } else {
            crate::rules::WrapperLocals::new()
        };
        let mut module_stream = crate::large_result::Stream::new(self.saw, (run_module_stream && n != 0).then_some(self.rules));
        let read_symbols = self.rules.runs(Rule::UncheckedSymbolUnderscoreStrip);
        // A const argument before an impl body can itself contain another impl.
        let mut pending_impls = Vec::new();
        let run_mut_borrows = self.saw_let_mut && (self.saw & SAW_AMP) != 0
            && self.rules.runs(Rule::MutForUniqBorrow);
        let run_io_refs = (self.saw & SAW_IO) != 0 && self.rules.runs(Rule::IoRef);
        let run_imports = (self.saw & SAW_USE) != 0 && self.rules.runs(Rule::UnusedImport);
        let run_vec_runs = self.vec_count >= 3 && self.rules.runs(Rule::ParallelVecs);
        let run_linear = (self.saw_in_loop & SAW_LINEAR_OP) != 0 && self.rules.runs(Rule::LinearInLoop);
        let mut mut_borrows = MutBorrows {
            names: blaze_hash::cap::Map::new(),
            delimiter_depth: 0, brace_depth: 0, active: Vec::new(), pending: Vec::new(),
        };
        let mutations = if (self.saw & SAW_MUT) != 0 && self.rules.runs(Rule::UnusedMut) {
            let mut refused = self.refused;
            let mutations = crate::autofix::Mutations::new(&self.token_view(), &mut refused);
            self.refused = refused;
            Some(mutations)
        } else {
            None
        };
        let mut io_refs = crate::autofix::IoRefs::new();
        let mut imports = crate::autofix::Imports::new(top_level_imports);
        let mut vec_runs = crate::autofix::ParallelVecs::default();
        let mut linear_methods = crate::linear_in_loop::LinearMethods::new();
        let mut map_errors = crate::rules::lossy_map_err::Bindings::new();
        let mut evaluated_until = 0;
        let mut store_bindings = crate::rules::silent_store_error_drop::Bindings::new();
        let mut handles = HandleIndex {
            index_uses: None,
            owners: blaze_hash::cap::Map::new(),
            fields: blaze_hash::cap::Map::new(), fields_ready: false,
            locals: blaze_hash::cap::Map::new(), local_cursor: 0,
        };
        let mut deferred: Vec<Cand> = Vec::new();
        let mut seq_state: u16 = 0;
        let mut seq_skip_until: usize = 0;
        let mut next_test = (0, false);
        let mut std_table_at: usize = usize::MAX;
        let mut i = 0;
        // Bounded: one turn per token (fuses walk, L1-resident `SEQ_DFA`, `heap_leak`,
        // `unused_mut`, and 20+ module rules into one linear streaming scan).
        let walk_result = 'walk: loop {
            if let Some(why) = self.refused {
                break Err(LintError::Refused(why));
            }
            if i >= n {
                break Ok(());
            }
            #[cfg(test)]
            {
                assert_eq!(i, self.walk_visits, "walk skipped or revisited token {i}");
                self.walk_visits += 1;
            }
            let t = self.toks[i];
            if WAVE1 || WAVE2 {
                let function_end = self.frames.last().and_then(|frame| {
                    if frame.block == Block::Fn {
                        self.match_pos.get(crate::index(frame.open_tok)).map(|&end| crate::index(end))
                    } else {
                        None
                    }
                });
                wave1.cap_types = self.cap_types;
                if let Err(error) = wave1.token::<WAVE1, WAVE2>(
                    self.text, self.toks, self.match_pos, i, self.in_use, function_end,
                    self.frames.last().map_or(usize::MAX, |frame| crate::index(frame.open_tok)),
                ) {
                    break Err(error);
                }
            }
            let before = self.cands.len();
            if run_imports {
                let scope_open = self.frames.last().map(|frame| crate::index(frame.open_tok));
                self.import_event(i, t, scope_open, &mut imports);
            }
            if top_level_imports {
                match t.k {
                    K::P(b'{') if run_imports => self.open_brace(i),
                    K::P(b'}') if run_imports => { self.frames.pop(); }
                    K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
                }
                i += 1;
                continue;
            }
            if run_mut_borrows {
                if let Err(error) = self.mut_borrow_event(i, t, &mut mut_borrows) {
                    break Err(error);
                }
            }
            if run_io_refs {
                self.io_ref_event(i, t, &mut io_refs);
            }
            if run_vec_runs {
                self.parallel_vecs_event(i, t, &mut vec_runs);
            }
            if run_linear {
                if let Err(error) = self.linear_method_event(i, t, &mut linear_methods) {
                    break Err(error);
                }
            }
            while self.cands.len() > before {
                if let Some(cand) = self.cands.pop() {
                    if let Err(error) = deferred.try_push(cand) {
                        break 'walk Err(error.into());
                    }
                }
            }
            // Snapshot before processing `!`. The bang can start a quoted input
            // while the invocation itself (e.g. `todo!`) is executable.
            let quoted_until = module_stream.quoted_until();
            let map_call = run_map_err && !t.in_attr()
                && (t.word() == crate::sequences::W_MAP_ERR || (t.k == K::Raw && self.str_of(t) == "r#map_err"));
            let error_class = if t.k == K::Ident && t.word() != NO_WORD {
                WORD_CLASS[usize::from(t.word())]
            } else if t.k == K::Raw {
                match self.str_of(t) {
                    "r#Err" => WC_MOD_STORE_DROP | WC_MOD_SWALLOWED_ERROR,
                    "r#ok" | "r#ignored" => WC_MOD_STORE_DROP,
                    _ => 0,
                }
            } else {
                0
            };
            let store_word = error_class & WC_MOD_STORE_DROP != 0 && !t.in_attr()
                && self.rules.runs(Rule::SilentStoreErrorDrop);
            let err_arm = error_class & WC_MOD_SWALLOWED_ERROR != 0 && !t.in_attr()
                && (t.k == K::Raw || t.word() == crate::sequences::W_ERR)
                && self.rules.runs(Rule::SwallowedErrorCause);
            let generic_impl = read_impl_bounds && t.k == K::Ident && t.word() == W_IMPL
                && !t.in_attr() && !t.after_dot() && !t.after_colons()
                && self.tok(i + 1).is_some_and(|next| next.k == K::P(b'<'));
            let macro_scope = run_map_err && t.k == K::Ident && !t.in_attr()
                && i >= module_stream.quoted_until()
                && ((i < evaluated_until && t.word() == W_USE)
                    || (self.tok(i + 1).is_some_and(|next| next.k == K::P(b'!'))
                        && self.str_of(t) == "macro_rules"));
            if run_map_err && t.k == K::P(b'}') {
                map_errors.end_macro_scope(i);
                if let Some(error) = map_errors.refusal() {
                    break Err(error);
                }
            }
            if store_word || err_arm || map_call || macro_scope || map_errors.active() || generic_impl
                || run_module_stream || run_edition
            {
                let view = crate::rules::View {
                    text: self.text,
                    toks: &self.toks[..],
                    match_pos: &self.match_pos[..],
                    saw_allow_attr: self.saw_allow_attr,
                    local_allows: &self.local_allows[..],
                    scope: self.scope,
                };
                if macro_scope {
                    let close = self.frames.last().and_then(|frame| view.closing(crate::index(frame.open_tok)));
                    map_errors.observe_macro_scope(&view, i, close.unwrap_or(usize::MAX));
                }
                if map_errors.active() {
                    map_errors.observe(&view, i, t);
                }
                if let Some(error) = map_errors.refusal() {
                    break Err(error);
                }
                if (store_word || err_arm) && i >= module_stream.quoted_until() {
                    let brace = self.frames.last().map(|frame| crate::index(frame.open_tok));
                    if store_word {
                        let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::SilentStoreErrorDrop, alloc };
                        store_bindings.check_word(&view, i, brace, &mut sink);
                    }
                    if err_arm {
                        crate::rules::swallowed_error_cause::err_arm(&view, i, brace, &mut map_errors);
                        if let Some(error) = map_errors.refusal() {
                            break Err(error);
                        }
                    }
                }
                if generic_impl {
                    let end = crate::rules::item_terminator(&view, i + 1, false);
                    if let Some(body) = end.filter(|&j| view.punct(j, b'{')) {
                        let mask = crate::rules::unchecked_slice_copy_cast::impl_copy_params(&view, i, body);
                        if mask != 0 {
                            if let Err(error) = pending_impls.try_push((body, mask)) {
                                break Err(error.into());
                            }
                        }
                    }
                }
                if run_module_stream {
                    if let Err(error) = module_stream.token(self.rules, &view, self.cands, i, self.in_use) {
                        break Err(error);
                    }
                }
                // The unit import pass skips token trees. Track the outermost evaluated
                // input so its block imports are observed without revisiting ordinary uses.
                if run_map_err && t.k == K::P(b'!') && !t.in_attr()
                    && i >= evaluated_until && i >= module_stream.quoted_until()
                {
                    if let Some(end) = crate::rules::macro_input_end(&view, i) {
                        evaluated_until = end + 1;
                    }
                }
                if (map_call || run_edition) && i >= module_stream.quoted_until() {
                    if map_call {
                        map_errors.check(&view, i, self.rules, self.test_at(t.start));
                        if let Some(error) = map_errors.refusal() {
                            break Err(error);
                        }
                    }
                    if run_edition {
                        if let Err(error) = crate::rules::edition_token(
                            self.rules, &view, self.cands, self.fix_buf, i, self.in_use, &wrappers,
                        ) {
                            break Err(error);
                        }
                    }
                }
            }
            if run_seqs && i >= seq_skip_until {
                if seq_state == 0 {
                    match t.k {
                        K::Ident => {
                            let w = t.word();
                            if usize::from(w) < SEQ_WORD_COUNT {
                                let to = SEQ_DFA.root_of_sym(w.to_le_bytes()[0]);
                                if to != 0 {
                                    seq_state = to;
                                    if SEQ_DFA.has_match(to) {
                                        self.fire_seq_matches::<WAVE1>(
                                            to, i, quoted_until, &mut std_table_at, wave1,
                                        );
                                    }
                                }
                            }
                        }
                        K::P(b'.') => {
                            let (sym, width) = self.symbol(i, t);
                            seq_skip_until = i + width;
                            let to = SEQ_DFA.root_of_sym(sym);
                            if to != 0 {
                                seq_state = to;
                                if SEQ_DFA.has_match(to) {
                                    self.fire_seq_matches::<WAVE1>(
                                        to, i + width - 1, quoted_until, &mut std_table_at, wave1,
                                    );
                                }
                            }
                        }
                        K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
                    }
                } else {
                    let (sym, width) = self.symbol(i, t);
                    seq_skip_until = i + width;
                    seq_state = if sym == OTHER { 0 } else { SEQ_DFA.step(seq_state, sym) };
                    if seq_state != 0 && SEQ_DFA.has_match(seq_state) {
                        self.fire_seq_matches::<WAVE1>(
                            seq_state, i + width - 1, quoted_until, &mut std_table_at, wave1,
                        );
                    }
                }
                if t.k == K::Ident && usize::from(t.word()) < SEQ_WORD_COUNT
                    && !t.in_attr() && !t.in_comptime() && (t.after_colons() || self.after_pipe(i))
                {
                    self.pipe_sequence(i, t, seq_state);
                }
            }
            match t.k {
                K::Hole => {
                    let mut inherited = if read_symbols { module_stream.symbol_bits(i) } else { 0 };
                    if let Some(mask) = self.local_allows.get(i) {
                        for (rule, flag) in [
                            (Rule::UncheckedSymbolUnderscoreStrip, crate::allowed::ALLOW_SYMBOL_STRIP),
                            (Rule::TransmuteLifetimeExtend, crate::allowed::ALLOW_TRANSMUTE),
                            (Rule::UncheckedNanPartialCmpSort, crate::allowed::ALLOW_PARTIAL_SORT),
                            (Rule::UnboundedWithCapacity, crate::allowed::ALLOW_CAPACITY),
                            (Rule::Stage0UnsupportedStd, crate::allowed::ALLOW_STAGE0),
                            (Rule::UnorderedMapIterInCodegen, crate::allowed::ALLOW_UNORDERED),
                        ] {
                            if mask.contains(rule) {
                                inherited |= flag;
                            }
                        }
                    }
                    self.hole(i, t, inherited);
                    self.defining = false;
                }
                K::P(b'{') => {
                    self.open_brace(i);
                    // Only direct methods inherit impl bounds. Nested items start fresh.
                    self.scope.impl_copy_params = 0;
                    if pending_impls.last().is_some_and(|&(body, _)| body == i) {
                        if let Some((_, mask)) = pending_impls.pop() {
                            self.scope.impl_copy_params = mask;
                        }
                    }
                }
                K::P(b'}') => {
                    if let Some(frame) = self.frames.pop() {
                        self.const_depth = frame.saved_const_depth;
                        self.cap_types = frame.saved_cap_types;
                        self.scope.has_digest_context = frame.saved_digest_context;
                        self.scope.impl_copy_params = frame.saved_impl_copy_params;
                        if frame.in_sig {
                            if let Some(sig) = &mut self.sig {
                                sig.depth = sig.depth.saturating_sub(1);
                            }
                        } else {
                            if frame.block == Block::Fn {
                                self.bodies.pop();
                            }
                            if matches!(
                                frame.block,
                                Block::Module | Block::Fn | Block::Impl | Block::TraitImpl | Block::Trait
                            ) {
                                self.battery_bound = frame.saved_battery_bound;
                            }
                        }
                    }
                }
                K::P(b';') => {
                    if self.const_depth == Some(0) {
                        self.const_depth = None;
                    }
                    self.in_use = false;
                    self.header = None;
                    if self.sig.is_some_and(|s| s.depth == 0) {
                        self.sig = None;
                    }
                }
                K::P(b'(') => self.deeper(),
                K::P(b'[') => {
                    self.deeper();
                    if self.rules.runs(Rule::Stops) && t.stop_site(i, quoted_until)
                        && !(self.scope.blaze_edition && self.rules.runs(Rule::UncheckedIndexInProd))
                    {
                        self.cost.add(Rule::Stops);
                        self.index(i);
                    }
                }
                K::P(b')' | b']') => {
                    if let Some(depth) = &mut self.const_depth {
                        *depth = depth.saturating_sub(1);
                    }
                    if let Some(sig) = &mut self.sig {
                        sig.depth = sig.depth.saturating_sub(1);
                    }
                }
                K::P(b'#') => {
                    if run_attr {
                        self.attribute(i, t);
                    } else if !t.in_attr() && self.rules.runs(Rule::UnprovenUnsafe) {
                        self.unsafe_proven_attr(i);
                    }
                    if run_nema && i >= self.nema_skip_until {
                        let view = crate::rules::View {
                            text: self.text,
                            toks: &self.toks[..],
                            match_pos: &self.match_pos[..],
                            saw_allow_attr: self.saw_allow_attr,
                            local_allows: &self.local_allows[..],
                            scope: self.scope,
                        };
                        let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::NoExpectTooManyArgs, alloc };
                        if let Some(next) = crate::rules::no_expect_many_args::check_attr_at(
                            &view, &mut sink, i, &mut next_test,
                        ) {
                            self.nema_skip_until = next;
                        }
                    }
                }
                K::P(b'/' | b'%') => {
                    if self.rules.runs(Rule::ConstantTime)
                        && (self.scope.constant_time || self.in_ct_region(t.start))
                    {
                        self.cost.add(Rule::ConstantTime);
                        self.constant_time_div(i, t);
                    }
                }
                K::P(b'&') => {
                    if (self.saw & SAW_MUT) != 0 && self.rules.runs(Rule::MutRef) {
                        self.cost.add(Rule::MutRef);
                        self.mut_ref_amp(i, t);
                    }
                    if self.rules.runs(Rule::MagicSliceLen) {
                        self.cost.add(Rule::MagicSliceLen);
                        self.magic_slice_amp_index(i, t);
                    }
                }
                K::P(b'=' | b'!') if run_spelling => {
                    if i + 1 < n {
                        let next_tok = self.toks[i + 1];
                        if next_tok.k == K::P(b'=') && t.end == next_tok.start {
                            let view = crate::rules::View {
                                text: self.text,
                                toks: &self.toks[..],
                                match_pos: &self.match_pos[..],
                                saw_allow_attr: self.saw_allow_attr,
                                local_allows: &self.local_allows[..],
                                scope: self.scope,
                            };
                            let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::PathBySpelling, alloc };
                            crate::rules::path_by_spelling::check_eq(&view, &mut sink, i);
                        }
                    }
                }
                K::P(b':') if run_battery && !self.in_use => {
                    if i >= 1 && i + 2 < n {
                        let next_tok = self.toks[i + 1];
                        if next_tok.k == K::P(b':') && t.end == next_tok.start {
                            let prev = self.toks[i - 1];
                            let rhs = self.toks[i + 2];
                            if matches!(prev.k, K::Ident | K::Raw)
                                && matches!(rhs.k, K::Ident | K::Raw)
                                && !prev.after_dot()
                                && !prev.in_attr()
                            {
                                let view = crate::rules::View {
                                    text: self.text,
                                    toks: &self.toks[..],
                                    match_pos: &self.match_pos[..],
                                    saw_allow_attr: self.saw_allow_attr,
                                    local_allows: &self.local_allows[..],
                                    scope: self.scope,
                                };
                                if !view.has_path_prefix(i - 1) {
                                    // Leading `::` resolves directly in the extern prelude.
                                    let bound = if prev.after_colons() { 0 } else { self.battery_bound };
                                    let in_test = self.test_at(prev.start) != TestBits::NONE;
                                    let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::PreferBstdBattery, alloc };
                                    crate::rules::prefer_bstd_battery::check_qualified_at(
                                        &view, &mut sink, i - 1, in_test, &mut self.battery_reported, bound,
                                    );
                                }
                            }
                        }
                    }
                }
                K::Ident => {
                    if self.sig.is_none() && !t.in_attr()
                        && (t.word() == crate::sequences::W_STATIC
                            || (t.word() == W_CONST && self.tok(i + 2).is_some_and(|n| n.k == K::P(b':'))))
                    {
                        self.const_depth.get_or_insert(0);
                    }
                    self.on_word(i, t, module_stream.quoted_until(), &mut handles, mutations.as_ref());
                }
                K::Raw => self.defining = false,
                K::Lit => {
                    if !self.scope.in_hermetic && self.rules.runs(Rule::RawSandboxExec) {
                        self.cost.add(Rule::RawSandboxExec);
                        self.raw_sandbox_exec(t);
                    }
                    if run_fmt_idiom {
                        let view = crate::rules::View {
                            text: self.text,
                            toks: &self.toks[..],
                            match_pos: &self.match_pos[..],
                            saw_allow_attr: self.saw_allow_attr,
                            local_allows: &self.local_allows[..],
                            scope: self.scope,
                        };
                        let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::FmtIdiom, alloc };
                        crate::rules::fmt_idiom::check_hex_lit(&view, &mut sink, i);
                    }
                }
                K::Life | K::Int | K::Float | K::P(_) | K::Other => {}
            }
            i += 1;
        };
        // Release all partial rule state before propagating the first failure.
        let before = if top_level_imports { 0 } else { self.cands.len() };
        if walk_result.is_ok() {
            for &binding in mut_borrows.active.iter() {
                self.finish_mut_borrow(binding);
            }
        }
        if let Some(index) = mutations {
            index.free();
        }
        wrappers.free();
        pending_impls.free();
        mut_borrows.active.free();
        mut_borrows.names.free();
        handles.fields.free();
        handles.owners.free();
        if let Some(uses) = handles.index_uses {
            uses.free();
        }
        handles.locals.free();
        mut_borrows.pending.free();
        if walk_result.is_ok() && self.refused.is_none() {
            self.finish_io_refs(io_refs);
            self.finish_imports(imports);
            self.finish_parallel_vecs(vec_runs);
        } else {
            io_refs.free();
            imports.free();
        }
        linear_methods.finish();
        while self.cands.len() > before {
            if let Some(cand) = self.cands.pop() {
                if let Err(blaze_own::Refused { why, .. }) = deferred.try_push(cand) {
                    self.refused.get_or_insert(why);
                    break;
                }
            }
        }
        // Preserve the original group order, then order any additional groups by rule ID.
        const DEFERRED_RANK: [usize; Rule::COUNT + 1] = {
            let mut ranks = [0; Rule::COUNT + 1];
            let mut i = 0;
            while i <= Rule::COUNT {
                ranks[i] = 5 + i;
                i += 1;
            }
            ranks[Rule::MutForUniqBorrow.index()] = 0;
            ranks[Rule::IoRef.index()] = 1;
            ranks[Rule::UnusedImport.index()] = 2;
            ranks[Rule::ParallelVecs.index()] = 3;
            ranks[Rule::LinearInLoop.index()] = 4;
            ranks
        };
        deferred.sort_unstable_by_key(|cand| {
            let rank = DEFERRED_RANK[cand.template.rule().index()];
            (rank, cand.range.start, cand.range.end, cand.template.id())
        });
        let append_result = self.cands.try_extend_from_slice(&deferred);
        deferred.free();
        let capture_result = map_errors.finish(self.cands);
        store_bindings.free();
        let stream_result = module_stream.finish(self.cands);
        walk_result?;
        if let Some(why) = self.refused {
            return Err(LintError::Refused(why));
        }
        append_result?;
        capture_result?;
        stream_result?;
        if !top_level_imports && self.rules.runs_any(RuleSet::COMPLEXITY_DENY_MASK) {
            crate::complexity_lint::run_for_pass(
                self.text,
                self.toks.as_slice(),
                self.rules,
                &mut self.cost,
                self.cands,
            );
        }
        Ok(())
    }

    #[inline]
    fn deeper(&mut self) {
        if let Some(depth) = &mut self.const_depth {
            *depth += 1;
        }
        if let Some(sig) = &mut self.sig {
            sig.depth += 1;
        }
    }

    /// A return type named `using` (possibly qualified) ends at the body brace.
    fn signature_group(&self, open: usize) -> bool {
        let Some(prev) = self.back(open, 1) else { return false };
        match prev.k {
            K::Ident | K::P(b'/') => crate::rules::signature_group(
                true, self.str_of(prev),
                open >= 3 && (self.colons_before(open - 1) || self.arrow(open - 2)),
            ),
            K::P(b'!') => self.back(open, 2).is_some_and(|t| matches!(t.k, K::Ident | K::Raw)),
            K::P(b'<') => true,
            // Distinguish `T<A, {N}>` from `where A: Trait, { body }`.
            // During lexing only the prefix and its delimiter index exist.
            K::P(b',' | b'=') => {
                let mut at = open - 1;
                let mut depth = 0usize;
                for _ in 0..4096 {
                    let Some(tok) = self.back(at, 1) else { return false };
                    at -= 1;
                    match tok.k {
                        K::P(b')' | b']' | b'}') => {
                            let Some(group) = self.token_view().opening(at) else { return false };
                            at = group;
                        }
                        K::P(b'>') if !self.arrow(at) && !self.after_pipe(at + 1) => depth += 1,
                        K::P(b'<') if depth == 0 => return true,
                        K::P(b'<') => depth = depth.saturating_sub(1),
                        K::P(b'(' | b'[' | b'{' | b';') | K::Hole => return false,
                        K::Ident if tok.word() == W_FN || self.str_of(tok) == "where" => return false,
                        K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Other | K::P(_) => {}
                    }
                }
                false
            }
            K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other | K::P(_) => false,
        }
    }

    fn open_brace(&mut self, open_tok: usize) using alloc: Alloc<'_> {
        let mut in_is_empty = self.frames.last().is_some_and(|f| f.in_is_empty);
        let mut in_const = self.const_depth.is_some() || self.frames.last().is_some_and(|f| f.in_const)
            || self.is_word(self.back(open_tok, 1), "const");
        let saved_const_depth = self.const_depth.take();
        let in_module = self.in_module();
        let assoc = self.assoc_now();
        let block = match self.sig {
            Some(sig) if sig.depth == 0 => {
                // These groups belong to the signature, before the function body.
                if self.signature_group(open_tok) {
                    if let Some(s) = &mut self.sig {
                        s.depth += 1;
                    }
                    if let Err(blaze_own::Refused { why, .. }) = self.frames.try_push(Frame {
                        import_prefix: None,
                        in_module,
                        assoc,
                        in_is_empty,
                        in_const,
                        saved_const_depth,
                        block: Block::Other,
                        query: false,
                        open_tok: low_u32(open_tok),
                        saved_battery_bound: self.battery_bound,
                        saved_cap_types: self.cap_types,
                        saved_digest_context: self.scope.has_digest_context,
                        saved_impl_copy_params: self.scope.impl_copy_params,
                        in_sig: true,
                    }) {
                        self.refused.get_or_insert(why);
                    }
                    return;
                }
                in_is_empty = self.tok(sig.fn_at + 1)
                    .is_some_and(|t| matches!(self.str_of(t), "is_empty" | "r#is_empty" | "k#is_empty"));
                // A contextual modifier may follow `const`, e.g. `const pure comptime fn`.
                let mut at = sig.fn_at;
                while self.back(at, 1).is_some_and(|t| {
                    t.k == K::Lit || t.word() == W_EXTERN
                        || (t.k == K::Ident && t.word() != W_CONST && is_fn_modifier(self.str_of(t)))
                }) {
                    at -= 1;
                }
                in_const = self.is_word(self.back(at, 1), "const");
                self.sig = None;
                if sig.item != u32::MAX {
                    if let Err(blaze_own::Refused { why, .. }) = self.bodies.try_push(sig.item) {
                        self.refused.get_or_insert(why);
                        return;
                    }
                }
                Block::Fn
            }
            // A brace inside a signature's brackets (a const generic's block): not its body.
            Some(_) => Block::Other,
            None => self.header.unwrap_or(Block::Other),
        };
        let query = block == Block::Trait && self.header_query;
        self.header = None;
        self.header_query = false;
        let import_prefix = self.import_prefix(open_tok);
        if let Err(blaze_own::Refused { why, .. }) = self.frames.try_push(Frame {
            import_prefix,
            in_module: in_module || block == Block::Module,
            assoc: block.container() || (block != Block::Fn && assoc),
            in_is_empty,
            in_const,
            saved_const_depth,
            block,
            query,
            open_tok: low_u32(open_tok),
            saved_battery_bound: self.battery_bound,
            saved_cap_types: self.cap_types,
            saved_digest_context: self.scope.has_digest_context,
            saved_impl_copy_params: self.scope.impl_copy_params,
            in_sig: false,
        }) {
            self.refused.get_or_insert(why);
            return;
        }
        // Split modules have already resolved direct use items in their keyed scope.
        let module = block == Block::Module && !self.has_holes;
        let end = self.closing(open_tok).unwrap_or(self.toks.len());
        self.enter_import_scope(open_tok + 1, end, module);
    }

    /// Computes all four upward comment walks (`clone`, `safety`, `seqcst`, `recursion`) in a
    /// single backward pass of at most `LOOK_UP` lines (instead of four separate line scans).
    fn classify_line(&self, line: usize, after_end: usize) -> crate::Context {
        let parent = self.scope.context;
        let rest = self.comment_on_line(line, after_end);
        let at_end = after_end == self.text.len();

        let mut clone_above: Option<Walk> = None;
        let mut safety_above: Option<Walk> = None;
        let mut seqcst_above: Option<Walk> = None;
        let mut recursion_above: Option<u8> = None;
        let mut ls = line;
        let mut k = 1u8;
        // Bounded: `LOOK_UP` (8) lines at most; exits early once all four marks are resolved.
        while k <= LOOK_UP {
            if ls == 0 {
                let consumed = k - 1;
                if clone_above.is_none() {
                    let ab = parent.clone_above;
                    clone_above = Some(if ab.dist != 0 && ab.dist <= LOOK_UP - consumed {
                        Walk { dist: ab.dist + consumed, mark: ab.mark }
                    } else {
                        Walk::NONE
                    });
                }
                if safety_above.is_none() {
                    let ab = parent.safety_above;
                    safety_above = Some(if ab.dist != 0 && ab.dist <= LOOK_UP - consumed {
                        Walk { dist: ab.dist + consumed, mark: ab.mark }
                    } else {
                        Walk::NONE
                    });
                }
                if seqcst_above.is_none() {
                    let ab = parent.seqcst_above;
                    seqcst_above = Some(if ab.dist != 0 && ab.dist <= LOOK_UP - consumed {
                        Walk { dist: ab.dist + consumed, mark: ab.mark }
                    } else {
                        Walk::NONE
                    });
                }
                if recursion_above.is_none() {
                    let ab = parent.recursion_above;
                    recursion_above = Some(if ab != 0 && ab <= RECURSION_LOOK_UP.saturating_sub(consumed) {
                        ab + consumed
                    } else {
                        0
                    });
                }
                break;
            }
            let end = ls - 1;
            let from = self.line_start(end);
            ls = from;
            let trimmed = self.text[from..end].trim();
            let comment = self.comment_on_line(from, end);
            if let Some(only) = comment.filter(|s| s.trim_end() == trimmed) {
                if clone_above.is_none() {
                    clone_above = clone_mark(only).map(|mark| Walk { dist: k, mark });
                }
                if safety_above.is_none() {
                    safety_above = safety_mark(only).map(|mark| Walk { dist: k, mark });
                }
                if seqcst_above.is_none() {
                    seqcst_above = seqcst_mark(only).map(|mark| Walk { dist: k, mark });
                }
                if recursion_above.is_none() && k <= RECURSION_LOOK_UP && trimmed.starts_with(RECURSION_MARK) {
                    recursion_above = Some(k);
                }
            } else {
                if comment.is_some() || trimmed.is_empty() || trimmed.ends_with([';', '{', '}']) {
                    let stop = Walk { dist: k, mark: Mark::Stop };
                    clone_above.get_or_insert(stop);
                    safety_above.get_or_insert(stop);
                    seqcst_above.get_or_insert(stop);
                }
            }
            if k >= RECURSION_LOOK_UP && recursion_above.is_none() {
                recursion_above = Some(0);
            }
            if clone_above.is_some()
                && safety_above.is_some()
                && seqcst_above.is_some()
                && recursion_above.is_some()
            {
                break;
            }
            k += 1;
        }

        crate::Context {
            clone_above: clone_above.unwrap_or(Walk::NONE),
            clone_after: rest.and_then(clone_mark)
                .or(if at_end { parent.clone_after } else { None }),
            safety_above: safety_above.unwrap_or(Walk::NONE),
            safety_after: rest.and_then(safety_mark).is_some()
                || (at_end && parent.safety_after),
            seqcst_above: seqcst_above.unwrap_or(Walk::NONE),
            seqcst_after: rest.and_then(seqcst_mark).is_some()
                || (at_end && parent.seqcst_after),
            recursion_above: recursion_above.unwrap_or(0),
        }
    }

    /// A child inherits marks above its first line and after its last line.
    fn hole(&mut self, i: usize, t: Tok, inherited: u16) using alloc: Alloc<'_> {
        let first = self.line_context(t.start);
        let last = self.line_context(t.end);
        let context = crate::Context {
            clone_after: last.clone_after,
            safety_after: last.safety_after,
            seqcst_after: last.seqcst_after,
            ..first
        };
        let mut marks = self.scope.marks;
        if self.in_trust_region(t.start) {
            marks = marks.union(crate::rules::INHERITED_LOCAL_TRUST);
        }
        if let Some(&mask) = self.local_allows.get(i) {
            marks = marks.union(crate::rules::inherited_safety(mask));
        }
        let scope = Scope {
            test: self.test_at(t.start),
            block: self.innermost(),
            assoc: self.assoc_now(),
            in_module: self.in_module(),
            bin_root: self.scope.bin_root,
            build_script: self.scope.build_script,
            blaze_edition: self.scope.blaze_edition,
            sans_io: self.scope.sans_io,
            own_heads: self.scope.own_heads,
            statics: self.scope.statics | inherited,
            lock_reason: self.scope.lock_reason || self.reasoned(t.start),
            // Only a hole directly in a marked trait's braces: a fn's body's items are not facts.
            query: self.frames.last().is_some_and(|f| f.query),
            trust_unsafe: self.scope.trust_unsafe,
            in_hermetic: self.scope.in_hermetic,
            in_fmt_impl: self.scope.in_fmt_impl,
            marks,
            constant_time: self.scope.constant_time || self.in_ct_region(t.start),
            unsafe_proven: self.scope.unsafe_proven || self.in_proof_region(t.start),
            battery_bound: self.battery_bound,
            cap_types: self.cap_types,
            has_digest_context: self.scope.has_digest_context,
            impl_copy_params: self.scope.impl_copy_params,
            context,
        };
        if let Err(blaze_own::Refused { why, .. }) = self.children.try_push(scope) {
            self.refused.get_or_insert(why);
        }
    }

    fn on_word(
        &mut self, i: usize, t: Tok, quoted_until: usize,
        handles: &mut HandleIndex<'u>, mutations: Option<&crate::autofix::Mutations<'u>>,
    ) using alloc: Alloc<'_> {
        if self.rules.runs(Rule::Renamed) {
            self.record_owner(handles, i, t);
        }
        let word_id = t.word();
        if word_id == NO_WORD {
            // No sequence/dispatch rule reads this word; check custom lock identifiers (`*Mutex`,
            // `*Lock`, `SpinLock`, `*Guard`, etc.) via 2-byte fast-reject when `shared-lock` runs,
            // plus recursive calls when `recursion` runs.
            self.defining = false;
            if self.rules.runs(Rule::SharedLock)
                && !t.in_attr()
                && crate::rules::shared_lock::is_custom_lock_ident(self.str_of(t))
            {
                let view = crate::rules::View {
                    text: self.text,
                    toks: &self.toks[..],
                    match_pos: &self.match_pos[..],
                    saw_allow_attr: self.saw_allow_attr,
                    local_allows: &self.local_allows[..],
                    scope: self.scope,
                };
                let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::SharedLock, alloc };
                crate::rules::shared_lock::check_at(&view, &mut sink, i);
            }
            if self.rules.runs(Rule::Recursion) {
                self.cost.add(Rule::Recursion);
                if self.sig.is_none() && !self.bodies.is_empty() {
                    self.recursion_name(i, t);
                }
            }
            return;
        }
        let class = WORD_CLASS[usize::from(word_id)];
        let was_defining = core::mem::replace(&mut self.defining, class & WC_DEFINING != 0);
        let rules = self.rules;
        if class & WC_DISPATCHED != 0 {
            match word_id {
                W_USE => {
                    // A precise capture bound does not start an import.
                    if !t.in_attr() && !t.after_dot() && !t.after_colons()
                        && !self.tok(i + 1).is_some_and(|next| next.k == K::P(b'<'))
                    {
                        self.in_use = true;
                        if rules.runs(Rule::PreferBstdBattery) {
                            let in_test = self.test_at(t.start) != TestBits::NONE;
                            let view = crate::rules::View {
                                text: self.text,
                                toks: &self.toks[..],
                                match_pos: &self.match_pos[..],
                                saw_allow_attr: self.saw_allow_attr,
                                local_allows: &self.local_allows[..],
                                scope: self.scope,
                            };
                            let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::PreferBstdBattery, alloc };
                            crate::rules::prefer_bstd_battery::check_use_at(
                                &view,
                                &mut sink,
                                i,
                                in_test,
                                &mut self.battery_reported,
                                &mut self.battery_bound,
                            );
                        } else if self.has_holes {
                            let in_test = self.test_at(t.start) != TestBits::NONE;
                            let view = crate::rules::View {
                                text: self.text,
                                toks: &self.toks[..],
                                match_pos: &self.match_pos[..],
                                saw_allow_attr: self.saw_allow_attr,
                                local_allows: &self.local_allows[..],
                                scope: self.scope,
                            };
                            crate::rules::prefer_bstd_battery::record_use_bound_at(
                                &view,
                                i,
                                in_test,
                                &mut self.battery_bound,
                            );
                        }
                    }
                }
                W_AS => {
                    if rules.runs(Rule::Casts)
                        && !(self.scope.blaze_edition && rules.runs(Rule::BlazeEditionAsCast))
                    {
                        self.cost.add(Rule::Casts);
                        self.cast(i, t);
                    }
                    if rules.runs(Rule::BoolAsInt) {
                        self.cost.add(Rule::BoolAsInt);
                        self.bool_as_int(i, t);
                    }
                }
                W_CLONE => {
                    if !t.in_comptime() && !t.in_attr() && rules.runs(Rule::Clones) {
                        self.cost.add(Rule::Clones);
                        self.clone_call(i, t, handles);
                    }
                    if t.in_loop() && !t.in_attr() && rules.runs(Rule::CloneInLoop) {
                        let view = crate::rules::View {
                            text: self.text,
                            toks: &self.toks[..],
                            match_pos: &self.match_pos[..],
                            saw_allow_attr: self.saw_allow_attr,
                            local_allows: &self.local_allows[..],
                            scope: self.scope,
                        };
                        let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::CloneInLoop, alloc };
                        crate::rules::clone_in_loop::check_at(&view, &mut sink, i);
                    }
                }
                W_GLOBAL if rules.runs(Rule::Allocs) && !self.in_use => {
                    self.cost.add(Rule::Allocs);
                    self.push(Template::AllocGlobal, t.start, t.end, None);
                }
                W_FN if !t.in_attr() => {
                    self.fn_word(i, t);
                    if self.saw & crate::sequences::SAW_KEY_BUILDER != 0
                        && !t.in_attr()
                        && rules.runs(Rule::IncompleteKeyHashDestructure)
                    {
                        let view = crate::rules::View {
                            text: self.text,
                            toks: &self.toks[..],
                            match_pos: &self.match_pos[..],
                            saw_allow_attr: self.saw_allow_attr,
                            local_allows: &self.local_allows[..],
                            scope: self.scope,
                        };
                        let mut sink = crate::rules::Sink {
                            refused: &mut self.refused,
                            cands: self.cands,
                            template: Template::IncompleteKeyHashDestructure,
                            alloc,
                        };
                        crate::rules::incomplete_key_hash_destructure::check_fn(&view, &mut sink, i);
                    }
                    // `fn_word` reads the signature for each of these rules that runs.
                    for rule in [Rule::Allocs, Rule::Untyped, Rule::Recursion] {
                        if rules.runs(rule) {
                            self.cost.add(rule);
                        }
                    }
                    if let Some(index) = mutations {
                        self.check_unused_mut_fn_at(i, index);
                    }
                    if (self.saw & SAW_CAPABILITY) != 0
                        && rules.runs(Rule::CapabilityShadowed)
                        && i >= self.cap_skip_until
                    {
                        let view = crate::rules::View {
                            text: self.text,
                            toks: &self.toks[..],
                            match_pos: &self.match_pos[..],
                            saw_allow_attr: self.saw_allow_attr,
                            local_allows: &self.local_allows[..],
                            scope: self.scope,
                        };
                        let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::CapabilityShadowed, alloc };
                        if let Some(next) = crate::rules::capability_shadowed::check_fn_at(&view, &mut sink, i) {
                            self.cap_skip_until = next;
                        }
                    }
                    if !self.scope.in_fmt_impl
                        && (self.saw & (SAW_LIT | SAW_FMT_MAGIC)) == (SAW_LIT | SAW_FMT_MAGIC)
                        && rules.runs(Rule::FmtIdiom)
                        && i >= self.fmt_skip_until
                    {
                        let view = crate::rules::View {
                            text: self.text,
                            toks: &self.toks[..],
                            match_pos: &self.match_pos[..],
                            saw_allow_attr: self.saw_allow_attr,
                            local_allows: &self.local_allows[..],
                            scope: self.scope,
                        };
                        let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::FmtIdiom, alloc };
                        if let Some(next) = crate::rules::fmt_idiom::check_fn_at(&view, &mut sink, i) {
                            self.fmt_skip_until = next;
                        }
                    }
                    if (self.saw & (SAW_MATCH | SAW_LIT)) == (SAW_MATCH | SAW_LIT)
                        && rules.runs(Rule::StringDispatch)
                        && !self.scope.marks.has(crate::rules::SPELLING_TABLE)
                        && i >= self.sd_skip_until
                    {
                        let view = crate::rules::View {
                            text: self.text,
                            toks: &self.toks[..],
                            match_pos: &self.match_pos[..],
                            saw_allow_attr: self.saw_allow_attr,
                            local_allows: &self.local_allows[..],
                            scope: self.scope,
                        };
                        let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::StringDispatch, alloc };
                        if let Some(next) = crate::rules::string_dispatch::check_word(&view, &mut sink, i, W_FN) {
                            self.sd_skip_until = next;
                        }
                    }
                    if (self.saw & SAW_MAP_SET) != 0
                        && rules.runs(Rule::ParallelSameKeyMaps)
                        && i >= self.pm_skip_until
                    {
                        let view = crate::rules::View {
                            text: self.text,
                            toks: &self.toks[..],
                            match_pos: &self.match_pos[..],
                            saw_allow_attr: self.saw_allow_attr,
                            local_allows: &self.local_allows[..],
                            scope: self.scope,
                        };
                        let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::ParallelSameKeyMaps, alloc };
                        if let Some(next) = crate::rules::parallel_maps::check_fn_at(&view, &mut sink, i) {
                            self.pm_skip_until = next;
                        }
                    }
                }
                W_TYPE if !t.in_attr() => {
                    self.type_word(i, t);
                    if rules.runs(Rule::Untyped) {
                        self.cost.add(Rule::Untyped);
                    }
                }
                W_IMPL => {
                    if self.sig.is_none() {
                        self.header_query = false;
                        self.header = Some(Block::Impl);
                    }
                    if (self.saw & (SAW_MATCH | SAW_LIT)) == (SAW_MATCH | SAW_LIT)
                        && rules.runs(Rule::StringDispatch)
                        && !self.scope.marks.has(crate::rules::SPELLING_TABLE)
                        && i >= self.sd_skip_until
                    {
                        let view = crate::rules::View {
                            text: self.text,
                            toks: &self.toks[..],
                            match_pos: &self.match_pos[..],
                            saw_allow_attr: self.saw_allow_attr,
                            local_allows: &self.local_allows[..],
                            scope: self.scope,
                        };
                        let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::StringDispatch, alloc };
                        if let Some(next) = crate::rules::string_dispatch::check_word(&view, &mut sink, i, W_IMPL) {
                            self.sd_skip_until = next;
                        }
                    }
                }
                W_TRAIT => {
                    if self.sig.is_none() {
                        // A `#[blaze::query]` trait's fns are `query-option`'s ([`Scope::query`]):
                        // read only when it runs, as `lock_exception`'s reasons are.
                        self.header_query = (self.saw & SAW_QUERY) != 0 && rules.runs(Rule::QueryOption) && {
                            let view = crate::rules::View {
                                text: self.text,
                                toks: &self.toks[..],
                                match_pos: &self.match_pos[..],
                                saw_allow_attr: self.saw_allow_attr,
                                local_allows: &self.local_allows[..],
                                scope: self.scope,
                            };
                            crate::rules::query_option::marks_query(&view, i)
                        };
                        self.header = Some(Block::Trait);
                    }
                }
                W_MOD => {
                    if self.sig.is_none() {
                        self.header_query = false;
                        self.header = Some(Block::Module);
                    }
                    if (rules.runs(Rule::PreferBstdBattery) || self.has_holes) && !t.in_attr() {
                        let in_test = self.test_at(t.start) != TestBits::NONE;
                        let view = crate::rules::View {
                            text: self.text,
                            toks: &self.toks[..],
                            match_pos: &self.match_pos[..],
                            saw_allow_attr: self.saw_allow_attr,
                            local_allows: &self.local_allows[..],
                            scope: self.scope,
                        };
                        crate::rules::prefer_bstd_battery::record_mod_at(
                            &view,
                            i,
                            in_test,
                            &mut self.battery_bound,
                        );
                    }
                }
                W_STRUCT => {
                    if (self.saw & SAW_CELL) != 0
                        && rules.runs(Rule::ThreadBoundCache)
                        && i >= self.tbc_skip_until
                    {
                        let view = crate::rules::View {
                            text: self.text,
                            toks: &self.toks[..],
                            match_pos: &self.match_pos[..],
                            saw_allow_attr: self.saw_allow_attr,
                            local_allows: &self.local_allows[..],
                            scope: self.scope,
                        };
                        let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::ThreadBoundCache, alloc };
                        if let Some(next) = crate::rules::thread_bound_cache::check_struct_at(&view, &mut sink, i) {
                            self.tbc_skip_until = next;
                        }
                    }
                    if (self.saw & SAW_MAP_SET) != 0
                        && rules.runs(Rule::ParallelSameKeyMaps)
                        && i >= self.pm_skip_until
                    {
                        let view = crate::rules::View {
                            text: self.text,
                            toks: &self.toks[..],
                            match_pos: &self.match_pos[..],
                            saw_allow_attr: self.saw_allow_attr,
                            local_allows: &self.local_allows[..],
                            scope: self.scope,
                        };
                        let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::ParallelSameKeyMaps, alloc };
                        if let Some(next) = crate::rules::parallel_maps::check_struct_at(&view, &mut sink, i) {
                            self.pm_skip_until = next;
                        }
                    }
                    if (self.saw & SAW_BUCKET_VEC) != 0
                        && rules.runs(Rule::ParallelBuckets)
                        && i >= self.pb_skip_until
                    {
                        let view = crate::rules::View {
                            text: self.text,
                            toks: &self.toks[..],
                            match_pos: &self.match_pos[..],
                            saw_allow_attr: self.saw_allow_attr,
                            local_allows: &self.local_allows[..],
                            scope: self.scope,
                        };
                        let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::ParallelBuckets, alloc };
                        if let Some(next) = crate::rules::parallel_buckets::check_struct_at(&view, &mut sink, i) {
                            self.pb_skip_until = next;
                        }
                    }
                }
                W_FOR => {
                    if self.header == Some(Block::Impl) && !matches!(self.tok(i + 1), Some(n) if n.k == K::P(b'<')) {
                        self.header = Some(Block::TraitImpl);
                    } else if !t.in_comptime() && !t.in_attr()
                        && !matches!(self.word(self.back(i, 1)), Some("inline" | "comptime"))
                        && !self.is_word(self.tok(i + 1), "const")
                    {
                        if rules.runs(Rule::ManualSliceIdioms) {
                            self.cost.add(Rule::ManualSliceIdioms);
                            self.manual_index_loop(i, t, &mut handles.index_uses);
                        }
                        if (self.saw & SAW_LEN) != 0 && !t.in_attr() && rules.runs(Rule::IndexedSliceLoop) {
                            let view = crate::rules::View {
                                text: self.text,
                                toks: &self.toks[..],
                                match_pos: &self.match_pos[..],
                                saw_allow_attr: self.saw_allow_attr,
                                local_allows: &self.local_allows[..],
                                scope: self.scope,
                            };
                            let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::IndexedSliceLoop, alloc };
                            crate::rules::indexed_slice_loop::check_at(&view, &mut sink, i, W_FOR);
                        }
                    }
                }
                W_WHILE => {
                    if (self.saw & SAW_LEN) != 0 && !t.in_attr() && !t.in_comptime() && rules.runs(Rule::IndexedSliceLoop) {
                        let view = crate::rules::View {
                            text: self.text,
                            toks: &self.toks[..],
                            match_pos: &self.match_pos[..],
                            saw_allow_attr: self.saw_allow_attr,
                            local_allows: &self.local_allows[..],
                            scope: self.scope,
                        };
                        let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::IndexedSliceLoop, alloc };
                        crate::rules::indexed_slice_loop::check_at(&view, &mut sink, i, W_WHILE);
                    }
                }
                W_SELF => {
                    if let Some(sig) = self.sig.filter(|sig| sig.depth == 1) {
                        if let Some(fn_rec) = self.fns.get_mut(crate::index(sig.item)) {
                            fn_rec.has_self = true;
                        }
                    }
                }
                W_UNWRAP | W_EXPECT if t.stop_site(i, quoted_until) && rules.runs(Rule::Stops)
                    && !(self.scope.blaze_edition && rules.runs(Rule::UnwrapExpectInProd)) =>
                {
                    self.cost.add(Rule::Stops);
                    self.stop(i, t, word_id);
                }
                W_STD | W_ALLOC if rules.runs(Rule::Ambient) => {
                    self.cost.add(Rule::Ambient);
                    self.ambient_head(i, t, word_id);
                }
                W_UNSAFE => {
                    if rules.runs(Rule::UnsafeComment) {
                        self.cost.add(Rule::UnsafeComment);
                        self.unsafe_word(i, t);
                    }
                    if !self.scope.trust_unsafe && rules.runs(Rule::WorkspaceUnsafe) {
                        self.cost.add(Rule::WorkspaceUnsafe);
                        self.workspace_unsafe_word(i, t);
                    }
                    if rules.runs(Rule::UnsafeDisallowed) {
                        self.cost.add(Rule::UnsafeDisallowed);
                        self.unsafe_disallowed_word(i, t);
                    }
                    if rules.runs(Rule::UnprovenUnsafe) {
                        self.cost.add(Rule::UnprovenUnsafe);
                        self.unproven_unsafe_word(i, t);
                    }
                }
                W_ORDERING if rules.runs(Rule::SeqCstUnexplained) => {
                    self.cost.add(Rule::SeqCstUnexplained);
                    self.seqcst_word(i, t);
                }
                W_REF if (self.saw & SAW_MUT) != 0 && rules.runs(Rule::MutRef) => {
                    self.cost.add(Rule::MutRef);
                    self.ref_mut_word(i, t);
                }
                W_LET => {
                    if rules.runs(Rule::MutForUniqBorrow) {
                        self.cost.add(Rule::MutForUniqBorrow);
                    }
                    if !self.frames.is_empty() && self.saw_let_mut {
                        if let Some(index) = mutations {
                            self.check_unused_mut_let_at(i, index);
                        }
                    }
                }
                W_GET if rules.runs(Rule::MagicSliceLen) => {
                    self.cost.add(Rule::MagicSliceLen);
                    self.magic_slice_get(i, t);
                }
                W_STARTS_WITH if rules.runs(Rule::MagicSliceLen) => {
                    self.cost.add(Rule::MagicSliceLen);
                    self.magic_slice_starts_with(i, t);
                }
                W_LEN if rules.runs(Rule::ManualSliceIdioms) => {
                    self.cost.add(Rule::ManualSliceIdioms);
                    self.manual_len_zero(i, t);
                }
                W_FIND if rules.runs(Rule::ManualSliceIdioms) => {
                    self.cost.add(Rule::ManualSliceIdioms);
                    self.manual_find_split(i, t);
                }
                W_ALLOC_TYPE if rules.runs(Rule::TestAmbientLeak) => {
                    self.cost.add(Rule::TestAmbientLeak);
                    self.test_global_alloc(i, t);
                }
                W_EXTERN => {
                    if rules.runs(Rule::TestAmbientLeak) {
                        self.cost.add(Rule::TestAmbientLeak);
                        self.test_extern_std(i, t);
                    }
                    if rules.runs(Rule::UnsafeDisallowed) {
                        self.cost.add(Rule::UnsafeDisallowed);
                        self.unsafe_disallowed_extern(i, t);
                    }
                    if !t.in_attr() {
                        if rules.runs(Rule::PreferBstdBattery) {
                            let in_test = self.test_at(t.start) != TestBits::NONE;
                            let view = crate::rules::View {
                                text: self.text,
                                toks: &self.toks[..],
                                match_pos: &self.match_pos[..],
                                saw_allow_attr: self.saw_allow_attr,
                                local_allows: &self.local_allows[..],
                                scope: self.scope,
                            };
                            let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::PreferBstdBattery, alloc };
                            crate::rules::prefer_bstd_battery::check_extern_crate_at(
                                &view,
                                &mut sink,
                                i,
                                in_test,
                                &mut self.battery_reported,
                                &mut self.battery_bound,
                            );
                        } else if self.has_holes {
                            let in_test = self.test_at(t.start) != TestBits::NONE;
                            let view = crate::rules::View {
                                text: self.text,
                                toks: &self.toks[..],
                                match_pos: &self.match_pos[..],
                                saw_allow_attr: self.saw_allow_attr,
                                local_allows: &self.local_allows[..],
                                scope: self.scope,
                            };
                            crate::rules::prefer_bstd_battery::record_extern_crate_bound_at(
                                &view,
                                i,
                                in_test,
                                &mut self.battery_bound,
                            );
                        }
                    }
                }
                W_LEAK if rules.runs(Rule::HeapLeak) => {
                    self.check_heap_leak_at(i, t);
                }
                W_MATCH => {
                    if rules.runs(Rule::HandWrittenDerivable) {
                        self.check_hand_written_discriminant(i, t);
                    }
                    if (self.saw & SAW_LIT) != 0
                        && rules.runs(Rule::StringDispatch)
                        && !self.scope.marks.has(crate::rules::SPELLING_TABLE)
                        && i >= self.sd_skip_until
                    {
                        let view = crate::rules::View {
                            text: self.text,
                            toks: &self.toks[..],
                            match_pos: &self.match_pos[..],
                            saw_allow_attr: self.saw_allow_attr,
                            local_allows: &self.local_allows[..],
                            scope: self.scope,
                        };
                        let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::StringDispatch, alloc };
                        let _ = crate::rules::string_dispatch::check_word(&view, &mut sink, i, W_MATCH);
                    }
                }
                W_PROC_MACRO | W_PROC_MACRO_DERIVE | W_PROC_MACRO_ATTRIBUTE
                    if i >= quoted_until && rules.runs(Rule::ProcMacroDef)
                        && !(word_id == W_PROC_MACRO && rules.runs(Rule::ProcMacroFnLike))
                        && !rules.macro_policy(self.scope.blaze_edition)
                        && !(self.scope.blaze_edition && rules.runs(Rule::BlazeEditionProcMacro))
                        && !self.colons_at(i + 1)
                        && self.back(i, 1).is_some_and(|b| b.k == K::P(b'['))
                        && self.back(i, 2).is_some_and(|b| b.k == K::P(b'#')) =>
                {
                    self.push(Template::ProcMacroDef, self.toks[i - 2].start, t.end, None);
                }
                W_BLAZE_SYS
                    if self.scope.sans_io
                        && rules.runs(Rule::SansIoCore)
                        && !self.method(i)
                        && (self.colons_at(i + 1)
                            || (self.in_use && self.back(i, 1).is_some_and(|b| b.word() == W_USE))
                            || (self.back(i, 1).is_some_and(|b| b.word() == W_CRATE)
                                && self.back(i, 2).is_some_and(|b| b.word() == W_EXTERN))) =>
                {
                    self.cost.add(Rule::SansIoCore);
                    self.push(Template::SansIoPath, t.start, t.end, None);
                }
                W_NO_MANGLE | W_EXPORT_NAME | W_LINK_SECTION
                    if rules.runs(Rule::UnsafeDisallowed)
                        && self.back(i, 1).is_some_and(|b| b.k == K::P(b'['))
                        && (self.back(i, 2).is_some_and(|b| b.k == K::P(b'#'))
                            || (self.back(i, 2).is_some_and(|b| b.k == K::P(b'!'))
                                && self.back(i, 3).is_some_and(|b| b.k == K::P(b'#')))) =>
                {
                    self.cost.add(Rule::UnsafeDisallowed);
                    let start = if self.back(i, 2).is_some_and(|b| b.k == K::P(b'#')) {
                        self.toks[i - 2].start
                    } else {
                        self.toks[i - 3].start
                    };
                    self.push(Template::UnsafeDisallowed, start, t.end, None);
                }
                W_ASM | W_GLOBAL_ASM | W_NAKED_ASM
                    if rules.runs(Rule::UnsafeDisallowed) && !self.method(i) =>
                {
                    if let Some(bang) = self.tok(i + 1).filter(|bang| bang.k == K::P(b'!')) {
                        self.cost.add(Rule::UnsafeDisallowed);
                        self.push(Template::UnsafeDisallowed, t.start, bang.end, None);
                    }
                }
                _ => {}
            }
        }
        const EXTRA: u64 = WC_COLLECTION | WC_RENAME | WC_STATIC | WC_SANS_IO | WC_LOCK_TYPE | WC_MOD_ANY;
        if class & EXTRA != 0 {
            if class & WC_COLLECTION != 0 && !self.in_use && !was_defining {
                if rules.runs(Rule::Ambient) {
                    self.cost.add(Rule::Ambient);
                    self.collection(i, t, word_id);
                }
                if word_id == W_ARC && rules.runs(Rule::DoubleIndirectionArc) {
                    self.cost.add(Rule::DoubleIndirectionArc);
                    self.double_indirection_arc(i, t);
                }
            }
            if class & WC_RENAME != 0 && rules.runs(Rule::Renamed) {
                self.cost.add(Rule::Renamed);
                self.renamed(i, t, self.str_of(t), handles);
            }
            if class & WC_STATIC != 0 {
                if rules.runs(Rule::ProcessStatic) {
                    self.cost.add(Rule::ProcessStatic);
                    self.process_static(i, t, word_id);
                }
                if word_id != W_THREAD_LOCAL && rules.runs(Rule::UnsafeDisallowed) {
                    if let Some(m) = self.tok(i + 1).filter(|m| m.word() == W_MUT) {
                        self.cost.add(Rule::UnsafeDisallowed);
                        self.push(Template::UnsafeDisallowed, t.start, m.end, None);
                    }
                }
            }
            if class & WC_SANS_IO != 0 && self.scope.sans_io && rules.runs(Rule::SansIoCore) {
                self.cost.add(Rule::SansIoCore);
                self.sans_io_word(i, t, word_id, class);
            }
            if class & WC_LOCK_TYPE != 0 && rules.runs(Rule::LockWithoutReason) {
                self.cost.add(Rule::LockWithoutReason);
                self.lock_ctor(i, t, self.str_of(t));
            }
            if class & WC_MOD_ANY != 0 {
                let view = crate::rules::View {
                    text: self.text,
                    toks: &self.toks[..],
                    match_pos: &self.match_pos[..],
                    saw_allow_attr: self.saw_allow_attr,
                    local_allows: &self.local_allows[..],
                    scope: self.scope,
                };
                let brace = self.frames.last().map(|frame| crate::index(frame.open_tok));
                if i >= quoted_until && !t.in_attr() && (class & WC_MOD_DISCARDED) != 0 && rules.runs(Rule::DiscardedError) {
                    let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::DiscardedError, alloc };
                    crate::rules::discarded_error::check_word(
                        &view, i, word_id, brace, rules.runs(Rule::IgnoredFallibleResult), &mut sink,
                    );
                }
                if (class & WC_MOD_HOST_TARGET) != 0
                    && rules.runs(Rule::HostTargetFact)
                    && !self.scope.marks.has(crate::rules::HOST_GLUE)
                {
                    let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::HostTargetFact, alloc };
                    crate::rules::host_target_fact::check_word(&view, &mut sink, i, word_id);
                }
                if (class & WC_MOD_CORE_ASSERT) != 0 && rules.runs(Rule::CoreAssertEq) {
                    let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::CoreAssertEq, alloc };
                    crate::rules::core_assert_eq::check_at(&view, &mut sink, i);
                }
                if (class & (WC_MOD_SPELLING_KW | WC_MOD_SPELLING_METHOD)) != 0
                    && (self.saw & SAW_LIT) != 0
                    && rules.runs(Rule::PathBySpelling)
                    && !self.scope.marks.has(crate::rules::SPELLING_TABLE)
                {
                    let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::PathBySpelling, alloc };
                    crate::rules::path_by_spelling::check_word(&view, &mut sink, i, word_id, class);
                }
                if (class & WC_MOD_FREESTANDING) != 0 && rules.runs(Rule::FreestandingBound) {
                    let root_allowed = self.scope.bin_root || self.scope.marks.has(crate::rules::BOUND_ROOT);
                    let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::FreestandingBound, alloc };
                    crate::rules::freestanding_bound::check_word(&view, &mut sink, i, word_id, root_allowed);
                }
                if (class & WC_MOD_SHARED_LOCK) != 0 && !t.in_attr() && rules.runs(Rule::SharedLock) {
                    let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::SharedLock, alloc };
                    crate::rules::shared_lock::check_at(&view, &mut sink, i);
                }
                if (class & WC_MOD_ALLOC_LOOP) != 0
                    && t.in_loop()
                    && !t.in_attr()
                    && rules.runs(Rule::AllocInLoop)
                {
                    let capability = self.capability_constructor(i);
                    let block_close = self.enclosing_brace_end();
                    let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::AllocInLoop, alloc };
                    crate::rules::alloc_in_loop::check_at(&view, &mut sink, i, word_id, capability, block_close);
                }
                if (class & WC_MOD_PTR_CHASE) != 0
                    && !t.in_attr()
                    && rules.runs(Rule::PointerChasingCollection)
                {
                    let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::PointerChasingCollection, alloc };
                    crate::rules::pointer_chasing_collection::check_at(&view, &mut sink, i, word_id);
                }
                if (class & WC_MOD_COMPILE_PAT) != 0
                    && t.in_loop()
                    && !t.in_attr()
                    && (self.saw_in_loop & SAW_COMPILE_PAT) != 0
                    && rules.runs(Rule::CompileInLoop)
                {
                    let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::CompileInLoop, alloc };
                    crate::rules::compile_in_loop::check_at(&view, &mut sink, i);
                }
                if (class & WC_MOD_ZIP) != 0
                    && (t.after_dot() || view.after_pipe(i))
                    && !t.in_attr()
                    && (self.saw & SAW_ZIP) != 0
                    && rules.runs(Rule::ZipTruncating)
                {
                    let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::ZipTruncating, alloc };
                    crate::rules::zip_truncating::check_at(&view, &mut sink, i);
                }
                if (class & WC_MOD_COLLECT) != 0
                    && (t.after_dot() || view.after_pipe(i))
                    && !t.in_attr()
                    && (self.saw & SAW_COLLECT) != 0
                    && rules.runs(Rule::CollectThenIter)
                {
                    let mut sink = crate::rules::Sink { refused: &mut self.refused, cands: self.cands, template: Template::CollectThenIter, alloc };
                    crate::rules::collect_then_iter::check_at(&view, &mut sink, i);
                }
            }
        }
        if rules.runs(Rule::Recursion) {
            self.cost.add(Rule::Recursion);
            if self.sig.is_none() && !self.bodies.is_empty() {
                self.recursion_name(i, t);
            }
        }
    }

    #[inline]
    pub(crate) fn push_cand(&mut self, cand: Cand) {
        if self.refused.is_some() {
            return;
        }
        with alloc = self.alloc {
            if let Err(blaze_own::Refused { why, .. }) = self.cands.try_push(cand) {
                self.refused.get_or_insert(why);
            }
        }
    }

    #[inline]
    fn push(&mut self, template: Template, start: u32, end: u32, arg: Option<Arg>) {
        self.push_cand(Cand { template, range: Span::new(start, end), arg, plan: Plan::None });
    }

    // ---- test code ----------------------------------------------------------------------

    /// Test attributes apply even mid-line. Only the allocator mark is line-based.
    fn attribute(&mut self, i: usize, t: Tok) using alloc: Alloc<'_> {
        if t.in_attr() {
            return;
        }
        let pos = crate::index(t.start);
        if self.constant_time_attr(i) {
            return;
        }
        if self.rules.runs(Rule::UnprovenUnsafe) && self.unsafe_proven_attr(i) {
            return;
        }
        if self.rules.runs(Rule::LockWithoutReason) && self.lock_exception(i, t) {
            return;
        }
        let inner = self.tok(i + 1).is_some_and(|tok| tok.k == K::P(b'!'));
        let open = i + 1 + usize::from(inner);
        if !self.tok(open).is_some_and(|tok| tok.k == K::P(b'[')) {
            return;
        }
        let Some(close) = self.closing(open) else { return };
        if self.rules.runs(Rule::Allocs) && self.first_on_line(pos) {
            if let Some(end) = expects_implicit_allocator(&self.text[pos..crate::index(self.toks[close].end)]) {
                self.push(Template::AllocExpect, t.start, t.start + low_u32(end), None);
            }
        }
        let Some(flavor) = self.test_attribute(open + 1, close, inner) else { return };
        // Stacked attributes and items nested inside test modules need no repeat scan.
        if self.test_at(t.start).meets(flavor) {
            return;
        }
        if inner {
            let end = self.enclosing_brace_end().map_or(low_u32(self.text.len()), |at| self.toks[at].end);
            self.push_region(Span::new(t.start, end), flavor);
            return;
        }
        let region_end = self.item_end(close + 1);
        self.push_region(Span::new(t.start, region_end), flavor);
    }

    fn test_attribute(&self, head: usize, close: usize, inner: bool) -> Option<TestBits> {
        crate::scan::test_attribute(
            head, close, inner, |i| self.tok(i).map(|t| self.str_of(t)), |i| self.closing(i),
        )
    }

    /// The annotated item's body, semicolon or child hole. Nested groups have
    /// already been paired by the lexer, including groups in stacked attributes.
    fn item_end(&self, mut j: usize) -> u32 {
        while let Some(t) = self.tok(j) {
            if matches!(t.k, K::Hole | K::P(b';')) {
                return t.end;
            }
            if matches!(t.k, K::P(b'}' | b')' | b']')) {
                return t.start;
            }
            if let Some(close) = self.closing(j) {
                if t.k == K::P(b'{') && !self.signature_group(j) {
                    return self.toks[close].end;
                }
                j = close;
            }
            j += 1;
        }
        low_u32(self.text.len())
    }

    // ---- casts --------------------------------------------------------------------------

    /// casts.rs: `as` (not in a `use`) then a primitive integer type's name, not a path's
    /// start (`u32::MAX`).
    fn cast(&mut self, i: usize, t: Tok) {
        if self.in_use {
            return;
        }
        let Some(ty) = self.tok(i + 1) else { return };
        if ty.k != K::Ident || !INTEGERS.contains(&self.str_of(ty)) {
            return;
        }
        if matches!(self.tok(i + 2), Some(c) if c.k == K::P(b':') && c.start == ty.end) && self.colons_at(i + 2) {
            return;
        }
        self.push(Template::CastToInt, t.start, ty.end, Some(Arg::Span(Span::new(ty.start, ty.end))));
    }

    // ---- clones -------------------------------------------------------------------------

    /// clones.rs: `.clone()` (not `..clone`), or `Clone::clone(`; its kind by its comment,
    /// then by its receiver's declaration in this item.
    fn clone_call(&mut self, i: usize, t: Tok, handles: &mut HandleIndex<'u>) using alloc: Alloc<'_> {
        let next = self.tok(i + 1);
        let receiver = if self.method(i) {
            let closes = matches!(next, Some(n) if n.k == K::P(b'('))
                && matches!(self.tok(i + 2), Some(n) if n.k == K::P(b')'));
            if !closes {
                return;
            }
            self.receiver(i - 1)
        } else if self.colons_before(i) && self.is_word(self.back(i, 3), "Clone") {
            if !matches!(next, Some(n) if n.k == K::P(b'(')) && !self.piped_call(i) {
                return;
            }
            None
        } else if self.after_pipe(i) && self.piped_call(i) {
            self.receiver(i.saturating_sub(2))
        } else {
            return;
        };
        let handle_kind = match receiver {
            Some(recv) => self.declared_handle(handles, recv, i),
            None => None,
        };
        let context = self.line_context(t.start);
        let above = context.clone_above;
        let template = match context.clone_after.or((above.dist != 0).then_some(above.mark)) {
            Some(Mark::Handle) => Template::CloneHandle,
            Some(Mark::ErrorPath) => Template::CloneErrorPath,
            Some(Mark::Deep) => Template::CloneDeep,
            None | Some(Mark::Stop | Mark::Unsorted | Mark::Safety | Mark::SeqCst) => {
                if handle_kind.is_some() {
                    Template::CloneHandle
                } else {
                    Template::CloneUnknown
                }
            }
        };
        let is_method = self.method(i);
        let end = if is_method { self.tok(i + 2).map_or(t.end, |c| c.end) } else { t.end };
        let plan = if is_method && template == Template::CloneHandle {
            match handle_kind {
                Some(HandleKind::Capability) => Plan::Replace { range: Span::new(t.start, t.end), text: "share" },
                Some(HandleKind::Unknown) | None => Plan::None,
            }
        } else {
            Plan::None
        };
        self.push_cand(Cand { template, range: Span::new(t.start, end), arg: None, plan });
    }

    /// A receiver with a preceding field dot can be declared after the call.
    /// Token context already accounts for intervening comments and whitespace.
    fn receiver(&self, dot: usize) -> Option<Receiver<'u>> {
        let last = self.tok(dot.checked_sub(1)?)?;
        let name = match last.k {
            K::Ident => self.str_of(last),
            K::Raw => self.str_of(last).get(2..)?,
            K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => return None,
        };
        Some(Receiver { name, is_field: last.after_dot() })
    }

    /// Cache token positions, not capability resolution. Imports at each
    /// call determine whether handle_at can suggest a sharing method.
    fn declared_handle(
        &mut self, index: &mut HandleIndex<'u>, recv: Receiver<'u>, call: usize,
    ) -> Option<HandleKind> using alloc: Alloc<'_> {
        if recv.is_field {
            if !index.fields_ready {
                for k in 0..self.toks.len() {
                    let Some(name) = self.word(self.tok(k)) else { continue };
                    if let Some(ty) = self.handle_type(k) {
                        if !index.fields.contains_key(name) {
                            if let Err(blaze_own::Refused { why, .. }) = index.fields.try_insert(name, ty) {
                                self.refused.get_or_insert(why);
                                return None;
                            }
                        }
                    }
                }
                index.fields_ready = true;
            }
            return self.handle_at(*index.fields.get(recv.name)?);
        }
        let from = self.last_fn.unwrap_or(0);
        for k in index.local_cursor.max(from)..call {
            let Some(name) = self.word(self.tok(k)) else { continue };
            let ty = self.handle_type(k).or_else(|| self.handle_value(k));
            if let Some(ty) = ty {
                if !index.locals.get(name).is_some_and(|&(decl, _)| decl >= from) {
                    if let Err(blaze_own::Refused { why, .. }) = index.locals.try_insert(name, (k, ty)) {
                        self.refused.get_or_insert(why);
                        return None;
                    }
                }
            }
        }
        index.local_cursor = call;
        let &(decl, ty) = index.locals.get(recv.name)?;
        if decl < from {
            return None;
        }
        self.handle_at(ty)
    }

    fn handle_type(&self, name: usize) -> Option<usize> {
        if !matches!(self.tok(name + 1), Some(t) if t.k == K::P(b':')) || self.colons_at(name + 1) {
            return None;
        }
        let mut k = name + 2;
        while matches!(self.tok(k), Some(t) if t.k == K::P(b'&')) {
            k += 1;
        }
        if matches!(self.word(self.tok(k)), Some("mut" | "uniq")) {
            k += 1;
        }
        let last = self.path_end(k)?;
        if matches!(self.tok(last + 1), Some(t) if t.k == K::P(b'<')) {
            classify_handle(self.word(self.tok(last))?)?;
            return Some(last);
        }
        None
    }

    fn handle_at(&self, k: usize) -> Option<HandleKind> {
        let word = self.word(self.tok(k))?;
        let kind = classify_handle(word)?;
        let cap = if self.colons_before(k) {
            self.cap_path_before(k)
                || (self.is_word(self.back(k, 3), "cap")
                    && !self.colons_before(k - 3)
                    && cap_exports(self.cap_types) & parse_collection_bit(word) != 0)
        } else {
            self.cap_types & parse_collection_bit(word) != 0
        };
        Some(if cap { HandleKind::Capability } else { kind })
    }

    fn handle_value(&self, name: usize) -> Option<usize> {
        let eq = self.tok(name + 1)?;
        let k = name + 2;
        if eq.k != K::P(b'=')
            || matches!(self.tok(k), Some(n) if matches!(n.k, K::P(b'=' | b'>')) && n.start == eq.end)
        {
            return None;
        }
        let last = self.path_end(k)?;
        // `Arc::<T>::default()`: the path stops at a turbofish, its last word the type (as
        // clones.rs's `path_run` stops at the `<`).
        let ty = if self.colons_at(last + 1) {
            last
        } else if last >= k + 3 {
            last - 3
        } else {
            return None;
        };
        classify_handle(self.word(self.tok(ty))?)?;
        Some(ty)
    }

    /// The last token of the path `name (:: name)*` starting at `k`.
    fn path_end(&self, k: usize) -> Option<usize> {
        self.word(self.tok(k))?;
        let mut last = k;
        // Bounded: each turn moves `last` forward by one segment.
        while self.colons_at(last + 1) && self.word(self.tok(last + 3)).is_some() {
            last += 3;
        }
        Some(last)
    }

    // ---- fn and type: allocs, untyped, recursion ----------------------------------------

    fn fn_word(&mut self, i: usize, t: Tok) using alloc: Alloc<'_> {
        self.last_fn = Some(i);
        let name = self.tok(i + 1);
        let named = match name {
            Some(n) if n.k == K::Ident => Some(self.str_of(n)),
            Some(n) if n.k == K::Raw => self.str_of(n).get(2..),
            Some(_) | None => None,
        };
        let in_trait_impl = self.innermost() == Block::TraitImpl;
        if let (Some(name), Some(name_tok), false) = (named, name, in_trait_impl) {
            let rules = self.rules;
            let needs_sig = rules.runs(Rule::Allocs)
                || rules.runs(Rule::Untyped)
                || rules.runs(Rule::BoolParam)
                || rules.runs(Rule::SwappableParameters)
                || rules.runs(Rule::PrimitiveMeaning)
                || rules.runs(Rule::AnonTupleReturn);
            let params = if needs_sig { self.fn_param_parens(i) } else { None };
            let close = params.and_then(|(_, right)| self.fn_tail_end(right + 1));
            if rules.runs(Rule::Allocs) && name != "main" {
                if let Some(ty) = close.and_then(|end| self.fixes_allocator(i + 1, end)) {
                    self.push(Template::AllocSignature, t.start, name_tok.end, Some(Arg::Span(ty)));
                }
            }
            let main_module = self.scope.bin_root && !self.in_module();
            if let Some(close) = close.filter(|_| rules.runs(Rule::Untyped) && !main_module && !self.scope.build_script) {
                let found = self.untyped_errors(i + 1, close);
                const KINDS: [Template; 4] =
                    [Template::UntypedString, Template::UntypedStr, Template::UntypedBoxed, Template::UntypedAnyhow];
                for (kind, span) in KINDS.iter().zip(found) {
                    if let Some(span) = span {
                        self.push(*kind, t.start, name_tok.end, Some(Arg::Span(span)));
                    }
                }
            }
            if let (Some(close), Some((left, right))) = (close, params) {
                if (rules.runs(Rule::BoolParam)
                    || rules.runs(Rule::SwappableParameters)
                    || rules.runs(Rule::PrimitiveMeaning))
                    && self.is_pub_fn(i)
                {
                    self.check_newtype_params(left, right, name);
                }
                if rules.runs(Rule::AnonTupleReturn) {
                    self.check_anon_tuple_return(t.start, name_tok.end, right + 1, close);
                }
            }
        }
        if let Some(n) = name.filter(|n| self.sig.is_none() && matches!(n.k, K::Ident | K::Raw)) {
            let run_rec = self.rules.runs(Rule::Recursion);
            let run_unproven = self.rules.runs(Rule::UnprovenUnsafe);
            let item = if run_rec || self.rules.runs(Rule::Renamed) || run_unproven {
                let marked = run_rec && self.line_context(t.start).recursion_above != 0;
                let has_contract = run_unproven && self.fn_has_contract(i);
                let idx = low_u32(self.fns.len());
                if let Err(blaze_own::Refused { why, .. }) = self.fns.try_push(FnRec {
                    at: low_u32(i),
                    name: Span::new(n.start, n.end),
                    assoc: self.assoc_now(),
                    has_self: false,
                    recursive: false,
                    marked,
                    has_contract,
                }) {
                    self.refused.get_or_insert(why);
                    return;
                }
                idx
            } else {
                u32::MAX
            };
            self.sig = Some(Sig { item, fn_at: i, depth: 0 });
        }
    }

    /// untyped.rs's alias kind: `type X = <a Result with an untyped error>;`.
    fn type_word(&mut self, i: usize, t: Tok) using alloc: Alloc<'_> {
        if !self.rules.runs(Rule::Untyped) || (self.scope.bin_root && !self.in_module()) || self.scope.build_script {
            return;
        }
        // `-> type` and `comptime T: type` introduce no alias.
        if self.sig.is_some() || !self.tok(i + 1).is_some_and(|n| matches!(n.k, K::Ident | K::Raw)) {
            return;
        }
        let Some(close) = self.signature_end(i + 1) else { return };
        let Some(eq) = self.alias_eq(i + 1, close) else { return };
        if self.untyped_errors(eq + 1, close).iter().any(Option::is_some) {
            let (Some(first), Some(last)) = (self.tok(eq + 1), self.back(close, 1)) else { return };
            let name_end = self.tok(i + 1).map_or(t.end, |n| n.end);
            self.push(Template::UntypedAlias, t.start, name_end, Some(Arg::Span(Span::new(first.start, last.end))));
        }
    }

    /// End of a type alias. Jump over delimited groups, including array
    /// lengths and const expressions. An unmatched angle cannot extend a
    /// malformed declaration past a semicolon or the next alias.
    fn signature_end(&self, from: usize) -> Option<usize> {
        let mut depth = 0usize;
        let mut j = from;
        // Bounded: each turn moves `j` forward, to the last token at most.
        while let Some(t) = self.tok(j) {
            match t.k {
                K::P(b'{') if depth == 0 && self.signature_group(j) => j = self.closing(j)?,
                K::P(b'{' | b';') if depth == 0 => return Some(j),
                K::P(b'(' | b'[' | b'{') => j = self.closing(j)?,
                K::P(b'<') => depth += 1,
                K::P(b'>') if !self.arrow(j) && !self.after_pipe(j + 1) => depth = depth.checked_sub(1)?,
                K::P(b')' | b']' | b'}' | b';') | K::Hole => return None,
                K::Ident if t.word() == W_TYPE && self.tok(j + 1)
                    .is_some_and(|n| matches!(n.k, K::Ident | K::Raw)) => return None,
                K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Other | K::P(_) => {}
            }
            j += 1;
        }
        None
    }

    /// The `>` at `j` is `->`'s.
    #[inline]
    fn arrow(&self, j: usize) -> bool {
        matches!((self.back(j, 1), self.tok(j)), (Some(m), Some(g)) if m.k == K::P(b'-') && m.end == g.start)
    }

    /// Whether the `fn` at token `fn_at` has a `pub` visibility modifier immediately preceding it.
    fn is_pub_fn(&self, fn_at: usize) -> bool {
        let mut j = fn_at;
        let mut steps = 0usize;
        while j > 0 && steps < 10 {
            j -= 1;
            steps += 1;
            let Some(t) = self.tok(j) else { break };
            match t.k {
                K::Ident => match self.str_of(t) {
                    "pub" => return true,
                    word if word == "extern" || is_fn_modifier(word) => continue,
                    _ => return false,
                },
                K::Lit => continue,
                K::P(b')') => {
                    let Some(open) = self.find_matching_open(j, b'(', b')') else { return false };
                    j = open;
                }
                K::Raw | K::Life | K::Int | K::Float | K::Hole | K::Other | K::P(_) => return false,
            }
        }
        false
    }

    /// Check public function parameters together using the signature's indexed
    /// delimiters, including functions with `Fn(...) -> T` generic bounds.
    fn check_newtype_params(&mut self, lparen: usize, rparen: usize, fn_name: &str) {
        // One parameter of lookahead suffices for adjacent swaps and the
        // single-flag setter exemption, including long generated signatures.
        let mut previous = None;
        let mut named = 0usize;
        let mut start = lparen + 1;
        let mut angles = 0usize;
        let mut idx = start;
        while idx <= rparen {
            let Some(tok) = self.tok(idx) else { return };
            if idx == rparen || (tok.k == K::P(b',') && angles == 0) {
                if start < idx {
                    let next = self.parse_param_slice(start, idx);
                    if let Some(param) = previous {
                        self.check_param(param, next, false);
                    }
                    named += usize::from(next.is_some());
                    previous = next;
                }
                start = idx + 1;
            } else {
                match tok.k {
                    K::P(b'(' | b'[' | b'{') => {
                        let Some(close) = self.closing(idx) else { return };
                        idx = close;
                    }
                    K::P(b'<') => angles += 1,
                    K::P(b'>') if !self.arrow(idx) && !self.after_pipe(idx + 1) => {
                        angles = angles.saturating_sub(1);
                    }
                    K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other | K::P(_) => {}
                }
            }
            idx += 1;
        }
        if let Some(param) = previous {
            let setter = named == 1 && (fn_name.starts_with("set_") || fn_name == "from_bool");
            self.check_param(param, None, setter);
        }
    }

    fn check_param(&mut self, p: ParsedParam, next: Option<ParsedParam>, setter: bool) {
        if self.rules.runs(Rule::BoolParam) && p.prim == Some(PrimKind::Bool) && !setter {
            self.push(Template::BoolParam, p.name_span.start, p.ty_span.end, Some(Arg::Span(p.name_span)));
        }
        if self.rules.runs(Rule::PrimitiveMeaning) && p.is_numeric && carries_primitive_meaning(p.name_span.of(self.text)) {
            self.push(Template::PrimitiveMeaning, p.name_span.start, p.ty_span.end, Some(Arg::Span(p.ty_span)));
        }
        if let Some(next) = next {
            if self.rules.runs(Rule::SwappableParameters) && p.prim.is_some() && p.prim == next.prim
                && !is_symmetric_param_pair(p.name_span.of(self.text), next.name_span.of(self.text))
            {
                self.push(Template::SwappableParameters, p.name_span.start, next.ty_span.end, Some(Arg::Span(p.ty_span)));
            }
        }
    }

    fn parse_param_slice(&self, from: usize, to: usize) -> Option<ParsedParam> {
        let mut j = from;
        while j < to {
            let t = self.tok(j)?;
            if t.k == K::P(b'#') {
                j += 1;
                if self.tok(j).is_some_and(|b| b.k == K::P(b'[')) {
                    j = self.closing(j)? + 1;
                }
                continue;
            }
            if t.k == K::Ident && (self.str_of(t) == "mut"
                || (self.str_of(t) == "comptime" && self.tok(j + 1).is_some_and(|n| n.k == K::Ident)))
            {
                j += 1;
                continue;
            }
            break;
        }
        let name_tok = self.tok(j)?;
        if name_tok.k != K::Ident {
            return None;
        }
        let name_str = self.str_of(name_tok);
        if name_str == "self" || name_str.starts_with('_') {
            return None;
        }
        let colon = self.tok(j + 1)?;
        if colon.k != K::P(b':') {
            return None;
        }
        let ty_from = j + 2;
        if ty_from >= to {
            return None;
        }
        let first_ty = self.tok(ty_from)?;
        let last_ty = self.back(to, 1)?;
        let ty_span = Span::new(first_ty.start, last_ty.end);

        let class = if ty_from + 1 == to && first_ty.k == K::Ident {
            classify_primitive(self.str_of(first_ty))
        } else if first_ty.k == K::P(b'&') && last_ty.k == K::Ident && self.str_of(last_ty) == "str" {
            let len = to - ty_from;
            if len == 2 || (len == 3 && self.tok(ty_from + 1).is_some_and(|t| t.k == K::Life)) {
                PrimClass { kind: Some(PrimKind::Str), is_numeric: false }
            } else {
                PrimClass::NONE
            }
        } else {
            PrimClass::NONE
        };
        Some(ParsedParam {
            name_span: Span::new(name_tok.start, name_tok.end),
            ty_span,
            prim: class.kind,
            is_numeric: class.is_numeric,
        })
    }

    /// Checks a function's return type (`-> ...` inside `from..close`) for anonymous tuples
    /// carrying unnamed state such as `(Option<T>, bool)`, `(T, bool)`, `Option<(A, B, C)>`, or
    /// `Result<(A, bool), E>`.
    fn check_anon_tuple_return(&mut self, fn_start: u32, name_end: u32, from: usize, close: usize) {
        // Find top-level `->` after the parameter list.
        let mut depth = 0usize;
        let mut ret_start = None;
        let mut j = from;
        while j < close {
            if let Some(t) = self.tok(j) {
                match t.k {
                    K::P(b'(' | b'[' | b'<' | b'{') => depth += 1,
                    K::P(b'>') if self.arrow(j) && depth == 0 => {
                        ret_start = Some(j + 1);
                        break;
                    }
                    K::P(b')' | b']' | b'>' | b'}') => depth = depth.saturating_sub(1),
                    K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other | K::P(_) => {}
                }
            }
            j += 1;
        }
        let Some(ret_from) = ret_start else { return };

        // Stop before top-level clauses. A capability type is not a return type.
        let mut ret_end = close;
        let mut d = 0usize;
        let mut k = ret_from;
        while k < close {
            if let Some(t) = self.tok(k) {
                match t.k {
                    K::P(b'(' | b'[' | b'<' | b'{') => d += 1,
                    K::P(b')' | b']' | b'>' | b'}') => d = d.saturating_sub(1),
                    K::Ident if d == 0 && matches!(self.str_of(t), "where" | "using" | "requires" | "ensures")
                        && self.after_signature_type(k) => {
                        ret_end = k;
                        break;
                    }
                    K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other | K::P(_) => {}
                }
            }
            k += 1;
        }
        if ret_from >= ret_end {
            return;
        }

        // Unwrap leading `Option<...>` or `Result<..., E>` wrapper (or qualified `core::option::Option<...>`).
        let mut tuple_open = None;
        let Some(first) = self.tok(ret_from) else { return };
        if first.k == K::P(b'(') {
            tuple_open = Some(ret_from);
        } else {
            // Scan optional path prefix ending in `Option` or `Result` followed by `<(`.
            let mut p = ret_from;
            while p + 2 < ret_end {
                let Some(tok) = self.tok(p) else { break };
                if tok.k == K::Ident
                    && matches!(self.str_of(tok), "Option" | "Result")
                    && self.tok(p + 1).is_some_and(|x| x.k == K::P(b'<'))
                    && self.tok(p + 2).is_some_and(|x| x.k == K::P(b'('))
                {
                    tuple_open = Some(p + 2);
                    break;
                }
                if tok.k == K::Ident || tok.k == K::P(b':') {
                    p += 1;
                } else {
                    break;
                }
            }
        }
        let Some(open) = tuple_open else { return };

        // Scan the tuple `( elem_0, elem_1, ... )` at paren depth 1.
        let mut tdepth = 1usize;
        let mut elem_count = 0usize;
        let mut has_token_in_elem = false;
        let mut has_state_type = false;
        let mut tuple_close = None;
        let mut m = open + 1;
        while m < ret_end {
            let Some(tok) = self.tok(m) else { break };
            match tok.k {
                K::P(b'(' | b'[' | b'<' | b'{') => {
                    tdepth += 1;
                    has_token_in_elem = true;
                }
                K::P(b')') if tdepth == 1 => {
                    if has_token_in_elem {
                        elem_count += 1;
                    }
                    tuple_close = Some(m);
                    break;
                }
                K::P(b')' | b']' | b'>' | b'}') => {
                    tdepth = tdepth.saturating_sub(1);
                    has_token_in_elem = true;
                }
                K::P(b',') if tdepth == 1 => {
                    if has_token_in_elem {
                        elem_count += 1;
                        has_token_in_elem = false;
                    }
                }
                K::Ident => {
                    has_token_in_elem = true;
                    if tdepth == 1 && matches!(self.str_of(tok), "bool" | "Option" | "Result") {
                        has_state_type = true;
                    }
                }
                K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other | K::P(_) => {
                    has_token_in_elem = true;
                }
            }
            m += 1;
        }
        let Some(close_tok_idx) = tuple_close else { return };

        // Flag any tuple with 2+ elements carrying unnamed state (`bool` / `Option` / `Result`)
        // OR any tuple with 3+ elements.
        if elem_count >= 2 && (has_state_type || elem_count >= 3) {
            let Some(open_tok) = self.tok(open) else { return };
            let Some(close_tok) = self.tok(close_tok_idx) else { return };
            let tuple_span = Span::new(open_tok.start, close_tok.end);
            self.push(
                Template::AnonTupleReturn,
                fn_start,
                name_end,
                Some(Arg::Span(tuple_span)),
            );
        }
    }

    /// Detects `match expr { Variant => <int>, ... }` with `>= 8` arms mapping directly to
    /// integer literals (a hand-written discriminant table where `#[repr(u8)]`,
    /// `core::mem::discriminant`, `bstd::reflect::EnumMeta`, or `bstd::comptime` derive belongs).
    fn check_hand_written_discriminant(&mut self, match_at: usize, match_tok: Tok) {
        // Find opening `{` of the `match` body at paren/bracket depth 0.
        let mut depth = 0usize;
        let mut open = None;
        let mut j = match_at + 1;
        let scan_limit = (match_at + 48).min(self.toks.len());
        while j < scan_limit {
            if let Some(t) = self.tok(j) {
                match t.k {
                    K::P(b'(' | b'[') => depth += 1,
                    K::P(b')' | b']') => depth = depth.saturating_sub(1),
                    K::P(b'{') if depth == 0 => {
                        open = Some(j);
                        break;
                    }
                    K::P(b';') if depth == 0 => return,
                    K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other | K::P(_) => {}
                }
            }
            j += 1;
        }
        let Some(open) = open else { return };

        // Count top-level `=> <int_literal>` arms inside `{ ... }`.
        let Some(close) = self.closing(open) else { return };
        let mut int_arms = 0u32;
        let mut total_arms = 0u32;
        let mut k = open + 1;
        while k < close {
            let Some(t) = self.tok(k) else { break };
            match t.k {
                K::P(b'{' | b'(' | b'[') => {
                    let Some(end) = self.closing(k) else { return };
                    k = end;
                }
                K::P(b'=')
                    if self.tok(k + 1).is_some_and(|g| g.k == K::P(b'>') && t.end == g.start) =>
                {
                    total_arms += 1;
                    // Check if arm body is a bare integer literal followed by `,` or `}`.
                    if self.tok(k + 2).is_some_and(|lit| lit.k == K::Int)
                        && self
                            .tok(k + 3)
                            .is_some_and(|after| matches!(after.k, K::P(b',' | b'}')))
                    {
                        int_arms += 1;
                    }
                    k += 1;
                }
                K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other | K::P(_) => {}
            }
            k += 1;
        }
        if total_arms >= 8 && int_arms >= 8 && u64::from(int_arms) * 4 >= u64::from(total_arms) * 3 {
            self.push(
                Template::HandWrittenDiscriminant,
                match_tok.start,
                match_tok.end,
                Some(Arg::Int(int_arms)),
            );
        }
    }

    /// Flags `Arc<Vec<...>>` and `Arc<String>` (including path-qualified forms and optional
    /// allocator parameters) in type syntax, advising `bstd::cap::ThinArcSlice` / `bstd::cap::ThinStr`.
    fn double_indirection_arc(&mut self, i: usize, arc_tok: Tok) {
        if self.method(i) || !matches!(self.tok(i + 1), Some(t) if t.k == K::P(b'<')) {
            return;
        }
        let mut k = i + 2;
        if self.colons_at(k) {
            k += 2;
        }
        let Some(last) = self.path_end(k) else { return };
        let inner_tok = self.toks[last];
        let limit = (i + 128).min(self.toks.len());
        let after_inner = match inner_tok.word() {
            W_VEC => {
                if !matches!(self.tok(last + 1), Some(t) if t.k == K::P(b'<')) {
                    return;
                }
                let Some(vec_close) = self.closing_angle_from(last + 1, 0, limit) else { return };
                vec_close + 1
            }
            W_STRING => match self.tok(last + 1).map(|t| t.k) {
                Some(K::P(b'>' | b',')) => last + 1,
                Some(K::P(b'<')) => {
                    let Some(str_close) = self.closing_angle_from(last + 1, 0, limit) else { return };
                    str_close + 1
                }
                Some(K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other | K::P(_)) | None => return,
            },
            _ => return,
        };
        let arc_close = match self.tok(after_inner).map(|t| t.k) {
            Some(K::P(b'>')) => after_inner,
            Some(K::P(b',')) => {
                let Some(close) = self.closing_angle_from(after_inner + 1, 1, limit) else { return };
                close
            }
            Some(K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other | K::P(_)) | None => return,
        };
        let end = self.toks[arc_close].end;
        self.push(
            Template::DoubleIndirectionArc,
            arc_tok.start,
            end,
            Some(Arg::Span(Span::new(inner_tok.start, inner_tok.end))),
        );
    }

    /// Finds the closing `>` that brings angle depth from `initial_depth` to 0, starting at token
    /// `start` up to `limit`, bailing on a hole or an unmatched `;`/`{`/`}`.
    fn closing_angle_from(&self, start: usize, initial_depth: usize, limit: usize) -> Option<usize> {
        let mut angle_depth = initial_depth;
        let mut group_depth = 0usize;
        let mut j = start;
        // Bounded: one turn per token up to `limit`.
        while j < limit {
            let t = self.tok(j)?;
            match t.k {
                K::Hole => return None,
                K::P(b';' | b'{' | b'}') if group_depth == 0 => return None,
                K::P(b'(' | b'[') => group_depth += 1,
                K::P(b')' | b']') => group_depth = group_depth.checked_sub(1)?,
                K::P(b'<') if group_depth == 0 => angle_depth += 1,
                K::P(b'>') if group_depth == 0 && !self.arrow(j) => {
                    angle_depth = angle_depth.checked_sub(1)?;
                    if angle_depth == 0 {
                        return Some(j);
                    }
                }
                K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Other | K::P(_) => {}
            }
            j += 1;
        }
        None
    }

    /// Flags literal `"sandbox-exec"` or `"/usr/bin/sandbox-exec"` outside `bstd::procs::hermetic`.
    fn raw_sandbox_exec(&mut self, t: Tok) {
        // Minimum length is `"sandbox-exec"` (14 bytes including quotes).
        if t.end - t.start < 14 {
            return;
        }
        let Some(inner) = unquote_string_literal(self.str_of(t)) else { return };
        if is_sandbox_exec_program(inner) {
            self.push(Template::RawSandboxExec, t.start, t.end, None);
        }
    }

    /// The `<..>` opening at `open` (to `limit`): its count of top-level arguments (a trailing
    /// comma adds none), its first and its last argument as token ranges.
    fn type_args(&self, open: usize, limit: usize) -> Option<TypeArgs> {
        let close = self.closing_angle(open, limit)?;
        let mut count = 0usize;
        let mut from = open + 1;
        let mut first = None;
        let mut last = (from, from);
        let mut j = from;
        // Visit only immediate children. Nested Result and allocator types
        // have their own queries and must not rescan all descendants.
        while j < close {
            let t = self.tok(j)?;
            match t.k {
                K::P(b'<') => j = self.closing_angle(j, close)?,
                K::P(b'(' | b'[' | b'{') => j = self.closing(j)?,
                K::P(b',') => {
                    if from == j {
                        return None;
                    }
                    count += 1;
                    last = (from, j);
                    first.get_or_insert(last);
                    from = j + 1;
                }
                K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other | K::P(_) => {}
            }
            j += 1;
        }
        if close > from {
            count += 1;
            last = (from, close);
            first.get_or_insert(last);
        }
        Some(TypeArgs { count, first: first.unwrap_or(last), last })
    }

    /// allocs.rs's `fixes_allocator` over tokens `from..to`: the first type that fixes its
    /// caller's allocator.
    fn fixes_allocator(&self, from: usize, to: usize) -> Option<Span> {
        let mut k = from;
        // Bounded: one turn per token of the signature.
        while k < to {
            if let Some(word) = self.word(self.tok(k)) {
                // Capability containers leave the allocator to the caller.
                if parse_collection_bit(word) != 0 && self.capability_constructor(k) {
                    k += 1;
                    continue;
                }
                let next_open = k + 1 < to && matches!(self.tok(k + 1), Some(n) if n.k == K::P(b'<'));
                let t = self.toks[k];
                if word == "String" && !next_open {
                    return Some(Span::new(t.start, t.end));
                }
                let fixed = next_open && ALLOCATING.iter().any(|&(name, arity)| {
                    name == word && self.type_args(k + 1, to).is_some_and(|args| {
                        args.count + 1 == arity || (args.count == arity && self.names_global(args.last))
                    })
                });
                if fixed {
                    let end = self.closing_angle(k + 1, to).map_or(t.end, |c| self.toks[c].end);
                    return Some(Span::new(t.start, end));
                }
            }
            k += 1;
        }
        None
    }

    /// The argument `range` is `Global` or ends in `::Global`.
    fn names_global(&self, (from, to): (usize, usize)) -> bool {
        to > from && self.is_word(self.tok(to - 1), "Global") && (to - 1 == from || self.colons_before(to - 1))
    }

    /// An unfinished type cannot borrow a closing angle from the next item.
    /// Keep function pointer types and qualified names inside their generic.
    fn starts_item_in_angles(&self, i: usize, tok: Tok) -> bool {
        if tok.after_dot() || tok.after_colons() {
            return false;
        }
        let word = self.str_of(tok);
        matches!(word, "trait" | "struct" | "enum" | "mod" | "static" | "pub" | "macro")
            || (word == "impl" && self.token_view().punct(i + 1, b'<'))
            || (matches!(word, "law" | "fn" | "quotient")
                && crate::rules::decl_ident(&self.token_view(), i + 1).is_some())
    }

    /// Pair candidate type angles once for every rule. Ordinary groups isolate
    /// comparisons from outer types. Only '<' needs a forward link, so reuse
    /// its vacant delimiter slot and the lexer's stack.
    fn index_angles(&mut self) -> Result<(), LintError> using alloc: Alloc<'_> {
        let Some(first) = self.toks.iter().position(|t| t.k == K::P(b'<')) else { return Ok(()) };
        for (i, tok) in self.toks.iter().enumerate().skip(first) {
            match tok.k {
                K::P(b'<') => self.delim_stack.try_push(low_u32(i))?,
                K::P(b'>') if !self.after_pipe(i + 1) && !self.arrow(i)
                    && !self.token_view().pair(i - 1, b'=', b'>') =>
                {
                    if let Some(&open) = self.delim_stack.last().filter(|&&pos| pos != NO_MATCH_POS) {
                        let _ = self.delim_stack.pop();
                        if let Some(slot) = self.match_pos.get_mut(crate::index(open)) {
                            *slot = low_u32(i);
                        }
                    }
                }
                K::P(b'(' | b'[' | b'{') => self.delim_stack.try_push(NO_MATCH_POS)?,
                // A generic default uses a single '='. The first '=' of
                // '==' or '=>' invalidates pending angles at this depth.
                K::P(b'=') if !self.token_view().pair(i, b'=', b'=') && !self.token_view().pair(i, b'=', b'>') => {}
                K::Ident if matches!(self.delim_stack.last(), None | Some(&NO_MATCH_POS))
                    || !self.starts_item_in_angles(i, *tok) => {}
                K::P(b')' | b']' | b'}' | b';' | b'=') | K::Hole | K::Ident => {
                    while self.delim_stack.last().is_some_and(|&pos| pos != NO_MATCH_POS) {
                        let _ = self.delim_stack.pop();
                    }
                    if matches!(tok.k, K::P(b')' | b']' | b'}')) {
                        let _ = self.delim_stack.pop();
                    }
                }
                K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Other | K::P(_) => {}
            }
        }
        self.delim_stack.clear();
        Ok(())
    }

    fn closing_angle(&self, open: usize, limit: usize) -> Option<usize> {
        crate::rules::scope_track::matching_angle_close(&self.token_view(), open).filter(|&end| end < limit)
    }

    /// untyped.rs's `untyped_errors` over tokens `from..to`: per kind (string, str, boxed,
    /// anyhow), the range of the first error of it.
    fn untyped_errors(&self, from: usize, to: usize) -> [Option<Span>; 4] {
        let mut found = [None; 4];
        let mut k = from;
        // Bounded: one turn per token of the signature.
        while k < to {
            match self.word(self.tok(k)) {
                Some("anyhow") if self.colons_at(k + 1) => {
                    let then = self.tok(k + 4);
                    let anyhow = match self.word(self.tok(k + 3)) {
                        Some("Error") => true,
                        Some("Result") => match then {
                            Some(n) if n.k == K::P(b'<') => {
                                self.type_args(k + 4, to).is_some_and(|args| args.count == 1)
                            }
                            Some(_) | None => true,
                        },
                        Some(_) | None => false,
                    };
                    if anyhow && found[3].is_none() {
                        let end = self.tok(k + 3).map_or(self.toks[k].end, |s| s.end);
                        found[3] = Some(Span::new(self.toks[k].start, end));
                    }
                }
                Some("Result") if matches!(self.tok(k + 1), Some(n) if n.k == K::P(b'<')) => {
                    if let Some(args) = self.type_args(k + 1, to).filter(|a| a.count >= 2) {
                        let (start, end) = args.last;
                        if let Some(kind) = self.error_kind(args.last) {
                            found[kind].get_or_insert(Span::new(self.toks[start].start, self.toks[end - 1].end));
                        }
                    }
                }
                Some(_) | None => {}
            }
            k += 1;
        }
        found
    }

    /// untyped.rs's `error_kind`: 0 `String`, 1 `&str`, 2 `Box<dyn ..Error..>`, 3 anyhow's.
    fn error_kind(&self, (from, to): (usize, usize)) -> Option<usize> {
        let first = self.tok(from)?;
        if first.k == K::P(b'&') {
            let mut k = from + 1;
            if matches!(self.tok(k), Some(t) if t.k == K::Life) {
                k += 1;
            }
            if self.is_word(self.tok(k), "mut") {
                k += 1;
            }
            return (k + 1 == to && self.is_word(self.tok(k), "str")).then_some(1);
        }
        let mut path_to = from;
        // Bounded: one turn per token of the argument.
        while path_to < to && !matches!(self.tok(path_to), Some(t) if t.k == K::P(b'<')) {
            path_to += 1;
        }
        let last = path_to.checked_sub(1).filter(|l| *l >= from)?;
        let segment = self.word(self.tok(last))?;
        if last != from && !self.colons_before(last) {
            return None;
        }
        match segment {
            "String" => Some(0),
            "Error" if (from..last).any(|k| self.is_word(self.tok(k), "anyhow")) => Some(3),
            "Box" if path_to < to => {
                let TypeArgs { first: (a, b), .. } = self.type_args(path_to, to)?;
                if !self.is_word(self.tok(a), "dyn") {
                    return None;
                }
                // Each `+` part's last segment before its `<`.
                let mut part_end = a + 1;
                let mut k = a + 1;
                // Only top-level bounds belong to this dyn object. Skip any
                // generic or grouped arguments of a bound in constant time.
                while k <= b {
                    if k < b {
                        if self.toks[k].k == K::P(b'<') {
                            k = self.closing_angle(k, b)? + 1;
                            continue;
                        }
                        if let Some(end) = self.closing(k) {
                            k = end + 1;
                            continue;
                        }
                    }
                    let at_end = k == b || matches!(self.tok(k), Some(t) if t.k == K::P(b'+'));
                    if at_end {
                        let mut seg_end = part_end;
                        // Bounded: one turn per token of the part.
                        while seg_end < k && !matches!(self.tok(seg_end), Some(t) if t.k == K::P(b'<')) {
                            seg_end += 1;
                        }
                        if seg_end > part_end && self.is_word(self.tok(seg_end - 1), "Error") {
                            return Some(2);
                        }
                        part_end = k + 1;
                    }
                    k += 1;
                }
                None
            }
            _ => None,
        }
    }

    /// untyped.rs's `alias_eq`: the first `=` outside brackets, not `==` or `=>`.
    fn alias_eq(&self, from: usize, to: usize) -> Option<usize> {
        let mut depth = 0usize;
        let mut k = from;
        // Bounded: one turn per token of the item.
        while k < to {
            let t = self.tok(k)?;
            match t.k {
                K::P(b'<' | b'(' | b'[' | b'{') => depth += 1,
                K::P(b'>') if self.arrow(k) => {}
                K::P(b'>' | b')' | b']' | b'}') => depth = depth.checked_sub(1)?,
                K::P(b'=') if depth == 0 => {
                    let joined = matches!(self.tok(k + 1), Some(n) if matches!(n.k, K::P(b'=' | b'>')) && n.start == t.end);
                    if !joined {
                        return Some(k);
                    }
                }
                K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other | K::P(_) => {}
            }
            k += 1;
        }
        None
    }

    /// recursion.rs: in the innermost open body, its function's name called as the function
    /// is (bare or `self::` for a free one, `Self::` or `self.` for an associated one).
    fn recursion_name(&mut self, i: usize, t: Tok) {
        let Some(&inner) = self.bodies.last() else { return };
        let f = self.fns[crate::index(inner)];
        if f.recursive || f.name.len() != t.end - t.start || f.name.of(self.text) != self.str_of(t) {
            return;
        }
        let recursive = match self.call_of(i) {
            Some(Called::Bare | Called::SelfModule) => !f.assoc,
            Some(Called::SelfType) => f.assoc,
            Some(Called::SelfMethod) => f.assoc && f.has_self,
            Some(Called::Other) | None => false,
        };
        if recursive {
            self.fns[crate::index(inner)].recursive = true;
            if !f.marked {
                self.push(Template::Recursion, f.name.start, f.name.end, Some(Arg::Span(Span::new(t.start, t.end))));
            }
        }
    }

    /// recursion.rs's `call_of`.
    fn call_of(&self, i: usize) -> Option<Called> {
        let mut j = i + 1;
        if self.colons_at(j) {
            j = crate::rules::scope_track::matching_angle_close(&self.token_view(), j + 2)? + 1;
        }
        if !matches!(self.tok(j), Some(t) if t.k == K::P(b'('))
            && !(crate::rules::scope_track::piped_path(&self.token_view(), i)
                && !self.colons_at(j) && crate::rules::macro_input_end(&self.token_view(), j).is_none())
        {
            return None;
        }
        let prev = self.back(i, 1);
        match prev {
            Some(p) if p.k == K::P(b'.') => {
                if matches!(self.back(i, 2), Some(t) if t.k == K::P(b'.') && t.end == p.start) {
                    return Some(Called::Other);
                }
                let receiver_self = self.is_word(self.back(i, 2), "self");
                let chained = matches!(self.back(i, 3), Some(t) if t.k == K::P(b'.'));
                Some(if receiver_self && !chained { Called::SelfMethod } else { Called::Other })
            }
            Some(_) if self.colons_before(i) => {
                let longer = i >= 3 && self.colons_before(i - 3);
                Some(match self.word(self.back(i, 3)) {
                    Some("Self") if !longer => Called::SelfType,
                    Some("self") if !longer => Called::SelfModule,
                    Some(_) | None => Called::Other,
                })
            }
            Some(p) if self.is_word(Some(p), "fn") || p.k == K::P(b'$') => None,
            Some(_) | None => Some(Called::Bare),
        }
    }

    // ---- stops --------------------------------------------------------------------------

    /// stops.rs: `.unwrap()` and `.expect(`. Its macros (`panic!`, `unreachable!`, `todo!`,
    /// `unimplemented!`, not after `.`, not `!=`) are sequences (`sequences::SEQS`).
    fn stop(&mut self, i: usize, t: Tok, word_id: u16) {
        let next = self.tok(i + 1);
        let method = self.method(i);
        if (self.after_pipe(i)
            || (self.colons_before(i) && matches!(self.word(self.back(i, 3)), Some("Result" | "Option"))))
            && self.piped_call(i)
        {
            let template = if word_id == W_UNWRAP { Template::StopUnwrap } else { Template::StopExpect };
            self.push(template, t.start, t.end, None);
            return;
        }
        match word_id {
            W_UNWRAP if method && matches!(next, Some(n) if n.k == K::P(b'(')) => {
                if let Some(close) = self.tok(i + 2).filter(|c| c.k == K::P(b')')) {
                    self.push(Template::StopUnwrap, t.start, close.end, None);
                }
            }
            W_EXPECT if method && matches!(next, Some(n) if n.k == K::P(b'(')) => {
                self.push(Template::StopExpect, t.start, t.end, None);
            }
            _ => {}
        }
    }

    /// stops.rs's `is_index`: a `[` after an expression whose contents are not empty, hold no
    /// `;`, and are not an integer literal or a range of them.
    fn index(&mut self, i: usize) {
        let Some(prev) = self.back(i, 1) else { return };
        let after_expression = match prev.k {
            K::Ident => !NOT_BEFORE_INDEX.contains(&self.str_of(prev)),
            K::Raw => self.str_of(prev).get(2..).is_some_and(|name| !NOT_BEFORE_INDEX.contains(&name)),
            K::Int | K::Float => true,
            K::P(b')' | b']' | b'?') => true,
            K::Life | K::Lit | K::Hole | K::Other | K::P(_) => false,
        };
        if !after_expression {
            return;
        }
        let Some(close) = self.closing(i) else { return };
        if close == i + 1 || self.literal_or_range(i + 1, close) {
            return;
        }
        // A semicolon inside a nested block or repeat expression is not a
        // separator of this bracket pair. Visit each immediate child once.
        let mut k = i + 1;
        while k < close {
            if self.toks[k].k == K::P(b';') {
                return;
            }
            k = self.closing(k).unwrap_or(k) + 1;
        }
        let (open, end) = (self.toks[i], self.toks[close]);
        self.push(Template::StopIndex, open.start, end.end, None);
    }

    fn literal_or_range(&self, from: usize, to: usize) -> bool {
        let literal = |a: usize, b: usize| b == a || (b == a + 1 && matches!(self.tok(a), Some(t) if t.k == K::Int));
        let mut k = from;
        // The left endpoint can only be empty or a single integer.
        while k + 1 < to && k <= from + 1 {
            let (a, b) = (self.toks[k], self.toks[k + 1]);
            if a.k == K::P(b'.') && b.k == K::P(b'.') && a.end == b.start {
                let mut rest = k + 2;
                if matches!(self.tok(rest), Some(t) if t.k == K::P(b'=') && t.start == b.end) && rest < to {
                    rest += 1;
                }
                return literal(from, k) && literal(rest, to);
            }
            k += 1;
        }
        to > from && literal(from, to)
    }

    // ---- ambient ------------------------------------------------------------------------

    /// True when token `i` immediately follows `<segment>::` (a path segment, never `use ::`).
    #[inline]
    fn prefixed_by_segment(&self, i: usize) -> bool {
        self.colons_before(i)
            && matches!(
                self.back(i, 3),
                Some(p) if (p.k == K::Ident && self.str_of(p) != "use") || p.k == K::Raw
            )
    }

    /// Whether this import group has a prefix, and whether it includes std or bstd.
    /// Inspect only the segments immediately before this brace. Parent groups
    /// have already resolved their prefixes, even through anonymous subgroups.
    fn import_prefix(&self, open: usize) -> Option<bool> {
        if !self.in_use {
            return None;
        }
        let mut through_std = self.frames.last().and_then(|frame| frame.import_prefix);
        let mut at = open;
        while self.prefixed_by_segment(at) {
            at -= 3;
            let word = self.str_of(self.toks[at]);
            through_std = Some(through_std == Some(true)
                || matches!(word, "std" | "bstd" | "r#std" | "r#bstd" | "k#std" | "k#bstd"));
        }
        through_std
    }

    /// Only the first segment of an entry inherits the enclosing group's prefix.
    fn use_group_root(&self, i: usize) -> Option<bool> {
        if self.in_use && matches!(self.back(i, 1), Some(p) if matches!(p.k, K::P(b'{' | b','))) {
            self.frames.last()?.import_prefix
        } else {
            None
        }
    }

    /// ambient.rs: `std` or `alloc` as a path's first segment, followed by `::` or after the
    /// word `use` or `crate`.
    fn ambient_head(&mut self, i: usize, t: Tok, word_id: u16) {
        let field = self.method(i);
        let segment_before = self.prefixed_by_segment(i) || self.use_group_root(i).is_some();
        if field || segment_before {
            return;
        }
        let path = self.colons_at(i + 1);
        let after_word = self.is_word(self.back(i, 1), "use") || self.is_word(self.back(i, 1), "crate");
        if !path && !after_word {
            return;
        }
        let template = if word_id == W_STD { Template::AmbientStd } else { Template::AmbientAlloc };
        let arg = if path {
            self.tok(i + 3).filter(|s| s.k == K::Ident).map(|s| Arg::Span(Span::new(s.start, s.end)))
        } else {
            None
        };
        self.push(template, t.start, t.end, arg);
    }

    /// ambient.rs's `vec_box` for a collection named through `std::` or `alloc::` (the bare
    /// names wait for the file's imports: a rule of the second kind, not built).
    fn collection(&mut self, i: usize, t: Tok, word_id: u16) {
        let shaped =
            word_id == W_STRING || matches!(self.tok(i + 1), Some(n) if n.k == K::P(b'<')) || self.colons_at(i + 1);
        if !shaped || self.method(i) {
            return;
        }
        let mut head = i;
        // Bounded: each turn moves `head` back by one segment.
        while self.colons_before(head) && self.word(self.back(head, 3)).is_some() {
            head -= 3;
        }
        if head == i {
            return;
        }
        let first = self.toks[head];
        if first.word() == W_STD || first.word() == W_ALLOC {
            self.push(Template::AmbientCollection, first.start, t.end, Some(Arg::Span(Span::new(first.start, first.end))));
        }
    }

    // ---- process statics and sans-IO cores -------------------------------------------------

    /// `thread_local!`, `static mut`, or `static NAME: T` where a word of `T` names interior
    /// state ([`stateful`]): D170 C3's state the process keeps. A static of
    /// [`crate::ALLOWED_STATICS`] in its crate (the scope's `statics` rows, by name) is one of
    /// C3's three and not reported; a `thread_local!` is not when every `static` it declares is
    /// such a row. Text cannot see a stateful type behind a name of the crate's own
    /// (`static X: Table`), so the rule says less, never more.
    fn process_static(&mut self, i: usize, t: Tok, word_id: u16) {
        let next = self.tok(i + 1);
        if word_id == W_THREAD_LOCAL {
            if let Some(bang) = next.filter(|b| {
                b.k == K::P(b'!') && !self.method(i) && !self.thread_local_allowed(i + 2)
            }) {
                self.push(Template::StaticThreadLocal, t.start, bang.end, None);
            }
            return;
        }
        // `static` the word (`'static` is a lifetime token, never this word).
        let named = if self.is_word(next, "mut") { self.word(self.tok(i + 2)) } else { self.word(next) };
        if named.is_some_and(|name| crate::allowed::allows(self.scope.statics, name)) {
            return;
        }
        if let Some(m) = next.filter(|_| self.is_word(next, "mut")) {
            self.push(Template::StaticMut, t.start, m.end, None);
            return;
        }
        if self.word(next).is_none() || !matches!(self.tok(i + 2), Some(c) if c.k == K::P(b':')) {
            return;
        }
        let mut depth = 0usize;
        let mut j = i + 3;
        // Bounded: each turn moves `j` forward, to the item's last token at most.
        while let Some(tok) = self.tok(j) {
            match tok.k {
                K::P(b'<' | b'(' | b'[') => depth += 1,
                K::P(b'>' | b')' | b']') => depth = depth.saturating_sub(1),
                K::P(b'=' | b';') if depth == 0 => return,
                K::Ident if stateful(self.str_of(tok)) => {
                    self.push(Template::StaticState, t.start, tok.end, Some(Arg::Span(Span::new(tok.start, tok.end))));
                    return;
                }
                K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other | K::P(_) => {}
            }
            j += 1;
        }
    }

    /// The `thread_local!` whose bracket is at token `open` declares one `static` or more, and
    /// each is an allowed static of the scope's crate. A body that does not close in this item
    /// is not allowed.
    fn thread_local_allowed(&self, open: usize) -> bool {
        let Some(close) = self.closing(open) else { return false };
        let mut any = false;
        // Bounded: one turn per token of the macro's body.
        for k in open + 1..close {
            if self.is_word(self.tok(k), "static") {
                let name = if self.is_word(self.tok(k + 1), "mut") { self.word(self.tok(k + 2)) } else { self.word(self.tok(k + 1)) };
                match name {
                    Some(name) if crate::allowed::allows(self.scope.statics, name) => any = true,
                    Some(_) | None => return false,
                }
            }
        }
        any
    }

    /// In a sans-IO core, a word of [`SANS_IO_WORDS`]: a path through an IO module of std/bstd
    /// (`std::fs`, `bstd::os`, `fs::` as a path's head, or an entry of a `use` group whose tree is
    /// rooted in `std` or `bstd`, by [`Pass::use_group_root`]: `use core::{fmt, net::IpAddr}` and
    /// `use crate::foo::{os::Target}` are not reported, `fs` in `use std::{fs, io}` is), an IO
    /// type or system-call crate, `File::open` and its kin, a blocking call (`.recv()`, `.join()`,
    /// `.lock()` with no argument, `.wait(`, `block_on(`), the wall clock (`Instant::now`,
    /// `SystemTime::now`), a print macro. A bare head `io::` is not reported in a file that
    /// declares or imports `io` as its own module ([`crate::OwnHeads`], in the scope): there the
    /// name cannot be std's. Pure non-IO FFI representation paths (`os::raw::*`,
    /// `os::unix::ffi::*`, `os::wasi::ffi::*`, `os::windows::ffi::*`) are exempt.
    fn sans_io_word(&mut self, i: usize, t: Tok, word_id: u16, class: u64) {
        let next = self.tok(i + 1);
        let open_next = matches!(next, Some(n) if n.k == K::P(b'('));
        let (template, end) = if class & WC_IO_MODULE != 0 {
            if self.method(i) {
                return;
            }
            let w = self.str_of(t);
            let after_std_or_bstd = self.colons_before(i)
                && matches!(self.back(i, 3), Some(p) if p.word() == W_STD || self.str_of(p) == "bstd");
            // An entry of a `use` group takes the whole tree's head (`use core::{fmt, net::IpAddr}`
            // is `core::net`; `use std::{fs, net::TcpStream}` is `std::fs` and `std::net`;
            // `use crate::foo::{os::Target}` is the crate's own; `use super::std::{os::..}` is std's).
            let reported = match self.use_group_root(i) {
                Some(through_std) => through_std,
                None => {
                    // A bare head is std's only when the file does not make that name its own
                    // (`mod io;`, `use crate::io;`: the scope's `own_heads`, read by `OwnHeads::read`).
                    let own =
                        IO_MODULES.iter().position(|m| *m == w).is_some_and(|at| self.scope.own_heads.0 & (1 << at) != 0);
                    let head = !self.colons_before(i) && self.colons_at(i + 1) && !own;
                    after_std_or_bstd || head
                }
            };
            if !reported {
                return;
            }
            if w == "os" && self.is_pure_os_ffi_path(i) {
                return;
            }
            (Template::SansIoPath, t.end)
        } else if class & WC_IO_TYPE != 0 {
            let crate_path = word_id == W_LIBC || word_id == W_RUSTIX;
            if self.method(i) || (crate_path && !self.colons_at(i + 1)) {
                return;
            }
            (Template::SansIoPath, t.end)
        } else if word_id == W_FILE {
            let call = self.tok(i + 3).filter(|c| self.colons_at(i + 1) && FILE_CALLS.contains(&self.str_of(*c)));
            match call {
                Some(call) => (Template::SansIoPath, call.end),
                None => return,
            }
        } else if matches!(word_id, W_RECV | W_JOIN | W_LOCK) {
            let no_arg = matches!(self.tok(i + 2), Some(c) if c.k == K::P(b')'));
            if !self.method(i) || !open_next || !no_arg {
                return;
            }
            (Template::SansIoBlocking, t.end)
        } else if word_id == W_WAIT {
            if !self.method(i) || !open_next {
                return;
            }
            (Template::SansIoBlocking, t.end)
        } else if word_id == W_BLOCK_ON {
            if !open_next || matches!(self.back(i, 1), Some(p) if p.word() == W_FN) {
                return;
            }
            (Template::SansIoBlocking, t.end)
        } else if matches!(word_id, W_INSTANT | W_SYSTEM_TIME) {
            let now = self.tok(i + 3).filter(|n| self.colons_at(i + 1) && self.str_of(*n) == "now");
            match now {
                Some(now) => (Template::SansIoClock, now.end),
                None => return,
            }
        } else if class & WC_PRINT_MACRO != 0 {
            match next {
                Some(bang) if bang.k == K::P(b'!') && !self.method(i) => (Template::SansIoPrint, bang.end),
                Some(_) | None => return,
            }
        } else {
            return;
        };
        self.push(template, t.start, end, None);
    }

    /// True when token `i` (`os`) starts a pure non-IO FFI representation path:
    /// `os::raw::*` (C primitive type aliases) or `os::{unix,wasi,windows}::ffi::*`
    /// (zero-syscall `OsStrExt` / `OsStringExt` byte-slice conversions).
    fn is_pure_os_ffi_path(&self, i: usize) -> bool {
        if !self.colons_at(i + 1) {
            return false;
        }
        match self.word(self.tok(i + 3)) {
            Some("raw") => true,
            Some("unix" | "wasi" | "windows") => {
                self.colons_at(i + 4) && self.word(self.tok(i + 6)) == Some("ffi")
            }
            Some(_) | None => false,
        }
    }

    // ---- locks (D179) -------------------------------------------------------------------

    /// The `#` at token `i` starts `#[blaze::lock_exception(..)]`: what follows it, to
    /// [`Pass::reason_end`], has its reason. One whose arguments are not `tried` with one of
    /// D179's three shapes and a `why` that says something, each once and nothing else, is
    /// refused naming the attribute; it still covers what follows, so one mistake is one finding.
    fn lock_exception(&mut self, i: usize, t: Tok) -> bool {
        let named = matches!(self.tok(i + 1), Some(b) if b.k == K::P(b'['))
            && self.is_word(self.tok(i + 2), "blaze")
            && self.colons_at(i + 3)
            && self.is_word(self.tok(i + 5), "lock_exception");
        if !named {
            return false;
        }
        let open = i + 6;
        let args = match self.tok(open) {
            Some(p) if p.k == K::P(b'(') => self.closing(open),
            Some(_) | None => None,
        };
        let close = match args {
            Some(close) => close,
            None => i + 5,
        };
        let Some(bracket) = self.tok(close + 1).filter(|b| b.k == K::P(b']')) else {
            // Not an attribute this reads to its end: the whole of it is the finding, and it
            // covers nothing.
            let end = self.tok(close).map_or(t.end, |c| c.end);
            self.push(Template::LockBadReason, t.start, end, None);
            return true;
        };
        if args.is_none() || !self.lock_reason_well_formed(open, close) {
            self.push(Template::LockBadReason, t.start, bracket.end, None);
        }
        if !self.reasoned(t.start) {
            self.lock_until = self.reason_end(close + 2);
        }
        true
    }

    /// The tokens strictly between `open` and `close` are `tried = "<shape>", why = "<text>"`,
    /// in either order, a trailing comma allowed: each key once, `tried` one of
    /// [`LOCK_SHAPES`], `why` a string literal with something in it.
    fn lock_reason_well_formed(&self, open: usize, close: usize) -> bool {
        let (mut tried, mut why) = (false, false);
        let mut j = open + 1;
        // Bounded: each turn moves `j` forward by three or four tokens, to `close` at most.
        while j < close {
            let (Some(key), Some(eq), Some(value)) = (self.word(self.tok(j)), self.tok(j + 1), self.tok(j + 2)) else {
                return false;
            };
            if eq.k != K::P(b'=') || value.k != K::Lit || j + 2 >= close {
                return false;
            }
            let text = self.str_of(value);
            match key {
                "tried" if !tried && LOCK_SHAPES.contains(&text) => tried = true,
                "why" if !why && says_something(text) => why = true,
                _ => return false,
            }
            j += 3;
            if j != close {
                if j > close || !matches!(self.tok(j), Some(c) if c.k == K::P(b',')) {
                    return false;
                }
                j += 1;
            }
        }
        tried && why
    }

    /// The end of what a `lock_exception` whose `]` ends just before token `from` covers: the
    /// first `;` or `,` outside brackets (a statement, a `static` or `const`, a field and its
    /// value), a child item (its hole), the `}` that closes the first brace unless `else`
    /// follows it, or a closing bracket of an enclosing expression; the item's end when none.
    fn reason_end(&self, from: usize) -> u32 {
        let mut j = from;
        // Bounded: each turn moves `j` forward, to the last token at most.
        while let Some(t) = self.tok(j) {
            match t.k {
                K::Hole | K::P(b';' | b',') => return t.end,
                K::P(b'{' | b'(' | b'[') => {
                    let Some(close) = self.closing(j) else { return t.start };
                    j = close;
                    if t.k == K::P(b'{') && !self.is_word(self.tok(j + 1), "else") {
                        return self.tok(j).map_or(t.start, |last| last.end);
                    }
                }
                K::P(b'}' | b')' | b']') => return t.start,
                K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Other | K::P(_) => {}
            }
            j += 1;
        }
        // `run` refused a text longer than `u32::MAX` bytes, so this is its length.
        u32::try_from(self.text.len()).unwrap_or(u32::MAX)
    }

    /// Byte `pos` is in what a `lock_exception` of this item covers.
    fn reasoned(&self, pos: u32) -> bool {
        pos < self.lock_until
    }

    // ---- constant-time ------------------------------------------------------------------

    /// Byte `pos` is inside a `#[blaze::constant_time]` / `#![blaze::constant_time]` region.
    fn in_ct_region(&self, pos: u32) -> bool {
        pos < self.ct_until
    }

    /// Byte `pos` is covered by a valid `#[expect(blaze::constant_time, reason = "..")]`.
    fn in_ct_expect(&self, pos: u32) -> bool {
        pos < self.ct_expect_until
    }

    /// Skips stacked outer attributes `#[...]` starting at token `from`, returning the first
    /// token after them.
    fn skip_outer_attrs(&self, mut from: usize) -> usize {
        // Bounded: each turn consumes at least one `[..]` attribute group.
        while matches!(self.tok(from), Some(h) if h.k == K::P(b'#'))
            && matches!(self.tok(from + 1), Some(b) if b.k == K::P(b'['))
        {
            let Some(close) = self.closing(from + 1) else { break };
            from = close + 1;
        }
        from
    }

    /// The end byte of the innermost `{ ... }` block enclosing the attribute, or the end of the
    /// unit's text when at top level.
    fn enclosing_block_end(&self) -> u32 {
        self.enclosing_brace_end().and_then(|at| self.tok(at))
            .map_or(low_u32(self.text.len()), |close| close.end)
    }

    /// Recognizes `#[blaze::constant_time]`, `#![blaze::constant_time]`, and
    /// `#[expect(blaze::constant_time, reason = "..")]` / `#![expect(..)]`.
    fn constant_time_attr(&mut self, i: usize) -> bool {
        let inner = matches!(self.tok(i + 1), Some(bang) if bang.k == K::P(b'!'));
        let open_bracket = if inner { i + 2 } else { i + 1 };
        if !matches!(self.tok(open_bracket), Some(b) if b.k == K::P(b'[')) {
            return false;
        }
        let head = open_bracket + 1;
        // `#[blaze::constant_time]` / `#![blaze::constant_time]`.
        if self.is_word(self.tok(head), "blaze")
            && self.colons_at(head + 1)
            && self.is_word(self.tok(head + 3), "constant_time")
            && matches!(self.tok(head + 4), Some(c) if c.k == K::P(b']'))
        {
            let after = head + 5;
            let end = if inner {
                self.enclosing_block_end()
            } else {
                self.attr_target_end(after)
            };
            self.ct_until = self.ct_until.max(end);
            return true;
        }
        // `#[expect(blaze::constant_time, reason = "..")]` / `#![expect(..)]`.
        if self.rules.runs(Rule::ConstantTime)
            && self.is_word(self.tok(head), "expect")
            && matches!(self.tok(head + 1), Some(p) if p.k == K::P(b'('))
        {
            let Some(close_paren) = self.closing(head + 1) else { return false };
            if !matches!(self.tok(close_paren + 1), Some(c) if c.k == K::P(b']')) {
                return false;
            }
            if !self.ct_expect_well_formed(head + 1, close_paren) {
                return false;
            }
            let after = close_paren + 2;
            let end = if inner {
                self.enclosing_block_end()
            } else {
                self.attr_target_end(after)
            };
            self.ct_expect_until = self.ct_expect_until.max(end);
            return true;
        }
        false
    }

    /// True iff tokens strictly between `open` (`(`) and `close` (`)`) name `blaze::constant_time`
    /// and include a non-empty `reason = "<text>"` at depth 1.
    fn ct_expect_well_formed(&self, open: usize, close: usize) -> bool {
        let mut has_lint = false;
        let mut j = open + 1;
        // Consume whole comma-separated paths, then a single final reason.
        // A suffix of another tool's path cannot grant this exemption.
        while j < close {
            let Some(word) = self.word(self.tok(j)) else { return false };
            if word == "reason" && matches!(self.tok(j + 1), Some(eq) if eq.k == K::P(b'=')) {
                return has_lint
                    && matches!(self.tok(j + 2), Some(lit) if lit.k == K::Lit && says_something(self.str_of(lit)))
                    && (j + 3 == close || (j + 4 == close && self.toks[j + 3].k == K::P(b',')));
            }
            let Some(last) = self.path_end(j) else { return false };
            has_lint |= word == "blaze" && last == j + 3 && self.is_word(self.tok(last), "constant_time");
            if last + 1 >= close || self.toks[last + 1].k != K::P(b',') {
                return false;
            }
            j = last + 2;
        }
        false
    }

    /// In a constant-time scope, flags `/` (`/=`) and `%` (`%=`) as variable-latency timing
    /// hazards unless suppressed by `#[expect(blaze::constant_time, reason = "..")]`.
    fn constant_time_div(&mut self, i: usize, t: Tok) {
        if self.in_use || self.in_ct_expect(t.start) {
            return;
        }
        let end = match self.tok(i + 1) {
            Some(next) if next.k == K::P(b'=') && next.start == t.end => next.end,
            Some(_) | None => t.end,
        };
        self.push(Template::ConstantTimeDiv, t.start, end, None);
    }

    /// A word of [`LOCK_TYPES`]: `Type::ctor` (a turbofish between allowed, `Lock::<T>::new`)
    /// naming one of D179's constructors, called or named as a function, outside a `use`. With
    /// no reason over it, here or on an ancestor item ([`crate::Scope::lock_reason`]), it is
    /// one finding over the path. `Self::new` inside the type's own impl is not seen (the rule
    /// says less, never more).
    fn lock_ctor(&mut self, i: usize, t: Tok, w: &str) using alloc: Alloc<'_> {
        if self.in_use || self.method(i) || (self.colons_before(i) && !self.lock_path_head(i)) || !self.colons_at(i + 1) {
            return;
        }
        let mut at = i + 3;
        if matches!(self.tok(at), Some(lt) if lt.k == K::P(b'<')) {
            let Some(gt) = self.closing_angle(at, self.toks.len()) else { return };
            if !self.colons_at(gt + 1) {
                return;
            }
            at = gt + 3;
        }
        let Some(ctor) = self.tok(at).filter(|c| c.k == K::Ident) else { return };
        let name = self.str_of(ctor);
        let constructs = match w {
            "Lock" => matches!(name, "new" | "unrecorded" | "probed"),
            "ReadLock" => matches!(name, "new" | "unrecorded"),
            "RwLock" | "RankedLock" => name == "new",
            "SharedMap" => name == "new_in",
            _ => false,
        };
        if !constructs || self.scope.lock_reason || self.reasoned(t.start) {
            return;
        }
        // The lock's name, when its first argument is a plain string literal (lock-policy.md):
        // the text between its quotes, which the message says in place of the path.
        let name = match (self.tok(at + 1), self.tok(at + 2), self.tok(at + 3)) {
            (Some(open), Some(lit), Some(after))
                if open.k == K::P(b'(')
                    && lit.k == K::Lit
                    && matches!(after.k, K::P(b',' | b')'))
                    && self.str_of(lit).len() >= 2
                    && self.str_of(lit).starts_with('"')
                    && self.str_of(lit).ends_with('"') =>
            {
                Some(Arg::Span(Span::new(lit.start + 1, lit.end - 1)))
            }
            (Some(_), Some(_), Some(_)) | (None, _, _) | (_, None, _) | (_, _, None) => None,
        };
        self.push(Template::LockNoReason, t.start, ctor.end, name);
    }

    /// The `::` before token `i` follows a path whose words are lowercase modules
    /// (`bstd::sync::Lock`, `blaze_core::lock::Lock`): the type is still the path's last type.
    /// A type's associated item (`Outer::Lock::new`) is not this.
    fn lock_path_head(&self, i: usize) -> bool {
        self.word(self.back(i, 3)).is_some_and(|m| m.bytes().next().is_some_and(|b| b.is_ascii_lowercase() || b == b'_'))
    }

    // ---- unsafe -------------------------------------------------------------------------

    /// An `unsafe` block or impl with no `// SAFETY:` comment on its line or above it (the
    /// clones walk: comment lines and a statement's unended lines are passed over).
    fn unsafe_word(&mut self, i: usize, t: Tok) {
        let next = self.tok(i + 1);
        let opens = matches!(next, Some(n) if n.k == K::P(b'{') || n.word() == W_IMPL);
        if !opens {
            return;
        }
        let context = self.line_context(t.start);
        if !context.safety_after && (context.safety_above.dist == 0 || context.safety_above.mark != Mark::Safety) {
            self.push(Template::UnsafeNoComment, t.start, t.end, None);
        }
    }

    /// `unsafe {`, `unsafe fn`, `unsafe impl`, `unsafe trait`, `unsafe extern`, and
    /// `#[unsafe(..)]` / `#![unsafe(..)]` when the crate does not carry a valid
    /// `#![blaze::trust(unsafe, reason = "..")]` grant.
    fn workspace_unsafe_word(&mut self, i: usize, t: Tok) {
        let next = self.tok(i + 1);
        let is_item_or_block = match next {
            Some(n) if n.k == K::P(b'{') => true,
            Some(n) if n.k == K::Ident => matches!(n.word(), W_FN | W_IMPL | W_TRAIT | W_EXTERN),
            Some(_) | None => false,
        };
        let is_attr = matches!(next, Some(n) if n.k == K::P(b'('))
            && matches!(self.back(i, 1), Some(b) if b.k == K::P(b'['))
            && (matches!(self.back(i, 2), Some(p) if p.k == K::P(b'#'))
                || (matches!(self.back(i, 2), Some(b) if b.k == K::P(b'!'))
                    && matches!(self.back(i, 3), Some(p) if p.k == K::P(b'#'))));
        if is_item_or_block || is_attr {
            self.push(Template::WorkspaceUnsafe, t.start, t.end, None);
        }
    }

    /// Stage-3 compiler-enforced `unsafe-disallowed` rule (`UnsafePolicy::ForbidNonBlessed`):
    /// flags `unsafe {`, `unsafe fn`, `unsafe impl`, `unsafe trait`, `unsafe extern`, and
    /// `#[unsafe(...)]` / `#![unsafe(...)]` regardless of `scope.trust_unsafe`.
    fn unsafe_disallowed_word(&mut self, i: usize, t: Tok) {
        let next = self.tok(i + 1);
        let is_item_or_block = match next {
            Some(n) if n.k == K::P(b'{') => true,
            Some(n) if n.k == K::Ident => matches!(n.word(), W_FN | W_IMPL | W_TRAIT | W_EXTERN),
            Some(_) | None => false,
        };
        let is_attr = matches!(next, Some(n) if n.k == K::P(b'('))
            && matches!(self.back(i, 1), Some(b) if b.k == K::P(b'['))
            && (matches!(self.back(i, 2), Some(p) if p.k == K::P(b'#'))
                || (matches!(self.back(i, 2), Some(b) if b.k == K::P(b'!'))
                    && matches!(self.back(i, 3), Some(p) if p.k == K::P(b'#'))));
        if is_item_or_block || is_attr {
            self.push(Template::UnsafeDisallowed, t.start, t.end, None);
        }
    }

    /// Stage-3 compiler-enforced `unsafe-disallowed` rule on bare `extern {` or `extern "<abi>" {`
    /// blocks (skipping `unsafe extern`, which [`Self::unsafe_disallowed_word`] already flagged).
    fn unsafe_disallowed_extern(&mut self, i: usize, t: Tok) {
        if matches!(self.back(i, 1), Some(b) if b.k == K::Ident && b.word() == W_UNSAFE) {
            return;
        }
        let next = self.tok(i + 1);
        let is_block = match next {
            Some(n) if n.k == K::P(b'{') => true,
            Some(n) if n.k == K::Lit => matches!(self.tok(i + 2), Some(b) if b.k == K::P(b'{')),
            Some(_) | None => false,
        };
        if is_block {
            self.push(Template::UnsafeDisallowed, t.start, t.end, None);
        }
    }

    // ---- unproven-unsafe ----------------------------------------------------------------

    /// Byte `pos` is covered by a local `#[blaze::proof(..)]` or `#[blaze::trust(unsafe, reason = "..")]`.
    fn in_proof_region(&self, pos: u32) -> bool {
        pos < self.proof_until
    }

    /// Byte `pos` is covered by a local `#[blaze::trust(unsafe, reason = "..")]` boundary.
    fn in_trust_region(&self, pos: u32) -> bool {
        pos < self.trust_until
    }

    /// True iff the innermost enclosing function carries a `requires`/`ensures` or `where`
    /// refinement contract on its signature.
    fn enclosing_fn_has_contract(&self) -> bool {
        self.bodies.last().is_some_and(|&idx| self.fns[crate::index(idx)].has_contract)
    }

    /// Recognizes local outer `#[blaze::proof(<non-empty>)]` and
    /// `#[blaze::trust(unsafe, reason = "<non-empty>")]` attributes that satisfy
    /// [`Rule::UnprovenUnsafe`] for the block, statement, or item they annotate.
    ///
    /// Crate-wide `#![blaze::trust(unsafe, reason = "..")]` (inner attribute with `!`) is
    /// intentionally ignored here: it grants crate-level `WorkspaceUnsafe` permission only,
    /// while each `unsafe` block must still be machine-proved or locally marked as a trust
    /// boundary.
    fn unsafe_proven_attr(&mut self, i: usize) -> bool {
        if !matches!(self.tok(i + 1), Some(b) if b.k == K::P(b'['))
            || !self.is_word(self.tok(i + 2), "blaze")
            || !self.colons_at(i + 3)
        {
            return false;
        }
        let Some(name_tok) = self.tok(i + 5) else { return false };
        if name_tok.k != K::Ident {
            return false;
        }
        let open = i + 6;
        if !matches!(self.tok(open), Some(p) if p.k == K::P(b'(')) {
            return false;
        }
        let Some(close_paren) = self.closing(open) else { return false };
        if !matches!(self.tok(close_paren + 1), Some(b) if b.k == K::P(b']')) {
            return false;
        }
        let (valid, is_trust) = match self.str_of(name_tok) {
            "proof" => (close_paren > open + 1 && self.predicate_starts_at(open + 1), false),
            "trust" => (self.trust_unsafe_well_formed(open, close_paren), true),
            _ => return false,
        };
        if valid {
            let end = self.attr_target_end(close_paren + 2);
            self.proof_until = self.proof_until.max(end);
            if is_trust {
                self.trust_until = self.trust_until.max(end);
            }
        }
        true
    }

    /// True iff tokens strictly between `open` (`(`) and `close` (`)`) are `unsafe` and
    /// `reason = "<non-empty>"` in either order (optional trailing comma, nothing else).
    fn trust_unsafe_well_formed(&self, open: usize, close: usize) -> bool {
        let mut has_unsafe = false;
        let mut has_reason = false;
        let mut j = open + 1;
        // Bounded: each turn advances `j` by at least one token up to `close`.
        while j < close {
            let Some(tok) = self.tok(j) else { return false };
            if tok.k != K::Ident {
                return false;
            }
            match self.str_of(tok) {
                "unsafe" if !has_unsafe => {
                    has_unsafe = true;
                    j += 1;
                }
                "reason" if !has_reason => {
                    let (Some(eq), Some(val)) = (self.tok(j + 1), self.tok(j + 2)) else {
                        return false;
                    };
                    if j + 2 >= close || eq.k != K::P(b'=') || val.k != K::Lit || !says_something(self.str_of(val)) {
                        return false;
                    }
                    has_reason = true;
                    j += 3;
                }
                _ => return false,
            }
            if j != close {
                if j > close || !matches!(self.tok(j), Some(c) if c.k == K::P(b',')) {
                    return false;
                }
                j += 1;
            }
        }
        has_unsafe && has_reason
    }

    /// The end byte of the block, statement, or item covered by an outer attribute whose `]` ends
    /// just before token `after_attr`.
    fn attr_target_end(&mut self, after_attr: usize) -> u32 {
        // Only top-level attribute heads reach this helper, in token order.
        if let Some((target, end)) = self.attr_cache {
            if after_attr <= target {
                return end;
            }
        }
        let target = self.skip_outer_attrs(after_attr);
        let end = self.target_end(target);
        self.attr_cache = Some((target, end));
        end
    }

    fn target_end(&self, target: usize) -> u32 {
        let eof = u32::try_from(self.text.len()).unwrap_or(u32::MAX);
        if matches!(self.word(self.tok(target)), Some("let" | "return")) {
            let mut j = target + 1;
            // Nested annotated statements have their own walk. Jump over their groups.
            while let Some(tok) = self.tok(j) {
                match tok.k {
                    K::P(b'{' | b'(' | b'[') => {
                        let Some(close) = self.closing(j) else { return tok.start };
                        j = close;
                    }
                    K::P(b'}' | b')' | b']') => return tok.start,
                    K::P(b';') => return tok.end,
                    K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other | K::P(_) => {}
                }
                j += 1;
            }
            return eof;
        }
        let item_end = self.fn_after_qualifiers(target).and_then(|f| self.fn_body_or_semi(f))
            .or_else(|| self.impl_after_qualifiers(target).and_then(|i| self.impl_body_or_semi(i)));
        if let Some(end_tok) = item_end {
            return match self.tok(end_tok) {
                Some(tok) if tok.k == K::P(b';') => tok.end,
                Some(_) => self.closing(end_tok).and_then(|c| self.tok(c)).map_or(eof, |c| c.end),
                None => eof,
            };
        }
        self.reason_end(target)
    }

    /// If token `from` starts an `impl` item (possibly preceded by `default` / `unsafe`), returns
    /// the token index of `impl`.
    fn impl_after_qualifiers(&self, from: usize) -> Option<usize> {
        let mut j = from;
        let mut steps = 0usize;
        // Bounded: at most 4 qualifier tokens before `impl`.
        while steps < 4 {
            steps += 1;
            let tok = self.tok(j)?;
            if tok.k != K::Ident {
                return None;
            }
            match self.str_of(tok) {
                "impl" => return Some(j),
                "default" | "unsafe" => j += 1,
                _ => return None,
            }
        }
        None
    }

    /// The `{` opening the body (or `;`) of the `impl` item at `impl_at`, passing over
    /// `where const { ... }` and nested delimiters.
    fn impl_body_or_semi(&self, impl_at: usize) -> Option<usize> {
        let mut j = impl_at + 1;
        let mut depth = 0usize;
        // Bounded: each turn advances `j` by one token.
        while let Some(tok) = self.tok(j) {
            match tok.k {
                K::P(b';') if depth == 0 => return Some(j),
                K::P(b'{') if depth == 0 => {
                    if self.signature_group(j) {
                        depth += 1;
                    } else {
                        return Some(j);
                    }
                }
                K::P(b'(' | b'[' | b'{') => depth += 1,
                K::P(b')' | b']' | b'}') => depth = depth.checked_sub(1)?,
                K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other | K::P(_) => {}
            }
            j += 1;
        }
        None
    }

    /// If `from` starts a function item, skip visibility, modifiers and ABI to find `fn`.
    fn fn_after_qualifiers(&self, from: usize) -> Option<usize> {
        let mut j = from;
        let mut steps = 0usize;
        // Bounded: at most 12 qualifier tokens before `fn`.
        while steps < 12 {
            steps += 1;
            let tok = self.tok(j)?;
            if tok.k != K::Ident {
                return None;
            }
            match self.str_of(tok) {
                "fn" => return Some(j),
                "pub" => {
                    j += 1;
                    if matches!(self.tok(j), Some(p) if p.k == K::P(b'(')) {
                        j = self.closing(j)? + 1;
                    }
                }
                word if is_fn_modifier(word) => j += 1,
                "extern" => {
                    j += 1;
                    if matches!(self.tok(j), Some(lit) if lit.k == K::Lit) {
                        j += 1;
                    }
                }
                _ => return None,
            }
        }
        None
    }

    /// Returns `(open_paren, close_paren)` of the parameter list `(...)` of the `fn` at `fn_at`.
    fn fn_param_parens(&self, fn_at: usize) -> Option<(usize, usize)> {
        let mut j = fn_at + 1;
        if matches!(self.tok(j), Some(tok) if matches!(tok.k, K::Ident | K::Raw)) {
            j += 1;
        }
        if matches!(self.tok(j), Some(tok) if tok.k == K::P(b'<')) {
            j = crate::rules::scope_track::matching_angle_close(&self.token_view(), j)? + 1;
        }
        if !matches!(self.tok(j), Some(tok) if tok.k == K::P(b'(')) {
            return None;
        }
        Some((j, self.closing(j)?))
    }

    /// The body or declaration terminator, skipping grouped capabilities,
    /// const predicates and comparison operators in contract clauses.
    fn fn_body_or_semi(&self, fn_at: usize) -> Option<usize> {
        let (_, right) = self.fn_param_parens(fn_at)?;
        self.fn_tail_end(right + 1)
    }

    fn fn_tail_end(&self, from: usize) -> Option<usize> {
        crate::rules::item_terminator(&self.token_view(), from, true)
    }

    /// A contextual clause word must follow a complete type or parameter list.
    /// A path segment, pointer target or trait name is not a clause.
    fn after_signature_type(&self, at: usize) -> bool {
        let Some(prev) = self.back(at, 1) else { return false };
        match prev.k {
            K::Ident => !matches!(self.str_of(prev), "impl" | "dyn" | "mut" | "const" | "as" | "where" | "ensures"),
            K::Raw | K::P(b')' | b']' | b'}' | b'!') => true,
            K::P(b'>') => !self.arrow(at - 1),
            K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other | K::P(_) => false,
        }
    }

    fn predicate_starts_at(&self, at: usize) -> bool {
        let Some(first) = self.tok(at) else { return false };
        match first.k {
            K::P(b'(') => self.closing(at).is_some_and(|end| end > at + 1),
            K::P(b',' | b';' | b')' | b']' | b'}' | b':' | b'>' | b'=' | b'+') => false,
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) => true,
            K::Hole | K::Other => false,
        }
    }

    /// True iff any parameter inside `(open_paren + 1)..close_paren` carries an inline
    /// refinement (`x: T where <pred>` or `x: T is ...`), ignoring parameter names like `is`.
    fn fn_params_have_refinement(&self, open_paren: usize, close_paren: usize) -> bool {
        let mut j = open_paren + 1;
        let mut depth = 0usize;
        let mut in_type = false;
        // Bounded: each turn advances `j` by one token up to `close_paren`.
        while j < close_paren {
            let Some(tok) = self.tok(j) else { break };
            match tok.k {
                K::P(b'(' | b'[' | b'{') => {
                    let Some(end) = self.closing(j) else { return false };
                    j = end;
                }
                K::P(b'<') => depth += 1,
                K::P(b'>') if !self.arrow(j) => depth = depth.saturating_sub(1),
                K::P(b':') if depth == 0 && !self.colons_at(j) && !self.colons_before(j + 1) => in_type = true,
                K::P(b',') if depth == 0 => in_type = false,
                K::Ident if depth == 0 && in_type && matches!(self.str_of(tok), "where" | "is")
                    && self.after_signature_type(j) && self.predicate_starts_at(j + 1) => {
                    return true;
                }
                K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other | K::P(_) => {}
            }
            j += 1;
        }
        false
    }

    /// True iff the `fn` at token `fn_at` carries a `requires`/`ensures` clause, inline parameter
    /// refinement, or a `where` refinement contract (`where const { .. }`, `where i < len`, etc.)
    /// — never plain Rust trait or lifetime bounds (`where T: Copy`, `where 'a: 'b`).
    fn fn_has_contract(&self, fn_at: usize) -> bool {
        self.fn_has_contract_inner(fn_at, true)
    }

    /// True iff an `unsafe fn` at token `fn_at` carries a caller-facing safety precondition
    /// (`requires(...)`, inline parameter `where`/`is` refinement, or `where` refinement contract).
    fn fn_has_requires_contract(&self, fn_at: usize) -> bool {
        self.fn_has_contract_inner(fn_at, false)
    }

    fn fn_has_contract_inner(&self, fn_at: usize, accept_ensures: bool) -> bool {
        let Some((open_paren, close_paren)) = self.fn_param_parens(fn_at) else { return false };
        if self.fn_params_have_refinement(open_paren, close_paren) {
            return true;
        }
        let mut j = close_paren + 1;
        let mut depth = 0usize;
        let mut where_start = None;
        let mut body_open = None;
        // Bounded: each turn advances `j` by one token to the function body `{` or `;`.
        while let Some(tok) = self.tok(j) {
            match tok.k {
                K::P(b';') if depth == 0 => {
                    body_open = Some(j);
                    break;
                }
                K::P(b'{') if depth == 0 => {
                    if where_start.is_some() && self.is_word(self.back(j, 1), "const") {
                        return self.closing(j).is_some_and(|end| end > j + 1);
                    }
                    if self.signature_group(j) {
                        let Some(close) = self.closing(j) else { return false };
                        j = close + 1;
                        continue;
                    }
                    body_open = Some(j);
                    break;
                }
                K::P(b'(' | b'[' | b'{') => depth += 1,
                K::P(b')' | b']' | b'}') => {
                    let Some(next_depth) = depth.checked_sub(1) else { return false };
                    depth = next_depth;
                }
                K::Ident if depth == 0 => match self.str_of(tok) {
                    "requires" | "ensures" if self.after_signature_type(j)
                        && !matches!(self.tok(j + 1), Some(t) if t.k == K::P(b'{'))
                        && self.predicate_starts_at(j + 1) => {
                        if accept_ensures || self.str_of(tok) == "requires" {
                            return true;
                        }
                        // The postcondition expression may itself call a function named requires.
                        body_open = Some(j);
                        break;
                    }
                    "where" => where_start = Some(j + 1),
                    _ => {}
                },
                K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other | K::P(_) => {}
            }
            j += 1;
        }
        match (where_start, body_open) {
            (Some(ws), Some(end)) => self.where_has_refinement(ws, end),
            (None, _) | (Some(_), None) => false,
        }
    }

    /// True iff any comma-separated predicate in `where` tokens `from..to` is a refinement
    /// contract (no top-level single `:` distinguishing a standard `Ty: Bound` / `'a: 'b` item).
    fn where_has_refinement(&self, from: usize, to: usize) -> bool {
        let mut j = from;
        // Bounded: each turn advances `j` past one top-level comma-separated predicate.
        while j < to {
            let seg_start = j;
            let mut paren_depth = 0usize;
            let mut angle_depth = 0usize;
            let mut seen_colon = false;
            while j < to {
                let Some(tok) = self.tok(j) else { break };
                match tok.k {
                    K::P(b'(' | b'[' | b'{') => paren_depth += 1,
                    K::P(b')' | b']' | b'}') => paren_depth = paren_depth.saturating_sub(1),
                    K::P(b':') if paren_depth == 0 && angle_depth == 0 => {
                        if self.colons_at(j) {
                            j += 2;
                            continue;
                        }
                        seen_colon = true;
                    }
                    // A comparison before any single colon is itself a refinement.
                    // Counting '<' as an opener also covers nested type arguments
                    // without scanning to the matching '>' at every depth.
                    K::P(b'<') if paren_depth == 0 => angle_depth += 1,
                    K::P(b'>') if paren_depth == 0 && angle_depth > 0 && !self.arrow(j) => {
                        angle_depth -= 1;
                    }
                    K::P(b',') if paren_depth == 0 && angle_depth == 0 => break,
                    K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other | K::P(_) => {}
                }
                j += 1;
            }
            if seg_start < j && !seen_colon {
                return true;
            }
            if j < to {
                j += 1;
            }
        }
        false
    }

    /// An `unsafe { ... }` block, `unsafe fn` declaration, or `unsafe impl` item with no
    /// machine-checked proof obligation:
    /// - `unsafe { ... }`: needs `#[blaze::proof(..)]`, enclosing refinement contract, or local
    ///   `#[blaze::trust(unsafe, reason = "..")]`.
    /// - `unsafe fn <name>` (including `unsafe extern ["ABI"] fn <name>`, never `unsafe fn(...)`
    ///   function pointer types): needs a `requires(..)` / parameter / `where` safety contract or
    ///   local `#[blaze::trust(unsafe, reason = "..")]`.
    /// - `unsafe impl`: needs `#[blaze::proof(..)]` or local `#[blaze::trust(unsafe, reason = "..")]`.
    fn unproven_unsafe_word(&mut self, i: usize, t: Tok) {
        let Some(next) = self.tok(i + 1) else { return };
        if next.k == K::P(b'{') {
            if self.scope.unsafe_proven
                || self.in_proof_region(t.start)
                || self.enclosing_fn_has_contract()
            {
                return;
            }
            self.push(Template::UnprovenUnsafe, t.start, t.end, None);
            return;
        }
        if next.k != K::Ident {
            return;
        }
        // `unsafe fn <name>` or `unsafe extern ["ABI"] fn <name>`.
        let fn_at = if next.word() == W_FN {
            Some(i + 1)
        } else if next.word() == W_EXTERN {
            match self.tok(i + 2) {
                Some(n2) if n2.k == K::Ident && n2.word() == W_FN => Some(i + 2),
                Some(n2) if n2.k == K::Lit => match self.tok(i + 3) {
                    Some(n3) if n3.k == K::Ident && n3.word() == W_FN => Some(i + 3),
                    Some(_) | None => None,
                },
                Some(_) | None => None,
            }
        } else {
            None
        };
        if let Some(fn_at) = fn_at {
            // Skip `unsafe fn(...)` function pointer types (only declarations carry a name).
            if !matches!(self.tok(fn_at + 1), Some(name) if matches!(name.k, K::Ident | K::Raw)) {
                return;
            }
            if self.scope.marks.has(crate::rules::INHERITED_LOCAL_TRUST)
                || self.in_trust_region(t.start)
                || self.fn_has_requires_contract(fn_at)
            {
                return;
            }
            self.push(Template::UnprovenUnsafe, t.start, t.end, Some(Arg::Int(1)));
            return;
        }
        // `unsafe impl ...`.
        if next.word() == W_IMPL {
            if self.scope.unsafe_proven || self.in_proof_region(t.start) {
                return;
            }
            self.push(Template::UnprovenUnsafe, t.start, t.end, Some(Arg::Int(2)));
        }
    }

    /// `Ordering::SeqCst` without a `// seqcst: <why>` comment on its line or above it.
    fn seqcst_word(&mut self, i: usize, t: Tok) {
        if self.in_use || self.method(i) || !self.colons_at(i + 1) {
            return;
        }
        let Some(variant) = self.tok(i + 3) else { return };
        if variant.k != K::Ident || variant.word() != W_SEQCST {
            return;
        }
        let context = self.line_context(t.start);
        if !context.seqcst_after && (context.seqcst_above.dist == 0 || context.seqcst_above.mark != Mark::SeqCst) {
            self.push(Template::SeqCstUnexplained, t.start, variant.end, None);
        }
    }

    // ---- the sequences ------------------------------------------------------------------

    /// The symbol of token `i` for the matcher, and how many tokens it takes: `::`, `..` and
    /// `!=` are one symbol of two adjacent tokens.
    #[inline(always)]
    fn symbol(&self, i: usize, t: Tok) -> (u8, usize) {
        let joined = |c: u8| matches!(self.tok(i + 1), Some(n) if n.k == K::P(c) && n.start == t.end);
        match t.k {
            K::Ident => {
                let w = t.word();
                if usize::from(w) < SEQ_WORD_COUNT {
                    (w.to_le_bytes()[0], 1)
                } else {
                    (OTHER, 1)
                }
            }
            K::P(b':') if joined(b':') => (SEP, 2),
            K::P(b'.') if joined(b'.') => (DOTDOT, 2),
            K::P(b'!') if joined(b'=') => (NE, 2),
            K::P(b'.') => (DOT, 1),
            K::P(b'(') => (OPEN, 1),
            K::P(b')') => (CLOSE, 1),
            K::P(b'!') => (BANG, 1),
            K::P(b'{') => (BRACE, 1),
            K::P(b'|') if !joined(b'>') => (BAR, 1),
            K::P(b'<') => (LT, 1),
            // A hole is here too: no sequence matches across a child item.
            K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => (OTHER, 1),
        }
    }

    /// Emits every sequence ending at `state` (at last token index `last`) from the L1-resident
    /// `bstd::automaton::TokenDfa` (`SEQ_DFA`), preserving `std-table` overlap suppression
    /// (`collections::HashMap` suppresses a following `HashMap::new(` starting at `last`).
    #[inline]
    fn fire_seq_matches<const WAVE1: bool>(
        &mut self,
        state: u16,
        last: usize,
        quoted_until: usize,
        std_table_at: &mut usize,
        wave1: &mut crate::wave1::Stream<'_, '_>,
    ) {
        SEQ_DFA.for_each_match(state, |seq| {
            let row = usize::from(seq);
            if WAVE1 {
                wave1.sequence(crate::sequences::WAVE1_SEQUENCE_MASK[row], last);
            }
            let first = last + 1 - usize::from(SEQ_TOK_LEN[row]);
            let template = SEQS[row].template;
            if template.rule() == Rule::Stops && !self.tok(first).is_some_and(|t| t.stop_site(first, quoted_until)) {
                return;
            }
            let covered = first == *std_table_at
                && matches!(template, Template::ReadHashSeed | Template::HasherDefault);
            if !covered && self.on_sequence(row, first, last) && template == Template::HasherStd {
                *std_table_at = last;
            }
        });
    }

    /// Probe the existing call rows without changing the streaming DFA. For
    /// `x |> to_vec`, the `>` takes the place of the method dot. For bare
    /// `x |> Box::new`, supply only the missing call opener. Both cuts discard
    /// that synthetic opener, even at EOF.
    fn pipe_sequence(&mut self, i: usize, t: Tok, state: u16) {
        let method = self.after_pipe(i);
        if !method && (state == 0 || self.tok(i + 1).is_some_and(|n| n.k == K::P(b'('))) {
            return;
        }
        let prefix = if method {
            let [symbol, _] = t.word().to_le_bytes();
            SEQ_DFA.step(SEQ_DFA.root_of_sym(DOT), symbol)
        } else {
            state
        };
        if prefix == 0 {
            return;
        }
        let call = SEQ_DFA.step(prefix, OPEN);
        if call == 0 || !SEQ_DFA.has_match(call) {
            return;
        }
        SEQ_DFA.for_each_match(call, |id| {
            let row = usize::from(id);
            let Some(seq) = SEQS.get(row) else { return };
            if !matches!((method, seq.template, seq.cut),
                (true, Template::HeapMethod, Cut::Inner)
                | (false, Template::HeapConstructor | Template::BlockingOnPool, Cut::DropLast))
                || !self.piped_call(i)
            {
                return;
            }
            let Some(&len) = SEQ_TOK_LEN.get(row) else { return };
            if let Some(first) = (i + 2).checked_sub(usize::from(len)) {
                self.on_sequence(row, first, i + 1);
            }
        });
    }

    /// Local imports are in scope even before their declaration. Skip nested groups by
    /// delimiter index so each token belongs to a single scope, regardless of nesting.
    fn enter_import_scope(&mut self, mut i: usize, end: usize, module: bool) {
        // Whole files see direct imports here, including ones after a function.
        // Outlined imports become holes and arrive through ModuleBindings instead.
        let read_digest = matches!(self.innermost(), Block::File | Block::Module)
            && (module || !self.scope.has_digest_context)
            && (self.has_holes || self.rules.runs(Rule::LossyIoInDigest));
        // An inline module without imports still resets the parent's bindings.
        if self.saw & SAW_USE == 0 && !read_digest {
            if module {
                self.cap_types = 0;
            }
            return;
        }
        let mut imports = ScopeImports::default();
        while i < end {
            let t = self.toks[i];
            // An unterminated group owns the remainder of the input. Each
            // successive unclosed brace must not rescan the entire suffix.
            if matches!(t.k, K::P(b'(' | b'[' | b'{')) && self.closing(i).is_none() {
                break;
            }
            if t.k == K::P(b'#') && self.tok(i + 1).is_some_and(|open| open.k == K::P(b'[')) {
                if let Some(close) = self.closing(i + 1) {
                    if self.test_attribute(i + 2, close, false).is_some() {
                        let stop = self.item_end(close + 1);
                        while i < end && self.toks[i].start < stop {
                            i = self.closing(i).unwrap_or(i) + 1;
                        }
                        continue;
                    }
                }
            }
            if t.word() == W_USE && !t.in_attr() && !t.after_dot() && !t.after_colons()
                && !self.tok(i + 1).is_some_and(|next| next.k == K::P(b'<'))
            {
                imports.read_use(&self.text[crate::index(t.end)..]);
            } else if read_digest && t.word() == W_EXTERN && !t.in_attr()
                && self.tok(i + 1).is_some_and(|next| next.word() == W_CRATE)
            {
                imports.read_extern(&self.text[crate::index(t.end)..]);
            }
            i = self.closing(i).unwrap_or(i) + 1;
        }
        self.cap_types = imports.resolve(self.cap_types, module);
        if read_digest {
            self.scope.has_digest_context = imports.digest_context(self.scope.has_digest_context, module);
        }
    }

    fn capability_constructor(&self, first: usize) -> bool {
        let head = crate::rules::scope_track::path_start(&self.token_view(), first);
        let Some(root_tok) = self.tok(head) else { return false };
        let root = self.str_of(root_tok);
        if head != first {
            return matches!(root, "blaze_own" | "bstd" | "blaze_hash")
                || (root == "cap" && first == head + 3
                    && cap_exports(self.cap_types) & parse_collection_bit(self.str_of(self.toks[first])) != 0);
        }
        !self.colons_before(first) && self.cap_types & parse_collection_bit(root) != 0
    }

    /// Sequence `row` matched from token `first` to token `last`: its guard read, its finding
    /// pushed when its rule runs. Whether it was pushed.
    fn on_sequence(&mut self, row: usize, first: usize, last: usize) -> bool {
        let seq = &SEQS[row];
        if !self.rules.runs(seq.template.rule()) {
            return false;
        }
        if matches!(seq.template.rule(), Rule::AmbientHeap | Rule::BlockingOnPool)
            && self.tok(first).is_some_and(|t| t.in_comptime() || t.in_attr())
        {
            return false;
        }
        if seq.template == Template::RawSync
            && self.is_word(self.tok(first), "sync")
            && self.colons_before(first)
            && self.is_word(self.back(first, 3), "bstd")
            && matches!(self.word(self.tok(last)), Some("RwLock" | "Barrier"))
        {
            return false;
        }
        self.cost.add(seq.template.rule());
        let pass = match seq.guard {
            Guard::None => true,
            Guard::GlobalHeap => !self.capability_constructor(first),
            Guard::NotMethod => !self.method(first) && !self.is_word(self.back(first, 1), "fn"),
            Guard::Unbounded => self.unbounded(last),
        };
        if !pass {
            return false;
        }
        let (from, to) = match seq.cut {
            Cut::Whole => (first, last),
            Cut::DropLast => (first, last - 1),
            Cut::DropFirst => (first + 1, last),
            Cut::Inner => (first + 1, last - 1),
            Cut::DropTurbo => (first, last - 3),
        };
        let (a, b) = (self.toks[from], self.toks[to]);
        let arg = match seq.arg {
            ArgOf::None => None,
            ArgOf::Row => Some(Arg::Int(low_u32(row))),
            ArgOf::FirstToken => {
                let head = self.toks[first];
                Some(Arg::Span(Span::new(head.start, head.end)))
            }
        };
        let plan = if seq.template == Template::UndoneDbg { self.dbg_fix(first) } else { Plan::None };
        self.push_cand(Cand { template: seq.template, range: Span::new(a.start, b.end), arg, plan });
        true
    }

    /// `loop {` with its `{` at `brace`: whether nothing between the braces leaves it (no
    /// `break`, `return` or `?`; a child item, a hole, is not read). A `break` of an inner loop
    /// or a `return` in a closure counts too: text cannot tell them apart, so the rule says less,
    /// never more. A brace that never closes in this item reports nothing.
    fn unbounded(&mut self, brace: usize) -> bool {
        let Some(close) = self.closing(brace) else { return false };
        // Openers arrive in order. Nested loops share the prefix already
        // searched, stopping at the first possible exit or a closing brace.
        self.exit_cursor = self.exit_cursor.max(brace + 1);
        while self.exit_cursor < close {
            let t = self.toks[self.exit_cursor];
            if t.k == K::P(b'?') || (t.k == K::Ident && matches!(t.word(), W_BREAK | W_RETURN)) {
                return false;
            }
            self.exit_cursor += 1;
        }
        true
    }

    /// The fix of `dbg!(..)` whose `dbg` is token `at`: the four tokens `dbg`, `!`, `(`, `)`
    /// deleted, which leaves the value and drops the print. Only where the argument is a value
    /// whose meaning does not change without the macro around it ([`Pass::is_value`]): a call or
    /// a literal. `dbg!(x)` of a place moves `x` where `x` alone may borrow it, and an operator
    /// inside would bind to its neighbours: those are left for a person.
    fn dbg_fix(&self, at: usize) -> Plan {
        let (Some(name), Some(bang), Some(open)) = (self.tok(at), self.tok(at + 1), self.tok(at + 2)) else {
            return Plan::None;
        };
        if open.k != K::P(b'(') {
            return Plan::None;
        }
        let Some(close) = self.closing(at + 2) else { return Plan::None };
        if !self.is_value(at + 3, close) {
            return Plan::None;
        }
        let shut = self.toks[close];
        let span = |t: Tok| Span::new(t.start, t.end);
        Plan::Strip { tokens: [span(name), span(bang), span(open), span(shut)] }
    }

    /// Tokens `from..to` are one value expression that keeps its meaning without brackets
    /// around it: a literal alone, or a path or method chain (words, `.`, `::`) whose last part
    /// is a call's or a macro's group, or a `?` or `.await` after one. An operator, a `<`, a
    /// brace, a comma, a reference or a bare place (a name, a field, an index) is not one.
    fn is_value(&self, from: usize, to: usize) -> bool {
        if to == from + 1 {
            return matches!(self.tok(from), Some(t) if matches!(t.k, K::Int | K::Float | K::Lit));
        }
        let mut value = false;
        let mut k = from;
        // Bounded: each turn moves `k` forward, past a whole group at a bracket.
        while k < to {
            let Some(t) = self.tok(k) else { return false };
            let before = self.back(k, 1).filter(|_| k > from);
            match t.k {
                K::Ident => {
                    let w = self.str_of(t);
                    if matches!(
                        w,
                        "as" | "move" | "if" | "match" | "loop" | "while" | "for" | "unsafe" | "return" | "break"
                            | "let" | "async" | "ref" | "mut" | "dyn" | "impl" | "box"
                    ) {
                        return false;
                    }
                    value = w == "await" && matches!(before, Some(b) if b.k == K::P(b'.'));
                }
                K::Raw => value = false,
                K::Int | K::Float | K::Lit if k == from => value = true,
                K::P(b'.') => value = false,
                K::P(b':') if self.colons_at(k) || self.colons_before(k + 1) => value = false,
                K::P(b'!') if matches!(before, Some(b) if b.k == K::Ident && b.end == t.start) => value = false,
                K::P(b'(' | b'[') => {
                    let call = matches!(before, Some(b) if matches!(b.k, K::Ident | K::Raw | K::P(b')' | b'!')));
                    let macro_group = matches!(before, Some(b) if b.k == K::P(b'!'));
                    let Some(shut) = self.closing(k) else { return false };
                    if shut >= to {
                        return false;
                    }
                    value = (t.k == K::P(b'(') && call) || macro_group;
                    k = shut;
                }
                K::P(b'?') => value = true,
                K::P(_) | K::Int | K::Float | K::Lit | K::Life | K::Hole | K::Other => return false,
            }
            k += 1;
        }
        value
    }

    // ---- renamed ------------------------------------------------------------------------

    /// An old name of blaze-own's collections. Fixed where the receiver is known to be
    /// blaze-own's: a local whose every binding in this item is a typed `let` or parameter of a
    /// blaze-own type, or a `let` from a blaze-own constructor; or a path call through a
    /// blaze-own type (`blaze_own::cap::Vec::insert(..)`). Reported for a person where the name is
    /// one only blaze-own has (`insert_many`, `try_insert_many`) and the receiver is unknown.
    /// Not reported otherwise: `insert`, `remove`, `contains` and `position` are also std's
    /// maps', sets', slices' and iterators'.
    fn renamed(&mut self, i: usize, t: Tok, w: &str, handles: &HandleIndex<'u>) {
        let Some(open) = self.tok(i + 1) else { return };
        if open.k != K::P(b'(') {
            return;
        }
        let owner = if self.method(i) {
            match self.word(self.back(i, 2)) {
                Some(name) if !matches!(self.back(i, 3), Some(b) if b.k == K::P(b'.')) => {
                    // The bindings of the innermost open function's body before the call: the
                    // same tokens whether the function is linted alone or in its file.
                    let body = self.bodies.last().map(|f| crate::index(self.fns[crate::index(*f)].at));
                    body.and_then(|from| handles.owners.get(&(from, name)).copied().flatten())
                }
                Some(_) | None => None,
            }
        } else if self.colons_before(i) {
            i.checked_sub(3).and_then(|k| self.owner_of_path_end(k))
        } else {
            return;
        };
        let renames = self.rules.renames();
        let row = owner.and_then(|receiver| {
            renames.iter().position(|r| {
                r.old == w && match receiver {
                    RenameReceiver::Named(owner) => r.owner == owner,
                    RenameReceiver::CapabilityVector => r.owner == Owner::Vec && matches!(r.new, "insert_shift" | "remove_shift" | "remove_swap"),
                }
            })
        });
        match row {
            Some(row) => {
                let rename = renames[row];
                let after = if rename.suffix.is_empty() {
                    u32::MAX
                } else {
                    match self.closing(i + 1) {
                        Some(close) => self.toks[close].end,
                        None => return,
                    }
                };
                self.push_cand(Cand {
                    template: Template::RenamedFixed,
                    range: Span::new(t.start, t.end),
                    arg: Some(Arg::Int(low_u32(row))),
                    plan: Plan::Rename { row: low_u32(row), name: Span::new(t.start, t.end), after },
                });
            }
            None if ONLY_OWN.contains(&w) => {
                if let Some(row) = renames.iter().position(|r| r.owner == Owner::Vec && r.old == w) {
                    self.push(Template::RenamedReport, t.start, t.end, Some(Arg::Int(low_u32(row))));
                }
            }
            None => {}
        }
    }

    /// Accumulate binding agreement once per function/name. An unknown or
    /// conflicting binding permanently rules out an automatic rewrite there.
    fn record_owner(&mut self, handles: &mut HandleIndex<'u>, k: usize, token: Tok) using alloc: Alloc<'_> {
        let from = match self.sig {
            Some(sig) => sig.fn_at,
            None => {
                let Some(&body) = self.bodies.last() else { return };
                crate::index(self.fns[crate::index(body)].at)
            }
        };
        let prev = self.back(k, 1);
        let prev2 = self.back(k, 2);
        let next = self.tok(k + 1);
        let typed = matches!(next, Some(c) if c.k == K::P(b':')) && !self.colons_at(k + 1);
        let after_let = self.is_word(prev, "let") || (self.is_word(prev, "mut") && self.is_word(prev2, "let"));
        let param_open = |t: Option<Tok>| matches!(t, Some(p) if matches!(p.k, K::P(b'(' | b',')));
        let param = typed && (param_open(prev) || (self.is_word(prev, "mut") && param_open(prev2)));
        let closure = matches!(prev, Some(p) if p.k == K::P(b'|'))
            || matches!(next, Some(c) if c.k == K::P(b'|')
                && !self.tok(k + 2).is_some_and(|gt| gt.k == K::P(b'>') && c.end == gt.start));
        let bound = self.is_word(prev, "for")
            || matches!(next, Some(c) if c.k == K::P(b'@'))
            || (matches!(prev, Some(p) if p.k == K::P(b'('))
                && matches!(next, Some(c) if c.k == K::P(b')'))
                && self.word(prev2).is_some_and(|w| w.starts_with(|c: char| c.is_ascii_uppercase())));
        let owner = if param || (after_let && typed) {
            self.owner_of_type(k + 2)
        } else if after_let && matches!(next, Some(c) if c.k == K::P(b'=')) {
            self.owner_of_init(k + 2)
        } else if after_let || closure || bound {
            None
        } else {
            return;
        };
        let key = (from, self.str_of(token));
        let agreed = match handles.owners.get(&key) {
            Some(&old) if old != owner => None,
            Some(_) => return,
            None => owner,
        };
        if let Err(blaze_own::Refused { why, .. }) = handles.owners.try_insert(key, agreed) {
            self.refused.get_or_insert(why);
        }
    }

    fn owner_of_type(&self, mut k: usize) -> Option<RenameReceiver> {
        // Bounded: each turn moves `k` past one `&`, lifetime or `mut`.
        while matches!(self.tok(k), Some(t) if t.k == K::P(b'&') || t.k == K::Life) || self.is_word(self.tok(k), "mut") {
            k += 1;
        }
        self.owner_of_path(k).map(|(owner, _)| owner)
    }

    fn owner_of_init(&self, k: usize) -> Option<RenameReceiver> {
        if self.is_word(self.tok(k), "vec_in") && matches!(self.tok(k + 1), Some(t) if t.k == K::P(b'!')) {
            return Some(RenameReceiver::Named(Owner::Vec));
        }
        if self.is_word(self.tok(k), "blaze_own")
            && self.colons_at(k + 1)
            && self.is_word(self.tok(k + 3), "vec_in")
            && matches!(self.tok(k + 4), Some(t) if t.k == K::P(b'!'))
        {
            return Some(RenameReceiver::Named(Owner::Vec));
        }
        let (owner, last) = self.owner_of_path(k)?;
        self.colons_at(last + 1).then_some(owner)
    }

    fn cap_path_before(&self, k: usize) -> bool {
        k >= 6 && self.colons_before(k) && self.is_word(self.tok(k - 3), "cap")
            && self.colons_before(k - 3) && matches!(self.word(self.tok(k - 6)), Some("blaze_own" | "bstd"))
    }

    /// A blaze-own collection type named at `k` and its last token. A bare `Vec` can
    /// also come from the standard library, so only fix a qualified vector path.
    fn owner_of_path(&self, k: usize) -> Option<(RenameReceiver, usize)> {
        let alias = |w: &str| (w == "FixedVec").then_some(RenameReceiver::Named(Owner::Fixed));
        let word = self.word(self.tok(k))?;
        if matches!(word, "blaze_own" | "bstd") && self.colons_at(k + 1) {
            if self.cap_path_before(k + 6) {
                let named = self.word(self.tok(k + 6))?;
                let owner = if named == "Vec" {
                    RenameReceiver::CapabilityVector
                } else if named == "Soa" {
                    RenameReceiver::Named(Owner::Soa)
                } else {
                    return None;
                };
                return Some((owner, k + 6));
            }
            if word != "blaze_own" {
                return None;
            }
            let named = self.word(self.tok(k + 3))?;
            let owner = match named {
                "Vec" => Some(RenameReceiver::Named(Owner::Vec)),
                "VecDeque" => Some(RenameReceiver::Named(Owner::Deque)),
                "Soa" => Some(RenameReceiver::Named(Owner::Soa)),
                _ => alias(named),
            }?;
            return Some((owner, k + 3));
        }
        alias(word).map(|owner| (owner, k))
    }

    /// The owner of the path that ends at token `k` (before `::name(`).
    fn owner_of_path_end(&self, k: usize) -> Option<RenameReceiver> {
        let start = if self.cap_path_before(k) {
            k - 6
        } else if self.colons_before(k) {
            k.checked_sub(3)?
        } else {
            k
        };
        let (owner, last) = self.owner_of_path(start)?;
        (last == k).then_some(owner)
    }

    // ---- mut-ref (`&mut` / `ref mut` -> `&uniq` / `ref uniq`) ---------------------------

    /// Flags `&mut` and `&'a mut` unique references (types, receivers, expressions, patterns)
    /// and attaches a mechanical fix replacing `mut` with `uniq`. Ignores `&raw mut`, `*mut`,
    /// `let mut`, and raw identifiers (`r#mut`).
    fn mut_ref_amp(&mut self, i: usize, amp: Tok) {
        let Some(next) = self.tok(i + 1) else { return };
        let mut_tok = if next.k == K::Life {
            let Some(after_life) = self.tok(i + 2) else { return };
            after_life
        } else {
            next
        };
        if mut_tok.k != K::Ident || mut_tok.word() != W_MUT {
            return;
        }
        self.push_cand(Cand {
            template: Template::MutRef,
            range: Span::new(amp.start, mut_tok.end),
            arg: None,
            plan: Plan::Replace { range: Span::new(mut_tok.start, mut_tok.end), text: "uniq" },
        });
    }

    /// Flags `ref mut` bindings and attaches a mechanical fix replacing `mut` with `uniq`.
    fn ref_mut_word(&mut self, i: usize, ref_tok: Tok) {
        let Some(next) = self.tok(i + 1) else { return };
        if next.k == K::Ident && next.word() == W_MUT {
            self.push_cand(Cand {
                template: Template::RefMut,
                range: Span::new(ref_tok.start, next.end),
                arg: None,
                plan: Plan::Replace { range: Span::new(next.start, next.end), text: "uniq" },
            });
        }
    }

    fn mut_borrow_event(&mut self, i: usize, tok: Tok, state: &mut MutBorrows<'u>) -> Result<(), LintError> using alloc: Alloc<'_> {
        match tok.k {
            K::P(b'{' | b'(' | b'[') => {
                state.delimiter_depth += 1;
                if tok.k == K::P(b'{') {
                    state.brace_depth += 1;
                }
            }
            K::P(b'}' | b')' | b']') => {
                while state.pending.last().is_some_and(|b| b.depth >= state.delimiter_depth) {
                    state.pending.pop();
                }
                state.delimiter_depth = state.delimiter_depth.saturating_sub(1);
                if tok.k == K::P(b'}') {
                    while state.active.last().is_some_and(|b| b.depth >= state.brace_depth) {
                        if let Some(binding) = state.active.pop() {
                            let name = self.str_of(binding.name);
                            if let Some(previous) = binding.previous {
                                let _shadow = state.names.try_insert(name, previous)?;
                            } else {
                                // No shadowed binding to restore. Only absence matters.
                                let _removed = state.names.remove(name);
                            }
                            self.finish_mut_borrow(binding);
                        }
                    }
                    state.brace_depth = state.brace_depth.saturating_sub(1);
                }
            }
            K::P(b';') => {
                while state.pending.last().is_some_and(|b| b.depth == state.delimiter_depth) {
                    if let Some(mut binding) = state.pending.pop() {
                        binding.depth = state.brace_depth;
                        binding.previous = state.names.try_insert(self.str_of(binding.name), state.active.len())?;
                        state.active.try_push(binding)?;
                    }
                }
            }
            K::Ident if tok.word() == W_LET => {
                let Some(next) = self.tok(i + 1) else { return Ok(()) };
                let is_mut = next.k == K::Ident && next.word() == W_MUT;
                let name = if is_mut { self.tok(i + 2) } else { Some(next) };
                let Some(name) = name.filter(|t| t.k == K::Ident) else { return Ok(()) };
                let spelling = self.str_of(name);
                if (is_mut || state.names.contains_key(spelling)) && !spelling.starts_with('_')
                    && self.tok(i + 2 + usize::from(is_mut)).is_some_and(|t| matches!(t.k, K::P(b'=' | b':')))
                {
                    state.pending.try_push(MutBinding {
                        range: Span::new(tok.start, name.end),
                        name,
                        mut_start: next.start,
                        depth: state.delimiter_depth,
                        borrowed: false,
                        rebound: false,
                        shadowed: !is_mut,
                        previous: None,
                    })?;
                }
            }
            K::Ident if !state.active.is_empty() => {
                let prev = self.back(i, 1);
                // A declaration is not an assignment to the previous binding.
                if state.pending.last().is_some_and(|binding| binding.name.start == tok.start) {
                    return Ok(());
                }
                let borrowed = prev.is_some_and(|p| p.k == K::Ident && matches!(p.word(), W_UNIQ | W_MUT))
                    && self.back(i, 2).is_some_and(|p| p.k == K::P(b'&'));
                let rebound = !borrowed && !prev.is_some_and(|p| matches!(p.k, K::P(b'.' | b':')))
                    && self.mut_borrow_assign(i);
                if borrowed || rebound {
                    let spelling = self.str_of(tok);
                    if let Some(&id) = state.names.get(spelling) {
                        let binding = &mut state.active[id];
                        if !binding.shadowed && !binding.rebound {
                            binding.borrowed |= borrowed;
                            binding.rebound |= rebound;
                        }
                    }
                }
            }
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
        Ok(())
    }

    fn mut_borrow_assign(&self, i: usize) -> bool {
        let next = self.tok(i + 1);
        let after = self.tok(i + 2);
        match next.map(|t| t.k) {
            Some(K::P(b'=')) => !after.is_some_and(|t| matches!(t.k, K::P(b'=' | b'>'))),
            Some(K::P(b'+' | b'-' | b'*' | b'/' | b'%' | b'&' | b'|' | b'^')) => {
                after.is_some_and(|t| t.k == K::P(b'='))
            }
            Some(K::P(b'<' | b'>')) => {
                after.map(|t| t.k) == next.map(|t| t.k)
                    && self.tok(i + 3).is_some_and(|t| t.k == K::P(b'='))
            }
            None | Some(K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other) => false,
        }
    }

    fn finish_mut_borrow(&mut self, binding: MutBinding) {
        if binding.borrowed && !binding.rebound {
            self.push_cand(Cand {
                template: Template::MutForUniqBorrow,
                range: binding.range,
                arg: None,
                plan: Plan::Replace {
                    range: Span::new(binding.mut_start, binding.name.start),
                    text: "",
                },
            });
        }
    }

    // ---- magic-slice-len (`bytes.get(0..3) == Some(..)`, `.get(at..at + 2)`, etc.) ------

    /// O(1) matching closing delimiter (`open_b` / `close_b`) starting at `open_idx`.
    #[inline]
    fn find_matching_delim(&self, open_idx: usize, open_b: u8, _close_b: u8) -> Option<usize> {
        if self.tok(open_idx)?.k != K::P(open_b) {
            return None;
        }
        let m = *self.match_pos.get(open_idx)?;
        (m != NO_MATCH_POS).then_some(crate::index(m))
    }

    /// Parses a magic slice range inside tokens `[from..to)`:
    /// - `..N` / `0..N` (length `N`, `from_zero = true`)
    /// - `..=N` / `0..=N` (length `N + 1`, `from_zero = true`)
    /// - `pos..pos + N` (length `N`, `from_zero = false`)
    /// - `pos..=pos + N` (length `N + 1`, `from_zero = false`)
    /// Returns `Some((len, from_zero))` only when `N` is a bare integer literal with `len >= 1`.
    fn parse_magic_range(&self, from: usize, to: usize) -> Option<(usize, bool)> {
        if from >= to {
            return None;
        }
        // The only accepted left operands are empty, zero, or one identifier.
        // Never search a nested get's entire argument for a range.
        let first = self.tok(from)?;
        let dd = from + usize::from(first.k != K::P(b'.'));
        if dd + 2 >= to {
            return None;
        }
        let (a, b) = (self.tok(dd)?, self.tok(dd + 1)?);
        if a.k != K::P(b'.') || b.k != K::P(b'.') || a.end != b.start {
            return None;
        }
        let next = self.tok(dd + 2)?;
        let inclusive = next.k == K::P(b'=') && b.end == next.start;
        let rhs = dd + 2 + usize::from(inclusive);
        let zero = dd == from || (first.k == K::Int && parse_small_uint(self.str_of(first)) == Some(0));
        if zero {
            if rhs + 1 != to { return None; }
        } else if rhs + 3 != to || first.k != K::Ident || self.tok(rhs)?.k != K::Ident
            || self.str_of(first) != self.str_of(self.tok(rhs)?) || self.tok(rhs + 1)?.k != K::P(b'+')
        {
            return None;
        }
        let number = self.tok(to - 1)?;
        if number.k != K::Int { return None; }
        let len = parse_small_uint(self.str_of(number))?.checked_add(usize::from(inclusive))?;
        (len > 0).then_some((len, zero))
    }

    /// Computes the static byte/element length of a literal or `&[e1, e2, ...]` slice expression
    /// over tokens `[from..to)`, when statically known.
    fn static_slice_rhs_len(&self, from: usize, to: usize) -> Option<usize> {
        if from >= to {
            return None;
        }
        // Unwrap a leading `&` or `*` (e.g. `&b"foo"[..]`, `*b"foo"`, `&[1, 2, 3]`).
        let mut s = from;
        while s < to && self.tok(s).is_some_and(|t| t.k == K::P(b'&') || t.k == K::P(b'*')) {
            s += 1;
        }
        // Strip a trailing `[..]` slice coercion if present (`&b"foo"[..]`).
        let mut e = to;
        if e >= s + 4
            && self.tok(e - 1).is_some_and(|t| t.k == K::P(b']'))
            && self.tok(e - 2).is_some_and(|t| t.k == K::P(b'.'))
            && self.tok(e - 3).is_some_and(|t| t.k == K::P(b'.'))
            && self.tok(e - 4).is_some_and(|t| t.k == K::P(b'['))
        {
            e -= 4;
        }
        if s >= e {
            return None;
        }
        if s + 1 == e {
            let lit = self.tok(s)?;
            if lit.k != K::Lit { return None; }
            return static_str_lit_byte_len(self.str_of(lit));
        }
        if self.find_matching_delim(s, b'[', b']') == Some(e - 1) {
            return self.count_array_elems(s + 1, e - 1);
        }
        None
    }

    /// Counts comma-separated top-level elements in an array literal `[a, b, c]`. Returns `None`
    /// for repeat syntax `[val; count]` or empty expressions that can't be counted simply.
    fn count_array_elems(&self, from: usize, to: usize) -> Option<usize> {
        if from >= to {
            return Some(0);
        }
        let mut count = 0usize;
        let mut saw_token_in_elem = false;
        let mut j = from;
        while j < to {
            let tok = self.tok(j)?;
            match tok.k {
                K::P(b'(' | b'[' | b'{') => {
                    let close = *self.match_pos.get(j)?;
                    if close == NO_MATCH_POS || crate::index(close) >= to { return None; }
                    j = crate::index(close);
                    saw_token_in_elem = true;
                }
                // A comma in a generic argument list or closure parameter list
                // isn't an element boundary. An overcount can change equality
                // into a successful starts_with check on a shorter prefix.
                K::P(b';' | b')' | b']' | b'}' | b'<' | b'|') => return None,
                K::P(b',') => {
                    if saw_token_in_elem {
                        count += 1;
                        saw_token_in_elem = false;
                    }
                }
                K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {
                    saw_token_in_elem = true;
                }
            }
            j += 1;
        }
        if saw_token_in_elem {
            count += 1;
        }
        Some(count)
    }

    /// Returns `(is_eq, op_end_idx)` if tokens starting at `idx` are `==` or `!=`.
    fn eq_op_at(&self, idx: usize) -> Option<(bool, usize)> {
        let (a, b) = (self.tok(idx)?, self.tok(idx + 1)?);
        if a.end != b.start || b.k != K::P(b'=') {
            return None;
        }
        match a.k {
            K::P(b'=') => Some((true, idx + 2)),
            K::P(b'!') => Some((false, idx + 2)),
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => None,
        }
    }

    /// Walks back one token to include the simple receiver identifier before `.get(...)` when
    /// available, solely for a clearer diagnostic span.
    fn receiver_start_before_dot(&self, dot_idx: usize, fallback: u32) -> u32 {
        self.back(dot_idx, 1).filter(|prev| prev.k == K::Ident).map_or(fallback, |prev| prev.start)
    }

    /// Checks `.get(0..N)`, `.get(..N)`, `.get(pos..pos + N)`, `.get(pos..=pos + N)`:
    /// - Followed by `== Some(RHS)` / `!= Some(RHS)` or `.is_some_and(|x| x == RHS)` ->
    ///   `MagicSlicePrefix` (or `MagicSlicePrefixMismatch` if length mismatches literal), with a
    ///   mechanical `starts_with(` auto-fix for `0..N`/`..N` + `== Some(RHS)`.
    /// - Followed by `.try_into()` or a fixed byte-width (`2`, `4`, `8`, `16`) -> `MagicSliceBytes`.
    /// - Otherwise -> `MagicSliceRange`.
    fn magic_slice_get(&mut self, i: usize, get_tok: Tok) {
        if i == 0 || !self.tok(i - 1).is_some_and(|t| t.k == K::P(b'.')) {
            return;
        }
        // Ignore `..get(` (impossible, but guard against range dot).
        if self.back(i, 2).is_some_and(|a| a.k == K::P(b'.') && self.back(i, 1).is_some_and(|b| a.end == b.start))
        {
            return;
        }
        let open_idx = i + 1;
        if !self.tok(open_idx).is_some_and(|t| t.k == K::P(b'(')) {
            return;
        }
        let Some(close_idx) = self.find_matching_delim(open_idx, b'(', b')') else {
            return;
        };
        let Some((range_len, from_zero)) = self.parse_magic_range(open_idx + 1, close_idx) else {
            return;
        };
        let Some(close_tok) = self.tok(close_idx) else { return };
        let start = self.receiver_start_before_dot(i - 1, get_tok.start);

        // Form A1: `.get(..) == Some(RHS)` or `!= Some(RHS)`.
        let some = self.eq_op_at(close_idx + 1).and_then(|(is_eq, after_op)| {
            let some = self.tok(after_op)?;
            if some.k != K::Ident || some.word() != W_SOME { return None; }
            let close = self.find_matching_delim(after_op + 1, b'(', b')')?;
            if close <= after_op + 2 { return None; }
            Some((is_eq, after_op, self.tok(after_op + 1)?, close,
                self.tok(after_op + 2)?, self.tok(close - 1)?, self.tok(close)?))
        });
        if let Some((is_eq, after_op, some_open, some_close, rhs_first, rhs_last, some_close_tok)) = some {
            let rhs_span = Span::new(rhs_first.start, rhs_last.end);
            let full_span = Span::new(start, some_close_tok.end);
            let lit_len = self.static_slice_rhs_len(after_op + 2, some_close);
            if lit_len.is_some_and(|expected| expected != range_len)
            {
                self.push_cand(Cand {
                    template: Template::MagicSlicePrefixMismatch,
                    range: full_span,
                    arg: Some(Arg::Span(rhs_span)),
                    plan: Plan::None,
                });
                return;
            }
            let plan = if from_zero && is_eq && lit_len == Some(range_len) {
                Plan::Replace { range: Span::new(get_tok.start, some_open.end), text: "starts_with(" }
            } else {
                Plan::None
            };
            self.push_cand(Cand {
                template: Template::MagicSlicePrefix,
                range: full_span,
                arg: Some(Arg::Span(rhs_span)),
                plan,
            });
            return;
        }

        // Form A2: `.get(..).is_some_and(|x| x == RHS)`.
        let predicate = self.find_matching_delim(close_idx + 3, b'(', b')').and_then(|close| {
            let isa = self.tok(close_idx + 2)?;
            let b0 = close_idx + 4;
            let param = self.tok(b0 + 1)?;
            let lhs = self.tok(b0 + 3)?;
            if self.tok(close_idx + 1)?.k != K::P(b'.') || isa.k != K::Ident || isa.word() != W_IS_SOME_AND
                || self.tok(b0)?.k != K::P(b'|') || self.tok(b0 + 2)?.k != K::P(b'|')
                || param.k != K::Ident || lhs.k != K::Ident || self.str_of(param) != self.str_of(lhs)
            {
                return None;
            }
            let (eq, rhs) = self.eq_op_at(b0 + 4)?;
            if rhs >= close { return None; }
            Some((eq, rhs, close, self.tok(rhs)?, self.tok(close - 1)?, self.tok(close)?))
        });
        if let Some((eq, rhs, close, first, last, end)) = predicate {
            let rhs_span = Span::new(first.start, last.end);
            let range = Span::new(start, end.end);
            let len = self.static_slice_rhs_len(rhs, close);
            let template = if len.is_some_and(|expected| expected != range_len) {
                Template::MagicSlicePrefixMismatch
            } else {
                Template::MagicSlicePrefix
            };
            // Removing the closure must not make an arbitrary RHS execute eagerly.
            let plan = if from_zero && eq && len == Some(range_len) && first.k == K::Lit {
                Plan::Replace { range: Span::new(get_tok.start, first.start), text: "starts_with(" }
            } else {
                Plan::None
            };
            self.push_cand(Cand { template, range, arg: Some(Arg::Span(rhs_span)), plan });
            return;
        }

        // Form C: standalone `.get(0..N)` / `.get(..N)` / `.get(pos..pos + N)`.
        let mut after = close_idx + 1;
        if self.tok(after).is_some_and(|t| t.k == K::P(b'?')) {
            after += 1;
        }
        let feeds_try_into = self.tok(after).is_some_and(|t| t.k == K::P(b'.'))
            && self.tok(after + 1).is_some_and(|t| t.k == K::Ident && t.word() == W_TRY_INTO);
        let template = if feeds_try_into || matches!(range_len, 2 | 4 | 8 | 16) {
            Template::MagicSliceBytes
        } else {
            Template::MagicSliceRange
        };
        self.push_cand(Cand { template, range: Span::new(start, close_tok.end), arg: None, plan: Plan::None });
    }

    /// Checks `&x[0..N] == RHS`, `&x[..N] == RHS`, `&x[pos..pos + N] == RHS` (and `!=`).
    fn magic_slice_amp_index(&mut self, i: usize, amp: Tok) {
        let Some(recv) = self.tok(i + 1) else { return };
        if recv.k != K::Ident {
            return;
        }
        let open_idx = i + 2;
        if !self.tok(open_idx).is_some_and(|t| t.k == K::P(b'[')) {
            return;
        }
        let Some(close_idx) = self.find_matching_delim(open_idx, b'[', b']') else {
            return;
        };
        let Some((range_len, from_zero)) = self.parse_magic_range(open_idx + 1, close_idx) else {
            return;
        };
        let Some((is_eq, rhs_start)) = self.eq_op_at(close_idx + 1) else {
            return;
        };
        // Find end of a simple RHS expression: literal `b"..."` / `"..."`, `&[...]`, or ident.
        let (rhs_end, rhs_span, rhs_is_ref_or_lit) = if let Some(first) = self.tok(rhs_start) {
            if first.k == K::Lit {
                (rhs_start + 1, Span::new(first.start, first.end), true)
            } else if first.k == K::P(b'&')
                && self.tok(rhs_start + 1).is_some_and(|t| t.k == K::P(b'['))
            {
                let Some(arr_close) = self.find_matching_delim(rhs_start + 1, b'[', b']') else { return };
                let Some(end_tok) = self.tok(arr_close) else { return };
                (arr_close + 1, Span::new(first.start, end_tok.end), true)
            } else if first.k == K::Ident {
                (rhs_start + 1, Span::new(first.start, first.end), false)
            } else {
                return;
            }
        } else {
            return;
        };
        let Some(open_tok) = self.tok(open_idx) else { return };
        let template = match self.static_slice_rhs_len(rhs_start, rhs_end) {
            Some(expected) if expected != range_len => Template::MagicSlicePrefixMismatch,
            Some(_) | None => Template::MagicSlicePrefix,
        };
        let plan = if template == Template::MagicSlicePrefix
            && from_zero
            && is_eq
            && rhs_is_ref_or_lit
        {
            Plan::WrapStartsWith {
                amp: Span::new(amp.start, amp.end),
                middle: Span::new(open_tok.start, rhs_span.start),
                after_rhs: rhs_span.end,
            }
        } else {
            Plan::None
        };
        self.push_cand(Cand {
            template,
            range: Span::new(amp.start, rhs_span.end),
            arg: Some(Arg::Span(rhs_span)),
            plan,
        });
    }

    /// Checks `x.starts_with(LIT)` followed immediately in its `{ ... }` body by a hardcoded
    /// advance (`+= N`, `= N`, or `[N..]`) where `N` equals `LIT`'s static byte length.
    fn magic_slice_starts_with(&mut self, i: usize, _sw: Tok) {
        if i == 0 || !self.tok(i - 1).is_some_and(|t| t.k == K::P(b'.')) {
            return;
        }
        let open_idx = i + 1;
        if !self.tok(open_idx).is_some_and(|t| t.k == K::P(b'(')) {
            return;
        }
        let Some(close_idx) = self.find_matching_delim(open_idx, b'(', b')') else {
            return;
        };
        if close_idx <= open_idx + 1 {
            return;
        }
        let Some(lit_len) = self.static_slice_rhs_len(open_idx + 1, close_idx) else {
            return;
        };
        if lit_len == 0 {
            return;
        }
        let (Some(arg_first), Some(arg_last)) = (self.tok(open_idx + 1), self.tok(close_idx - 1)) else {
            return;
        };
        let prefix_span = Span::new(arg_first.start, arg_last.end);
        // Only look into an immediate `{ ... }` block right after `starts_with(LIT)`.
        let brace_idx = close_idx + 1;
        if !self.tok(brace_idx).is_some_and(|t| t.k == K::P(b'{')) {
            return;
        }
        let Some(brace_close) = self.find_matching_delim(brace_idx, b'{', b'}') else {
            return;
        };
        // Scan up to the first 16 tokens of the block at depth 0 for `[N..]` or `+= N` / `= N`.
        let limit = brace_close.min(brace_idx + 20);
        let mut j = brace_idx + 1;
        while j < limit {
            let Some(tok) = self.tok(j) else { break };
            // Pattern 1: `[N..]` where `N == lit_len`.
            let Some(a) = self.tok(j + 1) else { break };
            let Some(b) = self.tok(j + 2) else { break };
            let Some(c) = self.tok(j + 3) else { break };
            let end = if tok.k == K::P(b'[') && a.k == K::Int && parse_small_uint(self.str_of(a)) == Some(lit_len)
                && b.k == K::P(b'.') && c.k == K::P(b'.') && b.end == c.start
            {
                self.tok(j + 4).filter(|rb| rb.k == K::P(b']'))
            } else if tok.k == K::Ident && a.k == K::P(b'+') && b.k == K::P(b'=') && a.end == b.start
                && c.k == K::Int && parse_small_uint(self.str_of(c)) == Some(lit_len)
            {
                Some(c)
            } else {
                None
            };
            if let Some(last) = end {
                self.push_cand(Cand {
                    template: Template::MagicSliceAdvance,
                    range: Span::new(tok.start, last.end),
                    arg: Some(Arg::Span(prefix_span)),
                    plan: Plan::None,
                });
                return;
            }
            j += 1;
        }
    }

    // ---- bool-as-int (`(a == b) as u32`, `x.is_some() as usize` -> `T::from(..)`) -------

    /// O(1) matching opening delimiter for `close_idx`.
    #[inline]
    fn find_matching_open(&self, close_idx: usize, _open_b: u8, close_b: u8) -> Option<usize> {
        if self.tok(close_idx)?.k != K::P(close_b) {
            return None;
        }
        let m = *self.match_pos.get(close_idx)?;
        (m != NO_MATCH_POS).then_some(crate::index(m))
    }

    /// True if tokens inside `[from..to)` contain a top-level boolean comparison/logical operator
    /// (`==`, `!=`, `<`, `<=`, `>`, `>=`, `&&`, `||`). Note: bare `!x` is intentionally NOT
    /// matched here because `!` is bitwise NOT on integer types.
    fn is_bool_expr_tokens(&self, from: usize, to: usize) -> bool {
        if from >= to {
            return false;
        }
        // A lower-precedence pipe can pass a comparison to a non-boolean function.
        // Wait for the whole expression before suggesting a conversion.
        let mut boolean = false;
        let mut turbo_depth = 0u32;
        let mut j = from;
        while j < to {
            let Some(tok) = self.tok(j) else { break };
            match tok.k {
                K::P(b'(' | b'[' | b'{') => {
                    let Some(&close) = self.match_pos.get(j) else { return false };
                    if close == NO_MATCH_POS || crate::index(close) >= to { return false; }
                    j = crate::index(close);
                }
                K::P(b'<') => {
                    // Distinguish comparison `<` from turbofish `::<` (preceded by `::`) and `<<`.
                    let is_turbo = j >= 2
                        && self.tok(j - 1).is_some_and(|t| t.k == K::P(b':'))
                        && self.tok(j - 2).is_some_and(|t| t.k == K::P(b':'));
                    let is_shl = self.tok(j + 1).is_some_and(|t| t.k == K::P(b'<') && tok.end == t.start);
                    if is_turbo || turbo_depth > 0 {
                        turbo_depth += 1;
                    } else if is_shl {
                        j += 1;
                    } else {
                        boolean = true;
                    }
                }
                K::P(b'>') => {
                    if turbo_depth > 0 {
                        turbo_depth -= 1;
                    } else {
                        let is_shr = self.tok(j + 1).is_some_and(|t| t.k == K::P(b'>') && tok.end == t.start);
                        let is_arrow = j > from && self.tok(j - 1).is_some_and(|t| (t.k == K::P(b'-') || t.k == K::P(b'=')) && t.end == tok.start);
                        if !is_shr && !is_arrow {
                            boolean = true;
                        }
                        if is_shr {
                            j += 1;
                        }
                    }
                }
                K::P(b'=' | b'!') => {
                    if self.tok(j + 1).is_some_and(|t| t.k == K::P(b'=') && tok.end == t.start) {
                        boolean = true;
                    }
                }
                K::P(b'&') => {
                    if self.tok(j + 1).is_some_and(|t| t.k == K::P(b'&') && tok.end == t.start) {
                        boolean = true;
                    }
                }
                K::P(b'|') => {
                    if let Some(next) = self.tok(j + 1).filter(|t| tok.end == t.start) {
                        if next.k == K::P(b'>') {
                            return false;
                        }
                        boolean |= next.k == K::P(b'|');
                    }
                }
                K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
            }
            j += 1;
        }
        boolean
    }

    /// Flags provably boolean expressions cast via `as <int>` (`(a == b) as u32`, `(!flag) as u8`,
    /// `x.is_some() as usize`, `true as u64`) and attaches a mechanical `T::from(..)` auto-fix.
    fn bool_as_int(&mut self, i: usize, _as_tok: Tok) {
        if i == 0 || self.in_use || self.const_depth.is_some() || self.frames.last().is_some_and(|f| f.in_const) {
            return;
        }
        let Some(ty_tok) = self.tok(i + 1) else { return };
        if ty_tok.k != K::Ident {
            return;
        }
        let ty_name = self.str_of(ty_tok);
        let Some((prefix_paren, prefix_bare)) = int_from_prefixes(ty_name) else {
            return;
        };
        let Some(prev) = self.tok(i - 1) else { return };
        // Case 1: `(bool_expr) as T` -> `T::from(bool_expr)`.
        if prev.k == K::P(b')') {
            let Some(open_idx) = self.find_matching_open(i - 1, b'(', b')') else { return };
            let Some(open_tok) = self.tok(open_idx) else { return };
            // Subcase 1a: `recv.is_*() as T` -> `T::from(recv.is_*())`.
            if self.back(open_idx, 1).is_some_and(|method| method.k == K::Ident && is_bool_method(self.str_of(method)))
                && self.back(open_idx, 2).is_some_and(|dot| dot.k == K::P(b'.'))
            {
                let expr_start = self.simple_chain_start(open_idx - 2);
                if self.tok(open_idx - 2).is_some_and(|dot| expr_start == dot.start) { return; }
                self.push_cand(Cand {
                    template: Template::BoolAsInt,
                    range: Span::new(expr_start, ty_tok.end),
                    arg: Some(Arg::Span(Span::new(ty_tok.start, ty_tok.end))),
                    plan: Plan::WrapFrom {
                        before_expr: expr_start,
                        after_expr: prev.end,
                        as_end: ty_tok.end,
                        prefix: prefix_bare,
                        add_close: true,
                    },
                });
                return;
            }
            // Subcase 1b: parenthesized bool expression `(a == b) as T`, `(!x) as T`.
            let preceded_by_ident = open_idx > 0
                && self.tok(open_idx - 1).is_some_and(|t| t.k == K::Ident);
            if !preceded_by_ident && self.is_bool_expr_tokens(open_idx + 1, i - 1) {
                self.push_cand(Cand {
                    template: Template::BoolAsInt,
                    range: Span::new(open_tok.start, ty_tok.end),
                    arg: Some(Arg::Span(Span::new(ty_tok.start, ty_tok.end))),
                    plan: Plan::WrapFrom {
                        before_expr: open_tok.start,
                        after_expr: prev.end,
                        as_end: ty_tok.end,
                        prefix: prefix_paren,
                        add_close: false,
                    },
                });
                return;
            }
        }
        // Case 2: `true as T` / `false as T`.
        if prev.k == K::Ident && (prev.word() == W_TRUE || prev.word() == W_FALSE) {
            self.push_cand(Cand {
                template: Template::BoolAsInt,
                range: Span::new(prev.start, ty_tok.end),
                arg: Some(Arg::Span(Span::new(ty_tok.start, ty_tok.end))),
                plan: Plan::WrapFrom {
                    before_expr: prev.start,
                    after_expr: prev.end,
                    as_end: ty_tok.end,
                    prefix: prefix_bare,
                    add_close: true,
                },
            });
        }
    }

    /// Walks back across simple `a.b.c` identifier/field chains before `dot_idx`.
    fn simple_chain_start(&self, dot_idx: usize) -> u32 {
        let mut cur = dot_idx;
        let mut best = self.tok(dot_idx).map_or(0, |t| t.start);
        while cur > 0 {
            let Some(prev) = self.tok(cur - 1) else { break };
            if prev.k == K::Ident {
                best = prev.start;
                if cur >= 2 && self.tok(cur - 2).is_some_and(|t| t.k == K::P(b'.')) {
                    cur -= 2;
                    continue;
                }
            }
            break;
        }
        best
    }

    // ---- manual-slice-idioms (`.len() == 0`, `for i in 0..xs.len()`, `.find` + split) ---

    /// Flags `x.len() == 0`, `x.len() > 0`, `x.len() != 0`, `x.len() >= 1` and attaches a
    /// mechanical `is_empty()` / `!is_empty()` auto-fix.
    fn manual_len_zero(&mut self, i: usize, len_tok: Tok) {
        if i == 0 || !self.tok(i - 1).is_some_and(|t| t.k == K::P(b'.')) {
            return;
        }
        // Never rewrite `self.len() == 0` inside `fn is_empty(&self)` (would cause infinite recursion!).
        if i >= 2
            && self.tok(i - 2).is_some_and(|t| t.k == K::Ident && t.word() == W_SELF)
            && self.frames.last().is_some_and(|f| f.in_is_empty)
        {
            return;
        }
        if !self.tok(i + 1).is_some_and(|t| t.k == K::P(b'('))
            || !self.tok(i + 2).is_some_and(|t| t.k == K::P(b')'))
        {
            return;
        }
        let op_idx = i + 3;
        let Some(op) = self.tok(op_idx) else { return };
        let Some(next) = self.tok(op_idx + 1) else { return };
        let (is_empty, rhs_i, expected) = if let Some((eq, rhs)) = self.eq_op_at(op_idx) {
            (eq, rhs, 0)
        } else if op.k == K::P(b'>') && next.k == K::P(b'=') && op.end == next.start {
            (false, op_idx + 2, 1)
        } else if op.k == K::P(b'>') {
            (false, op_idx + 1, 0)
        } else {
            return;
        };
        let Some(rhs_tok) = self.tok(rhs_i) else { return };
        if rhs_tok.k != K::Int || parse_small_uint(self.str_of(rhs_tok)) != Some(expected) {
            return;
        }
        let after_rhs_idx = rhs_i + 1;
        // Guard against compound RHS expressions like `bytes.len() >= 1 << 20` or `x.len() > 0 + n`.
        if self.tok(after_rhs_idx).is_some_and(|t| {
            matches!(t.k, K::P(b'+' | b'-' | b'*' | b'/' | b'%' | b'<' | b'>' | b'.' | b'^'))
                || (t.k == K::P(b'&') && !self.tok(after_rhs_idx + 1).is_some_and(|n| n.k == K::P(b'&') && t.end == n.start))
                || (t.k == K::P(b'|') && !self.tok(after_rhs_idx + 1).is_some_and(|n| n.k == K::P(b'|') && t.end == n.start))
        }) {
            return;
        }
        let recv_start = self.simple_chain_start(i - 1);
        // Guard against compound LHS expressions like `a.len() + b.len() >= 1`.
        let mut recv_tok_idx = i - 1;
        while recv_tok_idx > 0
            && self.tok(recv_tok_idx - 1).is_some_and(|t| t.start >= recv_start)
        {
            recv_tok_idx -= 1;
        }
        if recv_tok_idx > 0
            && self.tok(recv_tok_idx - 1).is_some_and(|t| {
                matches!(t.k, K::P(b'+' | b'-' | b'*' | b'/' | b'%' | b'^' | b'<' | b'>'))
            })
        {
            return;
        }
        let can_negate = i >= 2
            && self.tok(i - 2).is_some_and(|t| t.k == K::Ident)
            && !self.tok(i - 1).is_some_and(|t| t.start == recv_start);
        let replace_span = Span::new(len_tok.start, rhs_tok.end);
        let plan = if is_empty {
            Plan::Replace { range: replace_span, text: "is_empty()" }
        } else if can_negate {
            Plan::NegateReplace { bang_at: recv_start, range: replace_span, text: "is_empty()" }
        } else {
            Plan::None
        };
        self.push_cand(Cand {
            template: Template::LenZeroCheck,
            range: Span::new(recv_start, rhs_tok.end),
            arg: None,
            plan,
        });
    }

    /// Flags `for idx in 0..xs.len() { ... xs[idx] ... }` index loops that cause unchecked index
    /// stops and redundant bounds checks.
    fn manual_index_loop(
        &mut self, i: usize, for_tok: Tok, index_uses: &mut Option<blaze_hash::cap::Map<usize, usize>>,
    ) using alloc: Alloc<'_> {
        let (Some(idx_tok), Some(in_tok), Some(zero_tok), Some(d1), Some(d2)) =
            (self.tok(i + 1), self.tok(i + 2), self.tok(i + 3), self.tok(i + 4), self.tok(i + 5))
        else {
            return;
        };
        if idx_tok.k != K::Ident
            || in_tok.k != K::Ident
            || in_tok.word() != W_IN
            || zero_tok.k != K::Int
            || parse_small_uint(self.str_of(zero_tok)) != Some(0)
            || d1.k != K::P(b'.')
            || d2.k != K::P(b'.')
            || d1.end != d2.start
        {
            return;
        }
        // Match `xs.len() {` after `0..`.
        let (Some(xs_tok), Some(dot), Some(len_tok), Some(lp), Some(rp), Some(lb)) = (
            self.tok(i + 6),
            self.tok(i + 7),
            self.tok(i + 8),
            self.tok(i + 9),
            self.tok(i + 10),
            self.tok(i + 11),
        ) else {
            return;
        };
        if xs_tok.k != K::Ident
            || dot.k != K::P(b'.')
            || len_tok.k != K::Ident
            || len_tok.word() != W_LEN
            || lp.k != K::P(b'(')
            || rp.k != K::P(b')')
            || lb.k != K::P(b'{')
        {
            return;
        }
        let Some(rb_idx) = self.find_matching_delim(i + 11, b'{', b'}') else {
            return;
        };
        // Index the next xs[idx] at every candidate header once. Nested
        // index loops would otherwise revisit the whole innermost body.
        if index_uses.is_none() {
            let mut nearest = blaze_hash::cap::Map::new();
            let mut uses = blaze_hash::cap::Map::new();
            for j in (i..self.toks.len()).rev() {
                let Some(a) = self.tok(j).filter(|t| t.k == K::Ident) else { continue };
                if a.word() == W_FOR {
                    if let (Some(idx), Some(xs)) = (self.tok(j + 1), self.tok(j + 6)) {
                        if let Some(&at) = nearest.get(&(self.str_of(xs), self.str_of(idx))) {
                            if let Err(blaze_own::Refused { why, .. }) = uses.try_insert(j, at) {
                                self.refused.get_or_insert(why);
                                break;
                            }
                        }
                    }
                }
                if self.tok(j + 1).is_some_and(|t| t.k == K::P(b'['))
                    && self.tok(j + 3).is_some_and(|t| t.k == K::P(b']'))
                {
                    if let Some(b) = self.tok(j + 2).filter(|t| t.k == K::Ident) {
                        if let Err(blaze_own::Refused { why, .. }) = nearest.try_insert((self.str_of(a), self.str_of(b)), j) {
                            self.refused.get_or_insert(why);
                            break;
                        }
                    }
                }
            }
            nearest.free();
            *index_uses = Some(uses);
        }
        if index_uses.as_ref().and_then(|uses| uses.get(&i)).is_some_and(|&at| at + 3 < rb_idx) {
            self.push_cand(Cand {
                template: Template::IndexLoop,
                range: Span::new(for_tok.start, rp.end),
                arg: Some(Arg::Span(Span::new(xs_tok.start, xs_tok.end))),
                plan: Plan::None,
            });
        }
    }

    /// Flags `let Some(pos) = s.find(pat)` / `Some(pos) => ...` followed by manual `&s[..pos]` or
    /// `&s[pos + 1..]` splitting where `s.split_once(pat)` derives both halves safely.
    fn manual_find_split(&mut self, i: usize, find_tok: Tok) {
        if i == 0 || !self.tok(i - 1).is_some_and(|t| t.k == K::P(b'.')) {
            return;
        }
        let open_idx = i + 1;
        if !self.tok(open_idx).is_some_and(|t| t.k == K::P(b'(')) {
            return;
        }
        let Some(close_idx) = self.find_matching_delim(open_idx, b'(', b')') else {
            return;
        };
        if close_idx <= open_idx + 1 {
            return;
        }
        let (Some(pat_first), Some(pat_last), Some(close_tok)) =
            (self.tok(open_idx + 1), self.tok(close_idx - 1), self.tok(close_idx))
        else {
            return;
        };
        // Only flag when the pattern is a single char or string literal (not a closure predicate).
        if pat_first.k != K::Lit || pat_first.start != pat_last.start {
            return;
        }
        let pat_span = Span::new(pat_first.start, pat_last.end);
        // Find bound variable `pos` in `Some(pos) = s.find(...)` just before `s.find(...)`.
        let bound_pos = (i.saturating_sub(10)..i).rev().find_map(|b| {
            let some = self.tok(b)?;
            let id = self.tok(b + 2)?;
            (some.k == K::Ident && some.word() == W_SOME && self.tok(b + 1)?.k == K::P(b'(')
                && id.k == K::Ident && self.tok(b + 3)?.k == K::P(b')')).then_some(self.str_of(id))
        });
        let Some(pos_name) = bound_pos else { return };
        // Look ahead in the next 32 tokens for `[..pos]` or `[pos + 1..]`.
        let scan_end = close_idx + 32;
        let mut j = close_idx + 1;
        while j < scan_end {
            let Some(tok) = self.tok(j) else { break };
            if tok.k == K::P(b'[') {
                let Some(a) = self.tok(j + 1) else { break };
                let Some(b) = self.tok(j + 2) else { break };
                let Some(c) = self.tok(j + 3) else { break };
                let Some(d) = self.tok(j + 4) else { break };
                let prefix = a.k == K::P(b'.') && b.k == K::P(b'.') && a.end == b.start
                    && c.k == K::Ident && self.str_of(c) == pos_name && d.k == K::P(b']');
                let suffix = a.k == K::Ident && self.str_of(a) == pos_name && b.k == K::P(b'+')
                    && c.k == K::Int && parse_small_uint(self.str_of(c)) == Some(1)
                    && d.k == K::P(b'.') && self.tok(j + 5).is_some_and(|t| t.k == K::P(b'.') && t.start == d.end)
                    && self.tok(j + 6).is_some_and(|t| t.k == K::P(b']'));
                if prefix || suffix {
                    let start = self.receiver_start_before_dot(i - 1, find_tok.start);
                    self.push_cand(Cand {
                        template: Template::ManualFindSplit,
                        range: Span::new(start, close_tok.end),
                        arg: Some(Arg::Span(pat_span)),
                        plan: Plan::None,
                    });
                    return;
                }
            }
            j += 1;
        }
    }

    // ---- test-ambient-leak (`Alloc::global()` in tests, `#[cfg(test)] extern crate std;`)

    /// Flags `Alloc::global()` inside test code (trips `alloc_global_tests` ratchet).
    fn test_global_alloc(&mut self, i: usize, alloc_tok: Tok) {
        if !self.test_at(alloc_tok.start).meets(TestBits::ANY) {
            return;
        }
        let (Some(c1), Some(c2), Some(glob), Some(lp), Some(rp)) =
            (self.tok(i + 1), self.tok(i + 2), self.tok(i + 3), self.tok(i + 4), self.tok(i + 5))
        else { return };
        if c1.k == K::P(b':')
            && c2.k == K::P(b':')
            && c1.end == c2.start
            && glob.k == K::Ident
            && glob.word() == W_GLOBAL_FN
            && lp.k == K::P(b'(')
            && rp.k == K::P(b')')
        {
            self.push_cand(Cand {
                template: Template::TestGlobalAlloc,
                range: Span::new(alloc_tok.start, rp.end),
                arg: None,
                plan: Plan::None,
            });
        }
    }

    /// Flags `extern crate std;` inside test-gated items (`#[cfg(test)] extern crate std;`).
    fn test_extern_std(&mut self, i: usize, extern_tok: Tok) {
        if !self.test_at(extern_tok.start).meets(TestBits::ANY) {
            return;
        }
        let (Some(krate), Some(std_tok)) = (self.tok(i + 1), self.tok(i + 2)) else { return };
        if krate.k == K::Ident
            && krate.word() == W_CRATE
            && std_tok.k == K::Ident
            && std_tok.word() == W_STD
        {
            self.push_cand(Cand {
                template: Template::TestExternStd,
                range: Span::new(extern_tok.start, std_tok.end),
                arg: None,
                plan: Plan::None,
            });
        }
    }

    // ---- allocs' hatch ------------------------------------------------------------------

    /// allocs.rs's `keeps`: a line comment with `// alloc: <reason>`, the reason not empty.
    fn alloc_comment(&mut self, start: u32, end: u32) {
        let comment = &self.text[crate::index(start)..crate::index(end)];
        let mut rest = comment;
        // Bounded: each turn moves past one `//`.
        while let Some(at) = rest.find("//") {
            rest = &rest[at + 2..];
            let reason = rest.trim_start().strip_prefix("alloc").and_then(|it| it.strip_prefix(':')).map(str::trim_start);
            if reason.is_some_and(|it| !it.is_empty()) {
                self.push(Template::AllocComment, start, end, None);
                return;
            }
        }
    }

    // ---- the end ------------------------------------------------------------------------

    /// The candidates outside the test code their rule exempts, written out.
    fn emit(&mut self, out: &mut crate::FindingColumns) -> Result<(), LintError> using alloc: Alloc<'_> {
        if self.cands.is_empty() {
            return Ok(());
        }
        let renames = self.rules.renames();
        for c in self.cands.iter() {
            let rule = c.template.rule();
            let exempt = rule.exempt();
            if self.test_at(c.range.start).meets(exempt) {
                continue;
            }
            let args_from = count(out.args.len())?;
            if let Some(arg) = c.arg {
                out.args.try_push(arg)?;
            }
            let args = Run { from: args_from, to: count(out.args.len())? };
            let fixes_from = count(out.fixes.len())?;
            let edits_from = count(out.edits.len())?;
            match c.plan {
                Plan::None => {}
                Plan::Rename { row, name, after } => {
                    let rename = renames[crate::index(row)];
                    out.push_edit(name, rename.new)?;
                    if after != u32::MAX {
                        out.push_edit(Span::new(after, after), rename.suffix)?;
                    }
                }
                Plan::Strip { tokens } => {
                    for token in tokens {
                        out.push_edit(token, "")?;
                    }
                }
                Plan::Replace { range, text } => {
                    out.push_edit(range, text)?;
                }
                Plan::ReplaceAndDelete { range, text, delete } => {
                    out.push_edit(range, text)?;
                    out.push_edit(delete, "")?;
                }
                Plan::WrapStartsWith { amp, middle, after_rhs } => {
                    out.push_edit(amp, "")?;
                    out.push_edit(middle, ".starts_with(")?;
                    out.push_edit(Span::new(after_rhs, after_rhs), ")")?;
                }
                Plan::WrapFrom { before_expr, after_expr, as_end, prefix, add_close } => {
                    out.push_edit(Span::new(before_expr, before_expr), prefix)?;
                    out.push_edit(Span::new(after_expr, as_end), if add_close { ")" } else { "" })?;
                }
                Plan::NegateReplace { bang_at, range, text } => {
                    out.push_edit(Span::new(bang_at, bang_at), "!")?;
                    out.push_edit(range, text)?;
                }
                Plan::MoveEffects { delete, at, text } => {
                    out.push_edit(delete, "")?;
                    out.push_edit(Span::new(at, at), fix_text(self.fix_buf.as_slice(), text)?)?;
                }
                Plan::ReplaceBuf { range, text } => {
                    out.push_edit(range, fix_text(self.fix_buf.as_slice(), text)?)?;
                }
            }
            if !matches!(c.plan, Plan::None) {
                let edits = Run { from: edits_from, to: count(out.edits.len())? };
                out.fixes.try_push(Fix { edits })?;
            }
            let fixes = Run { from: fixes_from, to: count(out.fixes.len())? };
            out.list.try_push(Finding { template: c.template, range: c.range, args, fixes })?;
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum Called {
    Bare,
    SelfModule,
    SelfType,
    SelfMethod,
    Other,
}

/// Returns `(prefix_for_parenthesized, prefix_for_bare)` for integer types supporting `From<bool>`.
fn int_from_prefixes(ty: &str) -> Option<(&'static str, &'static str)> {
    match ty {
        "u8" => Some(("u8::from", "u8::from(")),
        "u16" => Some(("u16::from", "u16::from(")),
        "u32" => Some(("u32::from", "u32::from(")),
        "u64" => Some(("u64::from", "u64::from(")),
        "u128" => Some(("u128::from", "u128::from(")),
        "usize" => Some(("usize::from", "usize::from(")),
        "i8" => Some(("i8::from", "i8::from(")),
        "i16" => Some(("i16::from", "i16::from(")),
        "i32" => Some(("i32::from", "i32::from(")),
        "i64" => Some(("i64::from", "i64::from(")),
        "i128" => Some(("i128::from", "i128::from(")),
        "isize" => Some(("isize::from", "isize::from(")),
        _ => None,
    }
}

/// Methods whose return type is unambiguously `bool`.
fn is_bool_method(name: &str) -> bool {
    matches!(
        name,
        "is_some"
            | "is_none"
            | "is_ok"
            | "is_err"
            | "is_empty"
            | "is_ascii"
            | "is_ascii_digit"
            | "is_ascii_alphabetic"
            | "is_ascii_alphanumeric"
            | "is_ascii_whitespace"
            | "is_ascii_hexdigit"
            | "is_sign_positive"
            | "is_sign_negative"
            | "is_nan"
            | "is_infinite"
            | "is_finite"
            | "is_power_of_two"
            | "starts_with"
            | "ends_with"
            | "contains"
    )
}

/// Parses a plain unsigned decimal integer literal (allowing `_` separators and optional
/// `usize`/`u32`/`u64` suffix). Returns `None` for hex/binary/octal or non-decimal tokens.
fn parse_small_uint(s: &str) -> Option<usize> {
    if s.starts_with("0x") || s.starts_with("0X") || s.starts_with("0b") || s.starts_with("0B") || s.starts_with("0o") || s.starts_with("0O") {
        return None;
    }
    let digits = s
        .strip_suffix("usize")
        .or_else(|| s.strip_suffix("u32"))
        .or_else(|| s.strip_suffix("u64"))
        .or_else(|| s.strip_suffix("u16"))
        .or_else(|| s.strip_suffix("u8"))
        .unwrap_or(s);
    if digits.is_empty() {
        return None;
    }
    let mut val = 0usize;
    let mut saw = false;
    for b in digits.bytes() {
        if b == b'_' {
            continue;
        }
        if !b.is_ascii_digit() {
            return None;
        }
        saw = true;
        val = val.checked_mul(10)?.checked_add(usize::from(b - b'0'))?;
    }
    saw.then_some(val)
}

/// Computes the exact byte length of a Rust string or byte-string literal (`"..."`, `b"..."`,
/// `r#"..."#`, `br#"..."#`) when statically decidable. Returns `None` for non-string literals or
/// unrecognized escape sequences.
fn static_str_lit_byte_len(lit: &str) -> Option<usize> {
    let text = lit.strip_prefix('b').unwrap_or(lit);
    let inner = string_contents(text)?;
    let mut len = 0usize;
    visit_literal(inner, text.starts_with('r'), |_, width| {
        len += width;
    })?;
    Some(len)
}

/// Match exactly the opening raw delimiter, including its hash count.
fn string_contents(text: &str) -> Option<&str> {
    let body = if let Some(raw) = text.strip_prefix('r') {
        let (hashes, quoted) = raw.split_at(raw.bytes().take_while(|&b| b == b'#').count());
        quoted.strip_suffix(hashes)?
    } else {
        text
    };
    body.strip_prefix('"')?.strip_suffix('"')
}

/// Walk a literal without allocating. A hex escape occupies one byte even
/// when its value in a byte string would require two bytes as UTF-8.
fn visit_literal(inner: &str, raw: bool, mut emit: impl FnMut(char, usize)) -> Option<()> {
    let mut chars = inner.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\r' && chars.peek() == Some(&'\n') {
            continue;
        }
        if raw || c != '\\' {
            emit(c, c.len_utf8());
            continue;
        }
        let escaped = match chars.next()? {
            'n' => '\n',
            't' => '\t',
            'r' => '\r',
            '0' => '\0',
            c @ ('\\' | '"' | '\'') => c,
            'x' => {
                let hi = chars.next()?.to_digit(16)?;
                let lo = chars.next()?.to_digit(16)?;
                emit(char::from_u32(hi * 16 + lo)?, 1);
                continue;
            }
            'u' => {
                if chars.next()? != '{' { return None; }
                let mut value = 0u32;
                let mut digits = 0;
                loop {
                    let next = chars.next()?;
                    if next == '}' { break; }
                    if next == '_' && digits != 0 { continue; }
                    if digits == 6 { return None; }
                    value = value * 16 + next.to_digit(16)?;
                    digits += 1;
                }
                if digits == 0 { return None; }
                char::from_u32(value)?
            }
            newline @ ('\n' | '\r') => {
                if newline == '\r' && chars.next()? != '\n' { return None; }
                while chars.peek().is_some_and(|c| c.is_ascii_whitespace()) {
                    chars.next();
                }
                continue;
            }
            _ => return None,
        };
        emit(escaped, escaped.len_utf8());
    }
    Some(())
}

/// A type name that holds interior state: a cell (`Cell`, `RefCell`, `UnsafeCell`, `OnceCell`,
/// `LazyCell`), a lock (`Mutex`, `RwLock`, `OnceLock`, `LazyLock`, any `..Lock`), an atomic,
/// a once or lazy value, a condition variable. scripts/src/bin/ambient/sansio.rs's `statics`
/// column reads the same names.
fn stateful(word: &str) -> bool {
    word.starts_with("Atomic")
        || word.ends_with("Cell")
        || word.ends_with("Lock")
        || matches!(word, "Mutex" | "Condvar" | "Lazy" | "Once" | "Barrier")
}

/// SWAR lane-equal test: sets bit 7 (`0x80`) of every lane in `w` equal to `byte`.
#[inline(always)]
const fn swar_eq_byte(w: u64, byte: u8) -> u64 {
    let x = w ^ u64::from_ne_bytes([byte; 8]);
    // A subtract-one zero-byte test borrows across lanes, classifying
    // a '!' immediately after a space as another space. Mask off each high
    // bit before adding so no lane can carry into its neighbour.
    const LOW: u64 = 0x7f7f_7f7f_7f7f_7f7f;
    !(((x & LOW) + LOW) | x | LOW)
}

/// True when an inter-hole run contains only ASCII whitespace and line comments.
///
/// Uses an 8-byte SWAR fast path to skip runs of ASCII whitespace (` `, `\n`, `\r`, `\t`)
/// branchlessly before falling back to comment skipping or scalar tail bytes.
#[inline]
fn is_ignorable_gap(bytes: &[u8]) -> bool {
    const ALL_HIGH: u64 = 0x8080_8080_8080_8080;
    let len = bytes.len();
    let mut i = 0usize;
    // Bounded: each turn advances `i` by 1..=8 bytes (or past a full `//` line comment).
    while i < len {
        while i + 8 <= len {
            let chunk: [u8; 8] = [
                bytes[i],
                bytes[i + 1],
                bytes[i + 2],
                bytes[i + 3],
                bytes[i + 4],
                bytes[i + 5],
                bytes[i + 6],
                bytes[i + 7],
            ];
            let w = u64::from_le_bytes(chunk);
            if w == 0x2020_2020_2020_2020 {
                i += 8;
                continue;
            }
            let ws = swar_eq_byte(w, b' ')
                | swar_eq_byte(w, b'\n')
                | swar_eq_byte(w, b'\r')
                | swar_eq_byte(w, b'\t');
            if ws == ALL_HIGH {
                i += 8;
                continue;
            }
            let non_ws = !ws & ALL_HIGH;
            i += crate::index(non_ws.trailing_zeros() >> 3);
            break;
        }
        if i >= len {
            break;
        }
        match bytes[i] {
            b' ' | b'\n' | b'\r' | b'\t' => i += 1,
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                match memchr(b'\n', &bytes[i + 2..]) {
                    Some(nl) => i += 2 + nl + 1,
                    None => return true,
                }
            }
            _ => return false,
        }
    }
    true
}

/// A string literal's text (`"x"`, `r"x"`, `r#"x"#`) has something in it but whitespace: a
/// `lock_exception`'s `why` or a `blaze::trust`'s `reason`. A byte or C string, or a char, is
/// not one.
pub(crate) fn says_something(literal: &str) -> bool {
    let Some(inner) = string_contents(literal) else { return false };
    let mut meaningful = false;
    visit_literal(inner, literal.starts_with('r'), |c, _| {
        meaningful |= !c.is_whitespace() && !c.is_control();
    }).is_some() && meaningful
}

// ---- marks and attributes, on text ------------------------------------------------------

/// clones.rs's `// clone:` mark on `line`, and what its words say.
fn clone_mark(line: &str) -> Option<Mark> {
    let at = line.find(CLONE_MARK)?;
    let why = line[at + CLONE_MARK.len()..].trim();
    let says = |words: &[&str], phrases: &[&str]| {
        why.split(|c: char| !c.is_ascii_alphanumeric())
            .filter(|w| !w.is_empty())
            .any(|w| words.iter().any(|it| it.eq_ignore_ascii_case(w)))
            || phrases.iter().any(|p| contains_ignore_case(why, p))
    };
    Some(if says(&HANDLE_WORDS, &HANDLE_PHRASES) {
        Mark::Handle
    } else if says(&ERROR_WORDS, &ERROR_PHRASES) {
        Mark::ErrorPath
    } else if says(&DEEP_WORDS, &[]) {
        Mark::Deep
    } else {
        Mark::Unsorted
    })
}

/// Scan the comment once, consuming whole slash runs even on banner lines.
fn reason_mark(line: &str, label: &[u8], mark: Mark) -> Option<Mark> {
    let mut rest = line;
    while let Some(at) = rest.find("//") {
        rest = rest[at + 2..].trim_start_matches(['/', '!']).trim_start();
        if rest.as_bytes().get(..label.len()).is_some_and(|s| s.eq_ignore_ascii_case(label))
            && rest.get(label.len()..).is_some_and(|s| !s.trim_start().is_empty())
        {
            return Some(mark);
        }
    }
    None
}

fn safety_mark(line: &str) -> Option<Mark> {
    reason_mark(line, b"safety:", Mark::Safety)
}

/// A `// seqcst: <why>` comment on `line` (any case, non-empty reason after `:`).
fn seqcst_mark(line: &str) -> Option<Mark> {
    reason_mark(line, b"seqcst:", Mark::SeqCst)
}

fn contains_ignore_case(text: &str, needle: &str) -> bool {
    let (text, needle) = (text.as_bytes(), needle.as_bytes());
    needle.is_empty() || text.windows(needle.len()).any(|w| w.eq_ignore_ascii_case(needle))
}

#[inline]
fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// allocs.rs's `allowed`: `#!?\[[^\]]*\b(?:allow|expect)\([^\]]*\bblaze::implicit_allocator\b`
/// at the start of `rest`; the attribute's length to its `]`.
fn expects_implicit_allocator(rest: &str) -> Option<usize> {
    let r = rest.strip_prefix('#')?;
    let skip = usize::from(r.starts_with('!'));
    let r = r[skip..].strip_prefix('[')?;
    let close = r.find(']').unwrap_or(r.len());
    let inside = &r[..close];
    let bytes = inside.as_bytes();
    let starts_word = |at: usize| at == 0 || !is_word_byte(bytes[at - 1]);
    let mut opened = None;
    for word in ["allow(", "expect("] {
        let mut from = 0;
        // Bounded: each turn moves past one match.
        while let Some(n) = inside[from..].find(word) {
            let at = from + n;
            if starts_word(at) {
                opened = Some(opened.map_or(at + word.len(), |o: usize| o.min(at + word.len())));
                break;
            }
            from = at + 1;
        }
    }
    let opened = opened?;
    const LINT: &str = "blaze::implicit_allocator";
    let mut from = opened;
    // Bounded: each turn moves past one match.
    while let Some(n) = inside[from..].find(LINT) {
        let at = from + n;
        let end = at + LINT.len();
        if starts_word(at) && bytes.get(end).map_or(true, |b| !is_word_byte(*b)) {
            return Some(1 + skip + 1 + close.min(r.len()) + usize::from(close < r.len()));
        }
        from = at + 1;
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PrimKind {
    Bool,
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
    F32,
    F64,
    Str,
    String,
}

#[derive(Clone, Copy)]
struct Receiver<'u> {
    name: &'u str,
    is_field: bool,
}

#[derive(Clone, Copy)]
struct TypeArgs {
    count: usize,
    first: (usize, usize),
    last: (usize, usize),
}

#[derive(Clone, Copy)]
struct ParsedParam {
    name_span: Span,
    ty_span: Span,
    prim: Option<PrimKind>,
    is_numeric: bool,
}

#[derive(Clone, Copy)]
struct PrimClass {
    kind: Option<PrimKind>,
    is_numeric: bool,
}

impl PrimClass {
    const NONE: PrimClass = PrimClass { kind: None, is_numeric: false };
}

#[inline]
fn classify_primitive(name: &str) -> PrimClass {
    match name {
        "bool" => PrimClass { kind: Some(PrimKind::Bool), is_numeric: false },
        "u8" => PrimClass { kind: Some(PrimKind::U8), is_numeric: true },
        "u16" => PrimClass { kind: Some(PrimKind::U16), is_numeric: true },
        "u32" => PrimClass { kind: Some(PrimKind::U32), is_numeric: true },
        "u64" => PrimClass { kind: Some(PrimKind::U64), is_numeric: true },
        "u128" => PrimClass { kind: Some(PrimKind::U128), is_numeric: true },
        "usize" => PrimClass { kind: Some(PrimKind::Usize), is_numeric: true },
        "i8" => PrimClass { kind: Some(PrimKind::I8), is_numeric: true },
        "i16" => PrimClass { kind: Some(PrimKind::I16), is_numeric: true },
        "i32" => PrimClass { kind: Some(PrimKind::I32), is_numeric: true },
        "i64" => PrimClass { kind: Some(PrimKind::I64), is_numeric: true },
        "i128" => PrimClass { kind: Some(PrimKind::I128), is_numeric: true },
        "isize" => PrimClass { kind: Some(PrimKind::Isize), is_numeric: true },
        "f32" => PrimClass { kind: Some(PrimKind::F32), is_numeric: true },
        "f64" => PrimClass { kind: Some(PrimKind::F64), is_numeric: true },
        "String" => PrimClass { kind: Some(PrimKind::String), is_numeric: false },
        _ => PrimClass::NONE,
    }
}

/// Well-known symmetric/coordinate/range parameter pairs where adjacent identical primitives are
/// idiomatic rather than a swappable-parameter defect.
#[inline]
fn is_symmetric_param_pair(a: &str, b: &str) -> bool {
    matches!(
        (a, b),
        ("x", "y")
            | ("y", "z")
            | ("z", "w")
            | ("a", "b")
            | ("b", "c")
            | ("lhs", "rhs")
            | ("left", "right")
            | ("lo", "hi")
            | ("low", "high")
            | ("min", "max")
            | ("start", "end")
            | ("from", "to")
            | ("first", "last")
            | ("row", "col")
            | ("width", "height")
            | ("w", "h")
            | ("r", "g")
            | ("g", "b")
            | ("b", "a")
            | ("u", "v")
            | ("dx", "dy")
            | ("p", "q")
    )
}

/// Whether a numeric parameter's name encodes a physical unit, time unit, or entity identity that
/// should be a zero-cost newtype (`struct TimeoutNs(u64)`, `struct BlockId(u32)`, ...).
#[inline]
fn carries_primitive_meaning(name: &str) -> bool {
    if matches!(name, "timeout" | "deadline" | "duration" | "port" | "pid" | "fd") {
        return true;
    }
    const SUFFIXES: &[&str] = &[
        "_ns", "_us", "_ms", "_sec", "_secs", "_bytes", "_kib", "_mib", "_gib", "_hz", "_deg",
        "_rad", "_id", "_pid", "_fd", "_port",
    ];
    let mut idx = 0;
    while idx < SUFFIXES.len() {
        let suf = SUFFIXES[idx];
        if name.len() > suf.len() && name.ends_with(suf) {
            return true;
        }
        idx += 1;
    }
    false
}

/// Strips optional `b`/`c`/`r` prefix, raw `#` delimiters, and outer `"` quotes from a
/// string-like literal token, returning its inner text (or `None` for char literals, etc.).
#[inline]
fn unquote_string_literal(lit: &str) -> Option<&str> {
    string_contents(lit.strip_prefix('b').or_else(|| lit.strip_prefix('c')).unwrap_or(lit))
}

/// True when `inner` names the macOS `sandbox-exec` binary directly (bare or `/usr/bin/`).
#[inline]
fn is_sandbox_exec_program(inner: &str) -> bool {
    let base = inner.strip_prefix("/usr/bin/").unwrap_or(inner);
    base.len() == 12 && base.starts_with("sandbox-") && base.ends_with("exec")
}

fn fix_text(buf: &[u8], text: Run) -> Result<&str, LintError> {
    let bytes = buf.get(text.range()).ok_or(LintError::BadFixRange { text, len: buf.len() })?;
    core::str::from_utf8(bytes).map_err(|cause| LintError::BadFixUtf8 { text, cause })
}

#[cfg(test)]
mod tests {
    use crate::{Findings, Rule, RuleSet, Scope, TestBits, Unit, lint};

    #[test]
    fn fix_text_distinguishes_bad_ranges_from_split_characters() {
        use crate::{LintError, Run};

        let buf = "abé".as_bytes();
        let text = Run { from: 1, to: 3 };
        let Err(LintError::BadFixUtf8 { text: rejected, cause }) = super::fix_text(buf, text) else {
            panic!("expected an incomplete UTF-8 sequence");
        };
        assert_eq!(rejected, text);
        assert_eq!(cause.valid_up_to(), 1);
        assert_eq!(cause.error_len(), None);
        let past = Run { from: 1, to: 5 };
        assert_eq!(super::fix_text(buf, past), Err(LintError::BadFixRange { text: past, len: 4 }));
        assert_eq!(super::fix_text(buf, Run { from: 1, to: 4 }), Ok("bé"));
    }

    #[test]
    fn invalid_public_ranges_select_nothing() {
        use crate::{Finding, Fix, Run, Span, Template};

        let reversed = Span::new(2, 1);
        assert!(reversed.is_empty());
        assert_eq!(reversed.len(), 0);
        assert_eq!(reversed.of("abc"), "");
        assert_eq!(Span::new(1, 2).of("é"), "");
        assert_eq!(Span::new(0, 2).of("é"), "é");
        assert_eq!(Span::new(0, u32::MAX).of("abc"), "");

        let args = Run { from: 1, to: 0 };
        let fixes = Run { from: 0, to: u32::MAX };
        assert!(args.is_empty());
        assert_eq!(args.len(), 0);
        let finding = Finding { template: Template::StopExpect, range: reversed, args, fixes };
        let out = Findings::new_in(blaze_own::testing::heap().alloc());
        assert!(out.args_of(&finding).is_empty());
        assert!(out.fixes_of(&finding).is_empty());
        assert!(out.edits_of(&Fix { edits: fixes }).is_empty());
    }

    #[test]
    fn stops_only_observe_evaluated_production_tokens() {
        for (text, count) in [
            ("fn f() { stringify!(a[i], panic!(), todo!(), x.expect(msg)); todo!(); }", 1),
            ("#[tool(a[i], panic!(), x.expect(msg))] fn f() { a[i]; }", 1),
            ("#[cfg(all(unix, all(test, debug_assertions)))] fn f() { panic!(); }", 0),
            ("#[cfg(test)] fn f() / {block} { panic!(); } fn g() { todo!(); }", 1),
            ("#[cfg(all(unix, any(test, debug_assertions)))] fn f() { panic!(); }", 1),
            ("mod m { #![cfg(test)] fn f() { panic!() } } fn g() { panic!() }", 1),
        ] {
            let alloc = blaze_own::testing::heap().alloc();
            let mut out = Findings::new_in(alloc);
            let unit = Unit { text, holes: &[], scope: Scope::file(TestBits::NONE, false, false) };
            let rules = RuleSet::only(&[Rule::Stops]);
            let Ok(_) = lint(&rules, &unit, alloc, &mut out) else { panic!("lint failed") };
            assert_eq!(out.list.len(), count, "{text}");
        }
    }

    #[test]
    fn generic_argument_comma_does_not_authorize_prefix_fix() {
        let text = "fn f(xs: &[u8]) -> bool { xs.get(..2) == Some(&[value::<A, B>()]) }";
        let alloc = blaze_own::testing::heap().alloc();
        let mut out = Findings::new_in(alloc);
        let unit = Unit { text, holes: &[], scope: Scope::file(TestBits::NONE, false, false) };
        let Ok(_) = lint(&RuleSet::only(&[Rule::MagicSliceLen]), &unit, alloc, &mut out) else { panic!("lint failed") };
        assert_eq!(out.list.len(), 1);
        assert!(out.list[0].fixes.is_empty());
    }

    #[test]
    fn trust_requires_decoded_nonblank_text() {
        assert!(!super::says_something(r#""\n\t\x20\u{2002}""#));
        assert!(super::says_something(r#""\u{3b1}""#));
        assert!(super::says_something(r##"r#"\n"#"##));
        assert!(!super::says_something(r##"r#"missing hash""##));
        assert_eq!(super::static_str_lit_byte_len(r#""\u{3b1}\x20""#), Some(3));
    }

    #[test]
    fn whitespace_probe_has_no_cross_lane_borrow() {
        assert!(!super::is_ignorable_gap(b" !      "));
        assert!(super::is_ignorable_gap(b" \t\r\n    // !"));
    }

    #[test]
    fn only_lexed_line_comments_can_justify_operations() {
        for (text, count) in [
            (r##"fn f() { let s = r#"// SAFETY: é // seqcst: ordering"#; unsafe {} a.load(Ordering::SeqCst); }"##, 2),
            ("fn f() { /* // SAFETY: ok */ unsafe {} }", 1),
            ("fn f() { unsafe {} unsafe {} } // SAFETY:", 2),
            ("fn f() { unsafe {} unsafe {} } // SAFETY: valid", 0),
            ("fn f() { let s = \"// SAFETY: é\"; unsafe {} } // seqcst: valid", 1),
        ] {
            let alloc = blaze_own::testing::heap().alloc();
            let mut out = Findings::new_in(alloc);
            let unit = Unit { text, holes: &[], scope: Scope::file(TestBits::NONE, false, false) };
            let rules = RuleSet::only(&[Rule::UnsafeComment, Rule::SeqCstUnexplained]);
            let Ok(_) = lint(&rules, &unit, alloc, &mut out) else { panic!("lint failed") };
            assert_eq!(out.list.len(), count, "{text}");
        }
    }

    #[test]
    fn frame_context_survives_nested_blocks_and_resets_between_functions() {
        for (rule, text, count) in [
            (Rule::ManualSliceIdioms, "impl S { fn is_empty(&self) -> bool { if x { self.len() == 0 } else { false } } }", 0),
            (Rule::BoolAsInt, "const fn f() { g(); { let x = true as u8; } } fn h() { let x = true as u8; }", 1),
            (Rule::BoolAsInt, "const A: [u8; 1] = [true as u8]; fn h() { let x = true as u8; }", 1),
            (Rule::BoolAsInt, "static A: [u8; 1] = [true as u8];", 0),
            (Rule::Renamed, "fn f(v: &mut blaze_own::cap::Vec<u8>) { fn h(v: X) {} v.remove(0); }", 1),
            (Rule::UnboundedWait, "fn f() { loop { loop {} break; } loop { g()?; } }", 1),
        ] {
            let alloc = blaze_own::testing::heap().alloc();
            let mut out = Findings::new_in(alloc);
            let unit = Unit { text, holes: &[], scope: Scope::file(TestBits::NONE, false, false) };
            let Ok(_) = lint(&RuleSet::only(&[rule]), &unit, alloc, &mut out) else { panic!("lint failed") };
            assert_eq!(out.list.len(), count, "{text}");
        }
    }

    fn assert_ambient_kinds(text: &str, expected: &[&str]) {
        let alloc = blaze_own::testing::heap().alloc();
        let mut out = Findings::new_in(alloc);
        let unit = Unit { text, holes: &[], scope: Scope::file(TestBits::NONE, false, false) };
        let rules = RuleSet::only(&[Rule::Ambient]);
        let Ok(_) = lint(&rules, &unit, alloc, &mut out) else { panic!("lint failed") };
        assert_eq!(out.list.len(), expected.len(), "finding count for {text:?}");
        for (finding, &kind) in out.list.iter().zip(expected) {
            assert_eq!(finding.template.kind(), kind, "finding kind for {text:?}");
        }
    }

    #[test]
    fn ambient_head_grouped_use_trees() {
        // Prefixed grouped use trees: `alloc`/`std` is a nested path segment, not a root crate.
        for clean in [
            "use core::{alloc::Allocator, fmt};",
            "use core::{fmt, alloc::{Allocator, Layout}};",
            "use core::{fmt::{self, Display}, alloc::Allocator};",
            "use core::{{alloc::Allocator}};",
            "use ::core::{alloc::Allocator, fmt};",
            "use crate::{std::foo, alloc::bar};",
        ] {
            assert_ambient_kinds(clean, &[]);
        }

        // Unprefixed grouped use trees and direct root imports: MUST still be flagged.
        assert_ambient_kinds("use {alloc::vec::Vec};", &["alloc"]);
        assert_ambient_kinds("use {core::fmt, alloc::vec::Vec};", &["alloc"]);
        assert_ambient_kinds("use ::{alloc::vec::Vec};", &["alloc"]);
        assert_ambient_kinds("use alloc::vec::Vec;", &["alloc"]);
        assert_ambient_kinds("use ::alloc::vec::Vec;", &["alloc"]);
        assert_ambient_kinds("use {core::{alloc::Allocator}, alloc::vec::Vec};", &["alloc"]);
        assert_ambient_kinds("use std::{alloc::Allocator, fmt};", &["std"]);
        assert_ambient_kinds("fn f() { std::mem::take(x); }", &["std"]);
    }
}
