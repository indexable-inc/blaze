//! The evaluator on real code (rule 82): every constant of the given source trees that the
//! evaluator can reach without naming generics, through the driver's path: ZIR (macros
//! expanded by name), `to_typeck`, the checker, then `value_of` in a `Settle` loop.
//!
//! `census <dir>...` (the example `census` of blaze-consteval, built in release), each `<dir>`
//! a crate (its `src` is walked) or a directory of `.rs` files, beneath the folder it starts in
//! (`src`, granted read only; `.` is that folder itself). `CENSUS_SHOW=<text>` prints every
//! site whose cause holds the text.
//!
//! Each file is its own world: its non-generic structs, enums, fns, consts and statics,
//! declared by their bare names, with no `use`, no module paths, no prelude and no impl
//! selection (the cross-crate resolver, blaze-scope, is not driven here yet). A constant that
//! needs any of those stops at the check and is counted by its cause, so the table separates
//! what the evaluator refuses from what the world in front of it lacks.
//!
//! Prints: sites by kind, evaluated and refused, the refusals by stage and cause with counts
//! and one location each, and the time.

#![forbid(unsafe_code)]
#![feature(allocator_api, macro_attr)]

use core::time::Duration;

use blaze_consteval::fixture::{Skip, Value, World};
use blaze_expand::{
    DefAt, DefSite, ExpandCx, Export, HostAsk, HostError, HostWhy, IncludeAs, Included, LocalInner, MacroDefinition,
    NestedKind, Place, PlaceOf, Prepared, ProcCall, Produced, TokenStream, find_calls, lex, prepare,
};
use blaze_hash::{HashMap, HashSet};
use blaze_id::CrateItemKey;
use blaze_ids::ContentId;
use blaze_zir::body::by_name::ByName;
use blaze_zir::body::{
    BodyCall, BodyOut, CallInput, Cfg, CfgAnswer, Edition, Expand, Expansion, Expansions,
    InputMarks, NoModule, ZirBody, ZirBodyView, head, lower_anon_const_expanding,
};
use blaze_zir::{Bodies, ZirFile, ZirView, outline_auto_extensions};
use blaze_own::{Alloc, BTreeMap, DropWith, LinearGuard};
use blaze_own::cap::{String, Vec};
use blaze_surface::{ItemDetail, Range};
use blaze_typeck::{ItemKey, Mutbl, PNode, UintTy};
use bstd::{
    Cx,
    args::Args,
    clock::{Clock, Instant},
    entry::Error,
    env::{Env, VarName},
    fs::{Dir, EntryKind, ReadOnly},
    mem::Heap,
    out::{Out, OutError},
    path::Path,
};

/// A 64-bit little-endian macOS host's cfg.
struct Host;

impl Cfg for Host {
    fn atom(&mut self, name: &str, value: Option<&str>) -> CfgAnswer {
        let yes = match (name, value) {
            ("unix" | "target_thread_local", None) => true,
            ("target_os", Some(os)) => os == "macos",
            ("target_family", Some(f)) => f == "unix",
            ("target_arch", Some(a)) => a == "aarch64",
            ("target_pointer_width", Some(w)) => w == "64",
            ("target_endian", Some(e)) => e == "little",
            ("panic", Some(p)) => p == "unwind",
            ("target_has_atomic" | "target_has_atomic_load_store" | "target_has_atomic_equal_alignment", _) => true,
            _ => false,
        };
        if yes { CfgAnswer::Yes } else { CfgAnswer::No }
    }
}

// The expander's host; definitions are resolved by ZIR's body expander by name.
struct NoHost;

impl ExpandCx for NoHost {
    fn env(&self, _: &str) -> Result<Option<&str>, HostError> {
        Ok(None)
    }
    fn cfg(&self, _: &TokenStream<'_>) -> Result<bool, HostError> {
        Err(HostError { ask: HostAsk::Cfg, why: HostWhy::Refused })
    }
    fn include(&self, _: &str, _: IncludeAs) -> Result<Included<'_>, HostError> {
        Ok(Included::Missing)
    }
    fn place(&self, _: PlaceOf) -> Result<Place<'_>, HostError> {
        Err(HostError { ask: HostAsk::Place, why: HostWhy::Refused })
    }
    fn run_proc_macro<'a>(&self, _: &MacroDefinition<'_>, _: ProcCall<'_>, _: Alloc<'a>) -> Result<Produced<'a>, HostError> {
        Err(HostError { ask: HostAsk::ProcMacro, why: HostWhy::Refused })
    }
}

fn def_at() -> DefAt {
    DefAt {
        site: DefSite { krate: CrateItemKey(ContentId([1; 32])), module: None },
        edition: Edition::E2024,
        export: Export::Exported,
        local_inner: LocalInner::No,
        transparency: None,
    }
}

fn guarded<T: DropWith<Alloc<'static>>>(#[blaze::consumes] value: T) -> LinearGuard<T, impl FnOnce(T)>
using alloc: Alloc<'static>
{
    LinearGuard::new(value, move |v: T| v.drop_with(alloc))
}

struct Writer<'s>(&'s mut String, Alloc<'static>);

impl core::fmt::Write for Writer<'_> {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        with alloc = self.1 { self.0.push_str(text) };
        Ok(())
    }
}

fn render(args: core::fmt::Arguments<'_>) -> String using alloc: Alloc<'static> {
    let mut text = guarded(String::new());
    core::fmt::write(&mut Writer(&mut text, alloc), args).expect("census formatting failed");
    LinearGuard::dismiss(text)
}

/// Each text's tokens (a text that does not lex has none): what the definitions borrow.
fn streams(texts: &[String]) -> Vec<TokenStream<'static>> using alloc: Alloc<'static> {
    let mut streams = guarded(Vec::new());
    for text in texts {
        if let Ok(stream) = lex(text, Edition::E2024, alloc) {
            streams.push(stream);
        }
    }
    LinearGuard::dismiss(streams)
}

/// Every `macro_rules!` and `macro` definition of `streams`, by the name it is called by.
fn definitions<'s>(streams: &'s [TokenStream<'static>]) -> Vec<(&'s str, MacroDefinition<'static>)> using alloc: Alloc<'static> {
    let mut defs = guarded(Vec::new());
    for stream in streams {
        let Ok(found) = find_calls(stream, alloc) else { continue };
        for call in found.iter() {
            let Some(name_at) = call.name else { continue };
            let inner = call.inner();
            let Ok(body) = stream.copy_in(inner.start as usize..inner.end as usize, alloc) else { continue };
            let def = match call.kind {
                NestedKind::MacroRules => MacroDefinition::rules(body, def_at()),
                NestedKind::Macro2 => {
                    let params = match call.params {
                        None => None,
                        Some(p) => match stream.copy_in(p.start as usize + 1..p.end as usize - 1, alloc) {
                            Ok(params) => Some(params),
                            Err(_) => continue,
                        },
                    };
                    MacroDefinition::macro2(params, body, def_at())
                }
                NestedKind::FnLike => continue,
            };
            defs.push((stream.text_at(name_at as usize), def));
        }
    }
    LinearGuard::dismiss(defs)
}

/// The definitions that prepare, by name: the rules `ByName` expands by.
fn prepared<'d>(defs: &'d [(&'d str, MacroDefinition<'static>)]) -> Vec<(&'d str, Prepared<'d>)> using alloc: Alloc<'static> {
    let mut rules = guarded(Vec::new());
    rules.extend_from_iter(defs.iter().filter_map(|(name, def)| prepare(def).ok().map(|p| (*name, p))));
    LinearGuard::dismiss(rules)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum What {
    Signature,
    Body,
    AnonConst(Range),
}

/// One lowering and the text the census can use to interpret its ranges.
struct Rec<'z> {
    /// The item's outline entry, by the text it is of and its index.
    id: (usize, u32),
    parent: Option<(usize, u32)>,
    from_file: bool,
    /// The item's start in the file (a file item), for the printed location.
    start: u32,
    detail: ItemDetail,
    name: &'z str,
    what: What,
    /// Signature or body columns borrowing a source file retained for this census world.
    lowered: Option<ZirBody<'static, 'z>>,
    /// The lowering met a cfg atom not answered.
    need: bool,
    text: String,
    /// The first unhandled form's kind, if any.
    unhandled: Option<String>,
}

impl DropWith<Alloc<'static>> for Rec<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'static>) {
        let _unhandled = LinearGuard::new(self.unhandled, move |v: Option<String>| v.drop_with(alloc));
        self.text.drop_with(alloc);
    }
}

struct Keep<'z> {
    recs: Vec<Rec<'z>>,
    /// Each macro call the expander refused, printed once the file is lowered.
    refused: Vec<String>,
}

/// Match a surface row to its cursor by byte range. The surface directory can
/// contain error rows that have no corresponding ZIR item.
fn cursor_index(zir: ZirView<'_>, range: Range) -> Option<usize> {
    let first = zir.item_file_starts.partition_point(|&start| start < range.start);
    (first..zir.item_file_starts.len())
        .take_while(|&index| zir.item_file_starts[index] == range.start)
        .find(|&index| zir.item_source_range(index).is_some_and(|item| item.end == range.end))
}

/// Keep every source alive while the census borrows its ZIR bodies. Item expansions are
/// bounded independently of body expansion and use the same by-name resolver and cfg set.
fn sources(text: &str, expand: &mut dyn Expand, refused: &mut Vec<String>)
    -> Result<Vec<ZirFile>, blaze_zir::ParseError> using alloc: Alloc<'static>
{
    let mut files = LinearGuard::new(Vec::with_capacity(1), move |v: Vec<ZirFile>| v.drop_with_alloc_elems(alloc));
    let first = outline_auto_extensions(text, blaze_zir::Edition::CURRENT, Bodies::Parsed, alloc)?;
    files.push(first);
    let mut depths = guarded(Vec::new());
    depths.push(0u32);
    let mut next = 0;
    while next < files.len() {
        let zir = files[next].view();
        let mut added = LinearGuard::new(Vec::new(), move |v: Vec<ZirFile>| v.drop_with_alloc_elems(alloc));
        let mut past = 0;
        for (surface_index, item) in zir.outline().surface_items().enumerate() {
            if surface_index < past {
                continue;
            }
            let Some(index) = cursor_index(zir, item.range) else { continue };
            // A disabled module, impl, trait or item suppresses all its descendants.
            if zir.item_flags[index] & blaze_zir::item_flags::CFG_GATED != 0 {
                let live = zir.lower_item_signature(index, &mut Host, alloc).ok().is_some_and(|s| !s.view().cfg_out());
                if !live {
                    past = item.end.0 as usize;
                    continue;
                }
            }
            let ItemDetail::MacroCall { path: Some(path), input: Some(input) } = item.detail else { continue };
            let text = zir.item_source_text(index).expect("ZIR macro directory item");
            let path = path.of(text);
            if depths[next] >= blaze_zir::body::EXPANSION_DEPTH || files.len() + added.len() >= blaze_zir::body::EXPANSION_BUDGET as usize {
                refused.reserve(1);
                refused.push(render(format_args!("macro call refused: {path}: expansion bound")));
                continue;
            }
            let item_len = u32::try_from(text.len()).expect("ZIR item spans use u32 offsets");
            let range = Range::new(0, item_len);
            let call = BodyCall {
                path, path_mark: None, input: CallInput::Text(input.of(text)), input_marks: InputMarks::NONE,
                range, written: range, fragment: blaze_expand::Fragment::Items, edition: Edition::E2024,
                locals: &[], expansions: Expansions { text, item_len, starts: &[], calls: &[] },
            };
            expand.begin_body();
            let mut out = BodyOut::new_in(alloc);
            match expand.expand_body(call, &mut Host, &mut out) {
                Expansion::Expanded => {
                    let mut rendered = guarded(String::new());
                    for word in &out.words.words {
                        if word.space_before && !rendered.is_empty() {
                            rendered.push(' ');
                        }
                        rendered.push_str(&out.words.text[word.text.0 as usize..word.text.1 as usize]);
                    }
                    added.reserve(1);
                    match outline_auto_extensions(&rendered, blaze_zir::Edition::CURRENT, Bodies::Parsed, alloc) {
                        Ok(file) => added.push(file),
                        Err(why) => {
                            refused.reserve(1);
                            refused.push(render(format_args!("macro call refused: {path}: {why:?}")));
                        }
                    }
                }
                why @ (Expansion::Unsupported | Expansion::Failed) => {
                    refused.reserve(1);
                    refused.push(render(format_args!("macro call refused: {path}: {why:?}")));
                }
            }
        }
        let depth = depths[next] + 1;
        files.reserve(added.len());
        depths.reserve(added.len());
        added.reverse();
        while let Some(file) = added.pop() {
            files.push(file);
            depths.push(depth);
        }
        next += 1;
    }
    Ok(LinearGuard::dismiss(files))
}

impl<'z> Keep<'z> {
    fn record(
        &mut self,
        source: usize,
        from_file: bool,
        index: usize,
        item: blaze_surface::FileItem<'z>,
        what: What,
        text: &str,
        view: Option<&ZirBodyView<'_>>,
    ) -> usize using alloc: Alloc<'static> {
        self.recs.reserve(1);
        let text = guarded(String::from_str(text));
        let unhandled = view.and_then(|v| v.unhandled().next()).map(|u| render(format_args!("{:?} ({:?})", blaze_zir::syntax_kind(u.syntax), u.why)));
        let at = self.recs.len();
        self.recs.push(Rec {
            id: (source, u32::try_from(index).expect("surface item indices fit u32")),
            parent: item.item.parent.map(|p| (source, p.0)),
            from_file,
            start: item.item.range.start,
            detail: item.item.detail,
            name: item.name,
            what,
            lowered: None,
            need: view.is_none(),
            text: LinearGuard::dismiss(text),
            unhandled,
        });
        at
    }

    fn collect(&mut self, source: usize, from_file: bool, zir: ZirView<'z>, expand: &mut dyn Expand) using alloc: Alloc<'static> {
        let mut past = 0;
        for (surface_index, item) in zir.outline().surface_items().enumerate() {
            if surface_index < past || matches!(item.detail, ItemDetail::Field { .. } | ItemDetail::Variant { .. }
                | ItemDetail::Use { .. } | ItemDetail::ExternCrate { .. } | ItemDetail::MacroRules { .. }
                | ItemDetail::MacroDef | ItemDetail::MacroCall { .. } | ItemDetail::Error | ItemDetail::Unhandled { .. }) {
                continue;
            }
            let Some(index) = cursor_index(zir, item.range) else {
                self.refused.reserve(1);
                self.refused.push(render(format_args!("surface row has no ZIR cursor: {}", item.name)));
                continue;
            };
            let text = zir.item_source_text(index).expect("ZIR directory item");
            let sig = zir.lower_item_signature(index, &mut Host, alloc).ok();
            let live = sig.as_ref().is_some_and(|s| !s.view().cfg_out());
            let at = self.record(source, from_file, surface_index, item, What::Signature, text, sig.as_ref().map(ZirBody::view).as_ref());
            let mut consts = LinearGuard::new(Vec::new(), move |v: Vec<(Range, String)>| {
                v.drop_with_fn(alloc, |(_, text)| text.drop_with(alloc));
            });
            if let Some(sig) = &sig {
                queue_consts(&sig.view(), &mut consts);
            }
            self.recs[at].lowered = sig;
            if !live {
                past = item.end.0 as usize;
                continue;
            }
            if item.body.is_some() && matches!(item.detail, ItemDetail::Fn { .. } | ItemDetail::Const { .. } | ItemDetail::Static { .. }) {
                let body = zir.lower_item_body_expanding(index, &mut Host, &mut NoModule, expand, alloc).ok();
                let at = self.record(source, from_file, surface_index, item, What::Body, text, body.as_ref().map(ZirBody::view).as_ref());
                if let Some(body) = &body {
                    queue_consts(&body.view(), &mut consts);
                }
                self.recs[at].lowered = body;
            }
            while let Some((range, text)) = consts.pop() {
                let text = guarded(text);
                let body = lower_anon_const_expanding(&text, range, Edition::E2024, &mut Host, &mut NoModule, expand, alloc).ok();
                self.record(source, from_file, surface_index, item, What::AnonConst(range), &text, body.as_ref().map(ZirBody::view).as_ref());
                if let Some(body) = body {
                    queue_consts(&body.view(), &mut consts);
                }
            }
        }
    }
}

fn queue_consts(view: &ZirBodyView<'_>, consts: &mut Vec<(Range, String)>) using alloc: Alloc<'static> {
    let expanded = view.expanded_text().expect("ZIR expansion text is UTF-8");
    for range in view.consts() {
        consts.reserve(1);
        let mut text = guarded(String::from_str(view.item()));
        if range.in_expansion() {
            text.push_str(expanded);
        }
        consts.push((range.raw(), LinearGuard::dismiss(text)));
    }
}

/// A site's refusal: the stage, the cause and the cause's owner.
type Why = (&'static str, String, &'static str);

/// A site's outcome: `Ok` evaluated, or why not.
type Verdict = Result<(), Why>;

fn skip(s: &Skip) -> Why using alloc: Alloc<'static> {
    let said = |text: &str| String::from_str(text);
    match s {
        Skip::Open => ("lower", said("a malformed ZIR row or text range"), "expansion lane"),
        Skip::Generic => ("world", said("a generic item (no instantiation named)"), "census world"),
        Skip::Signature(what) => ("world", render(format_args!("signature: {what}")), "census world"),
        Skip::Convert(blaze_typeck::zir::Refused::Form { what, .. }) => ("convert", said(what), "names (blaze-scope)"),
        Skip::Convert(other) => ("convert", render(format_args!("{other:?}")), "expansion lane"),
        Skip::Duplicate => ("world", said("a name declared twice in the file"), "census world"),
        Skip::Check(e) => ("check", render(format_args!("{e}")), "checker"),
        Skip::WorldMissed => ("check", said("the world could not answer the checker"), "names (blaze-scope)"),
        Skip::Diag(code, _) => ("check", render(format_args!("{code:?}")), "names (blaze-scope)"),
    }
}

fn refusal_name(r: &blaze_consteval::Refusal<'_>) -> String using alloc: Alloc<'static> {
    let s = guarded(render(format_args!("{r:?}")));
    let end = s.find([' ', '{', '(']).unwrap_or(s.len());
    if let blaze_consteval::Refusal::Missing { what, .. } | blaze_consteval::Refusal::Unsupported { what } | blaze_consteval::Refusal::Malformed { what } = r {
        return render(format_args!("{}: {what}", &s[..end]));
    }
    String::from_str(&s[..end])
}

struct Row {
    count: u64,
    owner: &'static str,
    example: String,
}

/// The source files of tree `tree` (`None`: the folder `src` is itself), number `at`: its
/// `src` folder's when it has one, else its own, at any depth.
fn walk(
    cx: &Cx,
    src: &Dir<ReadOnly>,
    tree: Option<&Path>,
    at: usize,
    out: &mut Vec<(usize, String)>,
) -> Result<(), Error> using alloc: Alloc<'static> {
    let below = match tree {
        Some(t) => t.join(&bstd::path!("src")),
        None => bstd::path!("src"),
    };
    let root = match src.stat(cx, &below)? {
        Some(meta) if meta.dir => Some(below),
        Some(_) | None => tree.cloned(),
    };
    let mut stack = guarded(Vec::new());
    stack.push(root);
    while let Some(folder) = stack.pop() {
        let listed = match &folder {
            Some(path) => match src.entries(cx, path)? {
                Some(listed) => listed,
                None => {
                    let message = guarded(render(format_args!("census: {} is not there", path.as_str())));
                    return Err(Error::new(message.as_str()));
                }
            },
            None => src.own_entries(cx)?,
        };
        for i in 0..listed.len() {
            match listed.kind(i) {
                EntryKind::Dir => stack.push(Some(listed.path(i)?)),
                EntryKind::File if listed.name(i).ends_with(".rs") => {
                    out.reserve(1);
                    out.push((at, String::from_str(listed.path(i)?.as_str())));
                }
                EntryKind::File | EntryKind::Link | EntryKind::Other | EntryKind::Gone | EntryKind::Unknown => {}
            }
        }
    }
    Ok(())
}

fn line_of(text: &str, at: u32) -> usize {
    text.as_bytes().iter().take(at as usize).filter(|&&b| b == b'\n').count() + 1
}

/// `file` (of tree `tree`) as printed: the tree's last part, then the path within the tree.
fn shown_path(tree: &str, file: &str) -> String using alloc: Alloc<'static> {
    if tree == "." {
        return String::from_str(file);
    }
    let name = tree.rsplit('/').next().unwrap_or(tree);
    let rest = file.strip_prefix(tree).and_then(|r| r.strip_prefix('/')).unwrap_or(file);
    render(format_args!("{name}/{rest}"))
}

/// The time from `from` to now on the monotonic clock.
fn since(clock: &Clock, from: Instant) -> Duration {
    clock.now().since(from).expect("the monotonic clock does not go back")
}

#[bstd::main(src = dir("."), env(CENSUS_SHOW))]
fn main(cx: &Cx, out: Out, args: Args, clock: Clock, heap: Heap, src: Dir<ReadOnly>, env: Env) -> Result<(), Error> {
    with alloc = heap.alloc() { census(cx, out, args, clock, src, env) }
}

fn census(cx: &Cx, out: Out, args: Args, clock: Clock, src: Dir<ReadOnly>, env: Env)
    -> Result<(), Error> using alloc: Alloc<'static>
{
    let mut trees = guarded(Vec::new());
    trees.extend_from_iter(args.each().skip(1));
    if trees.is_empty() {
        return Err(Error::new("usage: census <crate or source dir>... (each beneath the folder it starts in)"));
    }
    let mut files = LinearGuard::new(Vec::new(), move |v: Vec<(usize, String)>| {
        v.drop_with_fn(alloc, |(_, file)| file.drop_with(alloc));
    });
    for (at, &tree) in trees.iter().enumerate() {
        let path = if tree == "." { None } else { Some(Path::new(tree)?) };
        walk(cx, &src, path.as_ref(), at, &mut files)?;
    }
    files.sort_unstable_by(|a, b| a.1.cmp(&b.1));
    let mut texts = LinearGuard::new(Vec::with_capacity(files.len()), move |v: Vec<String>| v.drop_with_alloc_elems(alloc));
    let mut held = cx.bytes();
    for (_, file) in files.iter() {
        held.clear();
        src.read_all(cx, &Path::new(file)?, &mut held)?;
        texts.push(String::from_str(core::str::from_utf8(held.as_slice())?));
    }
    let show = env.get(&VarName::new("CENSUS_SHOW")?)?;
    let started = clock.now();
    let streams = guarded(streams(&texts));
    let defs = guarded(definitions(&streams));
    let rules = guarded(prepared(&defs));
    let mut sites: BTreeMap<&'static str, (u64, u64), Alloc<'static>> = BTreeMap::new_in(alloc);
    type Causes = BTreeMap<(&'static str, String), Row, Alloc<'static>>;
    let mut causes = LinearGuard::new(Causes::new_in(alloc), move |rows: Causes| {
        for ((_, cause), row) in rows {
            cause.drop_with(alloc);
            row.example.drop_with(alloc);
        }
    });
    let mut eval_ns = 0u128;
    let mut evals = 0u64;
    for (fi, text) in texts.iter().enumerate() {
        let mut by_name = ByName::new(&rules, def_at(), NoHost, alloc);
        let mut refused = LinearGuard::new(Vec::new(), move |v: Vec<String>| v.drop_with_alloc_elems(alloc));
        let sources = match sources(text, &mut by_name, &mut refused) {
            Ok(sources) => sources,
            Err(why) => {
                out.line(cx, format_args!("file refused before evaluation: {why:?}"))?;
                continue;
            }
        };
        let sources = LinearGuard::new(sources, move |v: Vec<ZirFile>| v.drop_with_alloc_elems(alloc));
        let mut keep = LinearGuard::new(Keep {
            recs: Vec::new(),
            refused: LinearGuard::dismiss(refused),
        }, move |keep: Keep<'_>| {
            let _refused = LinearGuard::new(keep.refused, move |v: Vec<String>| v.drop_with_alloc_elems(alloc));
            keep.recs.drop_with_alloc_elems(alloc);
        });
        for (source, file) in sources.iter().enumerate() {
            keep.collect(source, source == 0, file.view(), &mut by_name);
        }
        for said in keep.refused.iter() {
            out.line(cx, said.as_str())?;
        }
        let recs = keep.recs.as_slice();
        let (tree_at, file) = &files[fi];
        let shown = guarded(shown_path(trees[*tree_at], file));
        let shown = shown.as_str();
        let place = |r: &Rec, snippet: &str| {
            if r.from_file {
                render(format_args!("{shown}:{}  `{snippet}`", line_of(text, r.start)))
            } else {
                render(format_args!("{shown} (in an expansion)  `{snippet}`"))
            }
        };
        let details: HashMap<(usize, u32), ItemDetail, Alloc<'static>> = HashMap::from_iter_in(recs.iter().map(|r| (r.id, r.detail)), alloc);
        // An item inside an impl or a trait is associated: no impl selection here.
        let associated = |r: &Rec| {
            r.parent.and_then(|p| details.get(&p)).is_some_and(|d| matches!(d, ItemDetail::Impl | ItemDetail::Trait))
        };
        let mut w = World::new();
        let mut declared: HashMap<(usize, u32), Result<ItemKey, Skip>, Alloc<'static>> = HashMap::new_in(alloc);
        let mut discs: HashMap<((usize, u32), Range), ItemKey, Alloc<'static>> = HashMap::new_in(alloc);
        // Types first, then values and fns, which name them.
        for pass in 0..2 {
            for r in recs.iter().filter(|r| r.what == What::Signature) {
                let is_type = matches!(r.detail, ItemDetail::Struct | ItemDetail::Enum);
                if is_type != (pass == 0) || associated(r) {
                    continue;
                }
                let Some(body) = &r.lowered else { continue };
                let v = body.view();
                if v.cfg_out() {
                    continue;
                }
                let got = match r.detail {
                    ItemDetail::Struct | ItemDetail::Enum => {
                        w.declare_adt(r.name, r.detail == ItemDetail::Enum, &v).map(|ds| {
                            for (range, k) in ds {
                                discs.insert((r.id, range), k);
                            }
                            ItemKey(0)
                        })
                    }
                    ItemDetail::Const { .. } => w.declare_value(Value::Const, r.name, &v),
                    ItemDetail::Static { .. } => {
                        let m = if v.head[head::FLAGS] & blaze_zir::body::machine::sig::MUT != 0 { Mutbl::Mut } else { Mutbl::Not };
                        w.declare_value(Value::Static(m), r.name, &v)
                    }
                    ItemDetail::Fn { .. } => w.declare_fn(r.name, &v),
                    ItemDetail::Union | ItemDetail::Trait | ItemDetail::TraitAlias | ItemDetail::Impl
                    | ItemDetail::TypeAlias | ItemDetail::Mod { .. } | ItemDetail::Use { .. }
                    | ItemDetail::ExternCrate { .. } | ItemDetail::ExternBlock { .. }
                    | ItemDetail::MacroRules { .. } | ItemDetail::MacroDef | ItemDetail::MacroCall { .. }
                    | ItemDetail::Variant { .. } | ItemDetail::Field { .. } | ItemDetail::Error
                    | ItemDetail::Unhandled { .. } => continue,
                };
                declared.insert(r.id, got);
            }
        }
        // The sites, each with its key or its verdict already.
        let mut todo = LinearGuard::new(Vec::new(), move |v: Vec<(&'static str, ItemKey, String)>| {
            v.drop_with_fn(alloc, |(_, _, at)| at.drop_with(alloc));
        });
        let mut attached = HashSet::new_in(alloc);
        for r in recs {
            if r.what == What::Body && matches!(r.detail, ItemDetail::Fn { .. }) && r.unhandled.is_none() {
                if let (Some(Ok(key)), Some(body)) = (declared.get(&r.id), &r.lowered) {
                    w.attach(*key, &body.view());
                    attached.insert(*key);
                }
            }
        }
        let mut verdict = |kind: &'static str, v: Verdict, at: &str, sites: &mut BTreeMap<&'static str, (u64, u64), Alloc<'static>>| -> Result<(), OutError> {
            match v {
                Ok(()) => sites.entry(kind).or_default().0 += 1,
                Err((stage, cause, owner)) => {
                    let key = LinearGuard::new((stage, cause), move |(_, cause): (&'static str, String)| cause.drop_with(alloc));
                    sites.entry(kind).or_default().1 += 1;
                    if show.is_some_and(|s| key.1.contains(s)) {
                        out.line(cx, format_args!("show: {kind} {at}"))?;
                    }
                    if let Some(row) = causes.get_mut(&*key) {
                        row.count += 1;
                        row.owner = owner;
                    } else {
                        let row = Row { count: 1, owner, example: String::from_str(at) };
                        match causes.try_insert(LinearGuard::dismiss(key), row) {
                            Ok(None) => {}
                            Ok(Some(old)) => {
                                old.example.drop_with(alloc);
                                panic!("duplicate census cause after lookup");
                            }
                            Err(refused) => {
                                let ((_, cause), row) = refused.value;
                                cause.drop_with(alloc);
                                row.example.drop_with(alloc);
                                panic!("cannot record census cause: {:?}", refused.why);
                            }
                        }
                    }
                }
            }
            Ok(())
        };
        let said = |text: &str| String::from_str(text);
        for r in recs {
            let kind = match r.what {
                What::Body if matches!(r.detail, ItemDetail::Const { .. }) => "const item",
                What::Body if matches!(r.detail, ItemDetail::Static { .. }) => "static",
                What::AnonConst(_) if r.detail == ItemDetail::Enum => "discriminant",
                What::AnonConst(_) => "anon const (array length, const arg, default)",
                What::Body | What::Signature => continue,
            };
            // The location, and the smallest snippet to hand an owner: the anonymous constant's
            // own text, or the item's first line.
            let snippet = match r.what {
                What::AnonConst(range) => r.text.get(range.start as usize..range.end as usize).unwrap_or("<range past the item's text>"),
                What::Body | What::Signature => r.text.lines().next().unwrap_or_default(),
            };
            // A doc comment is `#[doc = "..."]`, an attribute, not an anonymous constant: one
            // recorded as one is the lowering's, and no constant site.
            let doc = matches!(r.what, What::AnonConst(_)) && (snippet.starts_with("///") || snippet.starts_with("//!") || snippet.starts_with("/**"));
            let mut one_line = guarded(String::new());
            for ch in snippet.chars().take(80) {
                one_line.push(if ch == '\n' { ' ' } else { ch });
            }
            let at = guarded(place(r, one_line.as_str()));
            if doc {
                verdict(kind, Err(("lower", said("a doc comment recorded as an anonymous constant"), "expansion lane")), at.as_str(), &mut sites)?;
                continue;
            }
            if r.need {
                verdict(kind, Err(("lower", said("a cfg atom not answered"), "census cfg")), at.as_str(), &mut sites)?;
                continue;
            }
            if let Some(u) = &r.unhandled {
                verdict(kind, Err(("lower", render(format_args!("unhandled form {}", u.as_str())), "expansion lane")), at.as_str(), &mut sites)?;
                continue;
            }
            let key = match r.what {
                What::AnonConst(range) => match discs.get(&(r.id, range)) {
                    Some(&k) => k,
                    None if r.detail == ItemDetail::Enum => {
                        let why = match declared.get(&r.id) {
                            Some(Err(s)) => skip(s),
                            Some(Ok(_)) | None => ("world", said("an associated item's enum"), "census world"),
                        };
                        verdict(kind, Err(why), at.as_str(), &mut sites)?;
                        continue;
                    }
                    None => w.declare_anon(PNode::Uint(UintTy::Usize)),
                },
                What::Body | What::Signature if associated(r) => {
                    verdict(kind, Err(("world", said("an associated const (impl selection)"), "names (blaze-scope)")), at.as_str(), &mut sites)?;
                    continue;
                }
                What::Body | What::Signature => match declared.get(&r.id) {
                    Some(Ok(k)) => *k,
                    Some(Err(s)) => {
                        verdict(kind, Err(skip(s)), at.as_str(), &mut sites)?;
                        continue;
                    }
                    None => {
                        verdict(kind, Err(("world", said("a signature that did not lower"), "expansion lane")), at.as_str(), &mut sites)?;
                        continue;
                    }
                },
            };
            if let What::AnonConst(range) = r.what {
                let body = lower_anon_const_expanding(&r.text, range, Edition::E2024, &mut Host, &mut NoModule, &mut by_name, alloc);
                match body {
                    Ok(body) => w.attach(key, &body.view()),
                    Err(_) => {
                        verdict(kind, Err(("lower", said("a cfg atom not answered"), "census cfg")), at.as_str(), &mut sites)?;
                        continue;
                    }
                }
            } else if let Some(body) = &r.lowered {
                w.attach(key, &body.view());
            }
            attached.insert(key);
            todo.reserve(1);
            todo.push((kind, key, LinearGuard::dismiss(at)));
        }
        let failed: HashMap<ItemKey, Skip, Alloc<'static>> = HashMap::from_iter_in(w.try_build(), alloc);
        todo.reverse();
        while let Some((kind, key, at)) = todo.pop() {
            let at = guarded(at);
            if let Some(s) = failed.get(&key) {
                verdict(kind, Err(skip(s)), at.as_str(), &mut sites)?;
                continue;
            }
            let t = clock.now();
            let got = w.eval_item(key).map(|_| ()).map_err(|e| match e.refusal {
                // A constant this one reads was refused before evaluation (counted by its own
                // cause): the world holds its signature and no body.
                blaze_consteval::Refusal::Missing { what: "body", item } if !attached.contains(&item) || failed.contains_key(&item) => {
                    ("eval", said("reads a constant refused before evaluation"), "its dependency's cause")
                }
                ref r => ("eval", refusal_name(r), "consteval"),
            });
            let got = LinearGuard::new(got, move |result: Verdict| {
                if let Err((_, cause, _)) = result {
                    cause.drop_with(alloc);
                }
            });
            eval_ns += since(&clock, t).as_nanos();
            evals += 1;
            verdict(kind, LinearGuard::dismiss(got), at.as_str(), &mut sites)?;
        }
    }
    let took = since(&clock, started);
    let (mut ok, mut bad) = (0, 0);
    out.line(cx, format_args!("{} files from {} trees", files.len(), trees.len()))?;
    out.line(cx, format_args!("{:<48} {:>9} {:>9}", "site", "evaluated", "refused"))?;
    for (kind, (o, b)) in sites.iter() {
        out.line(cx, format_args!("{kind:<48} {o:>9} {b:>9}"))?;
        ok += o;
        bad += b;
    }
    out.line(cx, format_args!("{:<48} {ok:>9} {bad:>9}", "all"))?;
    let mut rows = guarded(Vec::new());
    rows.extend_from_iter(causes.iter());
    // Each key once: the order is total.
    rows.sort_unstable_by(|a, b| b.1.count.cmp(&a.1.count).then(a.0.cmp(b.0)));
    out.line(cx, "refusals by stage and cause (owner; one location):")?;
    for &((stage, cause), row) in rows.iter() {
        let mut short = guarded(String::new());
        for ch in cause.chars().take(70) {
            short.push(ch);
        }
        out.line(cx, format_args!("  {:>7}  {stage:<8} {}  [{}]  {}", row.count, short.as_str(), row.owner, row.example.as_str()))?;
    }
    out.line(
        cx,
        format_args!(
            "time: {:.2} s in all; evaluation {:.1} ms over {evals} evaluations ({:.0} ns each)",
            took.as_secs_f64(),
            eval_ns as f64 / 1e6,
            eval_ns as f64 / evals.max(1) as f64
        ),
    )?;
    Ok(())
}
