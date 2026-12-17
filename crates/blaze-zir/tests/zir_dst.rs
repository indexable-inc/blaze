//! Deterministic source, record, outline, and expansion checks taken through their public APIs.

#![feature(register_tool)]
#![register_tool(blaze)]

mod support;

use support::guarded;
use core::{fmt, fmt::Write, ops::Range};

use blaze_expand::{
    BuiltinFn, Call, CallSite, DefAt, DefSite, Edition as MacroEdition, ExpandCx, Expanded,
    Expansion, Export, Fragment, HoleOf, HostAsk, HostError, HostWhy, IncludeAs, Included,
    LocalInner, MacroDefinition, Place, PlaceOf, ProcCall, Produced, TokenOrigin, TokenStream,
};
use blaze_own::{Alloc, FixedString, Int};
use blaze_sim::{Broken, Config, Planted, Tape, controls, plants};
use blaze_surface::{ContentId, CrateItemKey, ItemIndex};
use blaze_zir::{
    Bodies, Edition, Extensions, ITEM_DOMAIN, ItemKind, MAGIC, NAMES_DOMAIN, NONE, NodeRow,
    Outline, SIGNATURE_DOMAIN, VerificationEnabled, ZirFile, ZirInst, ZirRecord, ZirSlab, ZirView,
    outline_auto_extensions,
};

#[derive(Debug)]
enum Failure {
    Fixture(fmt::Error),
    Record,
    Outline,
    Topology(u32),
    Signature,
    Body,
    Item,
    SurfaceSignature,
    Names,
    Expansion,
    Hygiene,
    Origins,
    Holes,
}

impl fmt::Display for Failure {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Fixture(error) => write!(out, "formatting ZIR fixture: {error}"),
            Self::Topology(item) => write!(out, "topology at item {item}"),
            Self::Record | Self::Outline | Self::Signature | Self::Body | Self::Item
            | Self::SurfaceSignature | Self::Names | Self::Expansion | Self::Hygiene
            | Self::Origins | Self::Holes => write!(out, "{self:?}"),
        }
    }
}

plants! {
    enum ZirPlant breaks Failure {
        None,
        SpanInSignature => Failure::Signature,
        WrongParent => Failure::Topology(_),
        ForwardContextParent => Failure::Hygiene,
        LostOrigin => Failure::Origins,
        LostHole => Failure::Holes,
    }
}

const PIECES: usize = 7;
const MACRO_RULES_PIECE: usize = 5;
type Source = FixedString<4096>;

fn generate(tape: &Tape) -> Result<([FixedString<512>; PIECES], u64), fmt::Error> {
    let mut pieces = core::array::from_fn(|_| FixedString::new());
    let nesting = tape.below(4, "nested modules");
    let constant = tape.below(256, "constant");
    for level in 0..=nesting {
        write!(&mut pieces[0], "pub mod m{level} {{ ")?;
    }
    write!(
        &mut pieces[0],
        "#[repr(C)] #[blaze::linear] pub struct Row(u32); fn leaf() -> u32 {{ {constant} }}"
    )?;
    for _ in 0..=nesting {
        pieces[0].write_str(" }")?;
    }
    pieces[1].write_str("trait Run { fn run(&self) -> u32; }")?;
    pieces[2].write_str("impl Run for ")?;
    for level in 0..=nesting {
        write!(&mut pieces[2], "m{level}::")?;
    }
    write!(&mut pieces[2], "Row {{ fn run(&self) -> u32 {{ {constant} }} }}")?;
    write!(&mut pieces[3], "#[blaze::pure] fn value() -> u32 {{ let v = {constant}; v + 1 }}")?;
    pieces[4].write_str("#[repr(u8)] enum Choice { First, Second(u32), Third { value: u32 } }")?;
    pieces[MACRO_RULES_PIECE].write_str(
        "macro_rules! make { ($name:ident, $value:expr) => { \
            const $name: u32 = probe!($crate::VALUE, $value, 'static); \
            const LOCATION: u32 = line!(); \
        }; }",
    )?;
    write!(&mut pieces[6], "make!(Generated, {constant} + 1);")?;
    Ok((pieces, nesting))
}

/// Change gaps in declarations. Literal spellings, attribute text, and joint punctuation stay
/// intact. Move macro definitions and calls as units because their digests can read layout.
fn render(
    pieces: &[FixedString<512>; PIECES],
    mutation: Option<&Tape>,
) -> Result<(Source, [Range<u32>; PIECES]), fmt::Error> {
    let mut source = Source::new();
    let mut ranges = core::array::from_fn(|_| 0..0);
    let rotate = mutation.map_or(0, |tape| {
        1 + tape.below((PIECES - 1).widen_to::<u64>(), "sibling rotation").narrow_or_stop::<usize>()
    });
    let reverse = mutation.is_some_and(|tape| tape.bool("reverse siblings"));
    if mutation.is_some() {
        source.write_str("// Move every item off its original line.\n\n")?;
    }
    for row in 0..PIECES {
        let piece = ((if reverse { PIECES - 1 - row } else { row }) + rotate) % PIECES;
        let start = source.len().narrow_or_stop::<u32>();
        for ch in pieces[piece].chars() {
            match mutation {
                Some(tape) if ch == ' ' && piece < MACRO_RULES_PIECE => source.write_str(
                    tape.one_of(&[" ", "\n\t", " /* trivia */ ", " // trivia\n"], "token gap"),
                )?,
                Some(_) | None => source.write_char(ch)?,
            }
        }
        ranges[piece] = start..source.len().narrow_or_stop::<u32>();
        source.write_char('\n')?;
    }
    Ok((source, ranges))
}

fn source_file(text: &str, alloc: Alloc<'static>) -> Result<ZirFile, Failure> {
    outline_auto_extensions(text, Edition::Edition2021, Bodies::Parsed, alloc).map_err(|_| Failure::Outline)
}

fn reopen<'a>(file: &ZirFile, bytes: &'a [u8]) -> Result<ZirView<'a>, Failure> {
    let root = blaze_format::open::<ZirRecord>(bytes).map_err(|_| Failure::Record)?;
    let view = ZirView::read(bytes).map_err(|_| Failure::Record)?;
    if root.magic != MAGIC || view != file.view() {
        return Err(Failure::Record);
    }
    Ok(view)
}

/// Use only the persisted parent directory for the oracle. Scan it for children and
/// walk parent links for descendants and ancestors, without using BP queries as inputs.
fn topology(view: ZirView<'_>) -> Result<(), Failure> {
    let parents = view.item_parent;
    let tree = view.item_bp_tree();
    let len = parents.len().narrow_or_stop::<u32>();
    if tree.len() != len {
        return Err(Failure::Topology(len));
    }
    for (item, &parent) in parents.iter().enumerate() {
        if parent != NONE && parent.widen_to::<usize>() >= item {
            return Err(Failure::Topology(item.narrow_or_stop::<u32>()));
        }
    }
    let parent = |item: u32| Some(parents[item.widen_to::<usize>()]).filter(|&p| p != NONE);
    let ancestors = |item| core::iter::successors(Some(item), |&item| parent(item));
    for item in 0..len {
        let written_parent = parent(item);
        let first_child = (item + 1..len).find(|&next| parent(next) == Some(item));
        let next_sibling = (item + 1..len).find(|&next| parent(next) == written_parent);
        let descendants = (item..len).filter(|&next| ancestors(next).any(|p| p == item)).count();
        if tree.parent(item) != written_parent
            || tree.first_child(item) != first_child
            || tree.next_sibling(item) != next_sibling
            || tree.depth(item) != ancestors(item).count().narrow_or_stop::<u32>() - 1
            || tree.subtree_size(item) != descendants.narrow_or_stop::<u32>()
        {
            return Err(Failure::Topology(item));
        }
        for other in 0..len {
            let lca = ancestors(item).find(|&p| ancestors(other).any(|ancestor| ancestor == p));
            if tree.lca(item, other) != lca {
                return Err(Failure::Topology(item));
            }
        }
    }
    Ok(())
}

/// Tie the persisted forest back to the generator's chosen depth and leaf shape.
fn generated_shape(outline: Outline<'_>, nesting: u64) -> Result<(), Failure> {
    let mut parent = None;
    for level in 0..=nesting {
        let mut name = FixedString::<8>::new();
        write!(&mut name, "m{level}").map_err(Failure::Fixture)?;
        let module = outline.children(parent)
            .find(|row| row.kind() == ItemKind::Mod && row.name() == Some(name.as_str()))
            .ok_or(Failure::Outline)?;
        if outline.view().item_parent[module.idx().0.widen_to::<usize>()] != parent.map_or(NONE, |item| item.0) {
            return Err(Failure::Topology(module.idx().0));
        }
        parent = Some(module.idx());
    }
    if outline.children(parent).map(|child| (child.kind(), child.name()))
        .ne([(ItemKind::Struct, Some("Row")), (ItemKind::Fn, Some("leaf"))])
    {
        return Err(Failure::Outline);
    }
    Ok(())
}

fn digests(
    before: Outline<'_>, before_piece: &Range<u32>, after: Outline<'_>, after_piece: &Range<u32>,
) -> Result<(), Failure> {
    let before_items = before.items().filter(|item| before_piece.contains(&item.range().start));
    let mut after_items = after.items().filter(|item| after_piece.contains(&item.range().start));
    for item in before_items {
        let edited = after_items.next().ok_or(Failure::Outline)?;
        if (item.kind(), item.name(), item.metadata()) != (edited.kind(), edited.name(), edited.metadata()) {
            return Err(Failure::Outline);
        }
        if item.signature_hash() != edited.signature_hash() {
            return Err(Failure::Signature);
        }
        if item.body_hash() != edited.body_hash() {
            return Err(Failure::Body);
        }
    }
    if after_items.next().is_some() {
        return Err(Failure::Outline);
    }
    let before_surface = before.surface_items().enumerate().filter(|(_, row)| before_piece.contains(&row.range.start));
    let mut after_surface = after.surface_items().enumerate().filter(|(_, row)| after_piece.contains(&row.range.start));
    for (index, row) in before_surface {
        let (edited_index, edited) = after_surface.next().ok_or(Failure::Outline)?;
        if (row.kind(), row.name) != (edited.kind(), edited.name) {
            return Err(Failure::Outline);
        }
        if row.hash != edited.hash {
            return Err(Failure::Item);
        }
        if row.signature_hash != edited.signature_hash {
            return Err(Failure::SurfaceSignature);
        }
        if before.names_digest(ItemIndex(index.narrow_or_stop::<u32>())).ok_or(Failure::Names)?
            != after.names_digest(ItemIndex(edited_index.narrow_or_stop::<u32>())).ok_or(Failure::Names)?
        {
            return Err(Failure::Names);
        }
    }
    if after_surface.next().is_some() {
        return Err(Failure::Outline);
    }
    Ok(())
}

/// Neither a rules arm nor a plain deferred location builtin reads host facts.
struct NoReads;

impl ExpandCx for NoReads {
    fn env(&self, _: &str) -> Result<Option<&str>, HostError> {
        Err(unexpected_read(HostAsk::Env))
    }

    fn cfg(&self, _: &TokenStream<'_>) -> Result<bool, HostError> {
        Err(unexpected_read(HostAsk::Cfg))
    }

    fn include(&self, _: &str, _: IncludeAs) -> Result<Included<'_>, HostError> {
        Err(unexpected_read(HostAsk::Include))
    }

    fn place(&self, _: PlaceOf) -> Result<Place<'_>, HostError> {
        Err(unexpected_read(HostAsk::Place))
    }

    fn run_proc_macro<'a>(
        &self, _: &MacroDefinition<'_>, _: ProcCall<'_>, _: Alloc<'a>,
    ) -> Result<Produced<'a>, HostError> {
        Err(unexpected_read(HostAsk::ProcMacro))
    }
}

fn unexpected_read(ask: HostAsk) -> HostError {
    HostError { ask, why: HostWhy::Failed }
}

fn expand<'a>(
    def: &MacroDefinition<'_>, input: &TokenStream<'_>, site: CallSite, alloc: Alloc<'a>,
) -> Result<Expansion<'a>, Failure> {
    match blaze_expand::expand(def, &Call::fn_like(input, site), &NoReads, alloc) {
        Ok(Expanded::Expansion(expansion)) if expansion.diagnostics.is_empty() => Ok(expansion),
        Ok(Expanded::Expansion(_) | Expanded::NeedsExpanded(_)) | Err(_) => Err(Failure::Expansion),
    }
}

fn arguments(text: &str, open: char, close: char) -> Result<&str, Failure> {
    let start = text.find(open).ok_or(Failure::Outline)? + 1;
    let end = text.rfind(close).ok_or(Failure::Outline)?;
    text.get(start..end).ok_or(Failure::Outline)
}

fn expansion_path(outline: Outline<'_>, plant: impl Planted<ZirPlant>, alloc: Alloc<'static>) -> Result<(), Failure> {
    let definition = outline.items().find(|row| row.kind() == ItemKind::MacroRules).ok_or(Failure::Outline)?;
    let invocation = outline.items().find(|row| row.kind() == ItemKind::MacroCall).ok_or(Failure::Outline)?;
    let edition = MacroEdition::E2021;
    let at = DefAt {
        site: DefSite { krate: CrateItemKey(ContentId([7; 32])), module: None },
        edition,
        export: Export::Local,
        local_inner: LocalInner::No,
        transparency: None,
    };
    let rules = blaze_expand::lex(arguments(definition.text(), '{', '}')?, edition, alloc)
        .map_err(|_| Failure::Expansion)?;
    let def = MacroDefinition::rules(rules, at);
    let input = blaze_expand::lex(arguments(invocation.text(), '(', ')')?, edition, alloc)
        .map_err(|_| Failure::Expansion)?;
    let site = CallSite::root(edition);
    let parent_key = blaze_expand::call_key(&def, &Call::fn_like(&input, site)).0;
    let expansion = expand(&def, &input, site, alloc)?;
    let slab = lower_expansion(&expansion, Fragment::Items, alloc)?;
    let mut slab = guarded(slab, alloc);
    let live = slab.view();
    let dollar = (0..live.raw_tokens.len()).find(|&i| live.raw_token_text(i) == "$crate")
        .ok_or(Failure::Hygiene)?.narrow_or_stop::<u32>();
    let context = slab.view().token_context(dollar).ok_or(Failure::Hygiene)?;
    let node = context.node().ok_or(Failure::Hygiene)?.widen_to::<usize>();
    if slab.file.hygiene[node].node().mark.site != at.site {
        return Err(Failure::Hygiene);
    }
    if plant.has(ZirPlant::ForwardContextParent) {
        let mut row = slab.file.hygiene[node].node();
        row.parent = context;
        slab.file.hygiene[node] = NodeRow::of(row);
    }
    if plant.has(ZirPlant::LostOrigin) {
        slab.file.origin_map.pop().ok_or(Failure::Expansion)?;
    }
    let bytes = blaze_format::to_bytes(&slab.file, blaze_format::Own(alloc));
    let view = expansion_view(&slab, &bytes, &expansion, alloc)?;
    topology(view)?;
    let written = view.outline();
    if written.errors().next().is_some()
        || written.items().filter_map(|row| row.name()).ne(["Generated", "LOCATION"])
    {
        return Err(Failure::Outline);
    }
    let lifetime = (0..view.raw_tokens.len()).find(|&i| view.raw_token_text(i) == "'static")
        .ok_or(Failure::Origins)?.narrow_or_stop::<u32>();
    if !view.token_input(lifetime).is_some_and(|range| range.len() == 2)
        || !expansion.origins.iter().any(|origin| matches!(origin, TokenOrigin::Input(_)))
        || !expansion.origins.iter().any(|origin| matches!(origin, TokenOrigin::Def(_)))
    {
        return Err(Failure::Origins);
    }

    // Follow the deferred builtin found in the transcribed items. Its location must remain a
    // hole until the caller places it; a host lookup here would fail.
    let nested = expansion.nested.iter()
        .find(|call| expansion.tokens.text_at(call.path.start.widen_to::<usize>()) == "line")
        .ok_or(Failure::Expansion)?;
    let mut input = expansion.tokens.copy_in(nested.inner().to_usize(), alloc)
        .map_err(|_| Failure::Expansion)?;
    let site = CallSite::before_open(&expansion.tokens, nested.args.start.widen_to::<usize>(), &mut input, edition)
        .map_err(|_| Failure::Expansion)?;
    input.seal(parent_key);
    let line = MacroDefinition::builtin_fn(BuiltinFn::Line, at, alloc);
    let expansion = expand(&line, &input, site, alloc)?;
    let slab = lower_expansion(&expansion, Fragment::Expr, alloc)?;
    let mut slab = guarded(slab, alloc);
    if plant.has(ZirPlant::LostHole) {
        slab.file.holes.clear();
    }
    let bytes = blaze_format::to_bytes(&slab.file, blaze_format::Own(alloc));
    let view = expansion_view(&slab, &bytes, &expansion, alloc)?;
    if view.holes.len() != 1 || view.holes[0].kind() != Some(HoleOf::Line) || view.raw_token_text(0) != "0u32" {
        return Err(Failure::Holes);
    }
    Ok(())
}

fn lower_expansion(expansion: &Expansion<'_>, fragment: Fragment, alloc: Alloc<'static>) -> Result<ZirSlab, Failure> {
    with alloc = alloc {
        ZirSlab::from_expansion(
            expansion, Edition::Edition2021, Extensions::NONE, VerificationEnabled::Disabled, fragment,
        ).map_err(|_| Failure::Expansion)
    }
}

fn expansion_view<'a>(
    slab: &ZirSlab, bytes: &'a [u8], expansion: &Expansion<'_>, alloc: Alloc<'_>,
) -> Result<ZirView<'a>, Failure> {
    let live = slab.view();
    let tokens = expansion.tokens.tokens();
    let contexts = expansion.tokens.contexts();
    if live.hygiene.len() != contexts.len()
        || live.hygiene.iter().zip(contexts).enumerate().any(|(i, (row, input))| {
            input.record(i) != Some(*row) || row.node().parent.node().is_some_and(|p| p.widen_to::<usize>() >= i)
        })
        || live.token_contexts.iter().copied().ne(tokens.iter().map(|token| token.ctx.raw()))
    {
        return Err(Failure::Hygiene);
    }
    if live.origin_map.iter().map(|origin| origin.token_origin()).ne(expansion.origins.iter().copied().map(Some)) {
        return Err(Failure::Origins);
    }
    let view = reopen(&slab.file, bytes)?;
    let parser = blaze_expand::parser_words(&expansion.tokens, alloc);
    let word_count = parser.words.len() - parser::Tokens::PAD;
    if view.raw_tokens != &parser.words[..word_count]
        || (0..word_count.narrow_or_stop::<u32>()).map(|token| view.token_input(token).map(|range| range.as_range()))
            .ne(parser.source_tokens(&expansion.tokens).map(Some))
    {
        return Err(Failure::Origins);
    }
    for (inst, range) in view.inst_tokens.iter().enumerate().filter(|(_, range)| !range.is_empty()) {
        let first = view.token_input(range.start).ok_or(Failure::Origins)?;
        let last = view.token_input(range.end - 1).ok_or(Failure::Origins)?;
        let inputs = first.start.widen_to::<usize>()..last.end.widen_to::<usize>();
        let inst = ZirInst(inst.narrow_or_stop::<u32>());
        if view.inst_origins(inst).iter().map(|origin| origin.token_origin())
            .ne(expansion.origins[inputs].iter().copied().map(Some))
        {
            return Err(Failure::Origins);
        }
    }
    if view.holes.len() != expansion.holes.len() {
        return Err(Failure::Holes);
    }
    for expected in expansion.holes.iter() {
        let at = view.holes.binary_search_by_key(&Some(expected.token), |hole| {
            view.token_input(hole.token).map(|range| range.start)
        }).map_err(|_| Failure::Holes)?;
        let hole = view.holes.get(at).ok_or(Failure::Holes)?;
        if hole.kind() != Some(expected.of) || !view.token_input(hole.token).is_some_and(|range| range.len() == 1) {
            return Err(Failure::Holes);
        }
    }
    Ok(view)
}

fn case(tape: &Tape, plant: impl Planted<ZirPlant>) -> Result<(), Failure> {
    let alloc = blaze_own::testing::heap().alloc();
    let (pieces, nesting) = generate(tape).map_err(Failure::Fixture)?;
    let (source, ranges) = render(&pieces, None).map_err(Failure::Fixture)?;
    let (edited, edited_ranges) = render(&pieces, Some(tape)).map_err(Failure::Fixture)?;
    let file = guarded(source_file(&source, alloc)?, alloc);
    let mut moved = guarded(source_file(&edited, alloc)?, alloc);
    if plant.has(ZirPlant::SpanInSignature) {
        let position = moved.item_file_starts[0].to_le_bytes();
        for (digest, byte) in moved.item_sig_hash[0].iter_mut().zip(position) {
            *digest ^= byte;
        }
    }
    if plant.has(ZirPlant::WrongParent) {
        let child = moved.item_parent.iter().position(|&parent| parent != NONE).ok_or(Failure::Outline)?;
        moved.item_parent[child] = NONE;
    }
    topology(moved.view())?;
    let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
    let after_bytes = blaze_format::to_bytes(&*moved, blaze_format::Own(alloc));
    let before = reopen(&file, &bytes)?;
    let after = reopen(&moved, &after_bytes)?;
    topology(before)?;
    topology(after)?;
    let before = before.outline();
    let after = after.outline();
    if before.errors().next().is_some() || after.errors().next().is_some()
        || before.children(None).count() != PIECES || after.children(None).count() != PIECES
        || before.surface_items().next().is_none() || after.surface_items().next().is_none()
    {
        return Err(Failure::Outline);
    }
    generated_shape(before, nesting)?;
    generated_shape(after, nesting)?;
    for (piece, edited_piece) in ranges.iter().zip(&edited_ranges) {
        digests(before, piece, after, edited_piece)?;
    }
    expansion_path(before, plant, alloc)
}

#[test]
fn generated_files_and_expansions() {
    controls(Config::cases(128), |tape, plant: ZirPlant| case(tape, plant).map_err(Broken::Oracle));
}

#[test]
fn persisted_outline_corpus() -> Result<(), String> {
    assert_eq!(MAGIC, *b"BZZIR01\0");
    assert_eq!(ITEM_DOMAIN, "blaze v2 file item merkle 4");
    assert_eq!(SIGNATURE_DOMAIN, "blaze v2 file item signature 3");
    assert_eq!(NAMES_DOMAIN, "blaze v2 file item names 3");
    let alloc = blaze_own::testing::heap().alloc();
    for source in [
        "",
        "#![no_std]\nmod m { extern \"C\" { fn f(); } enum E { A { field: u8 }, B(u8), C } }",
        "trait T<'a> { type A; fn f(&'a self); } impl<'a> T<'a> for () { type A = (); fn f(&'a self) {} }",
        include_str!("../src/syntax.rs"),
    ] {
        let file = source_file(source, alloc).map_err(|e| format!("corpus source: {e}"))?;
        let file = guarded(file, alloc);
        let bytes = blaze_format::to_bytes(&*file, blaze_format::Own(alloc));
        let view = reopen(&file, &bytes).map_err(|e| format!("corpus record: {e}"))?;
        topology(view).map_err(|e| format!("corpus topology: {e}"))?;
        let outline = view.outline();
        assert_eq!(outline.source(), source);
        assert!(outline.errors().next().is_none(), "valid corpus source");
    }
    Ok(())
}
