//! Differential checks of the public ZIR-to-typeck entry points.

#![no_std]
#![forbid(unsafe_code)]

use core::{fmt, fmt::Write};

use blaze_expand::{
    DefAt, DefSite, Edition as MacroEdition, ExpandCx, Export, HostAsk, HostError, HostWhy,
    IncludeAs, Included, LocalInner, MacroDefinition, Place, PlaceOf, ProcCall, Produced,
    TokenStream,
};
use blaze_own::blaze_int::{Narrowed, idx, len32};
use blaze_own::{Alloc, DropWith, FixedString, LinearGuard};
use blaze_sim::{Broken, Config, Planted, Tape, check, controls, plants};
use blaze_surface::{ContentId, CrateItemKey};
use blaze_typeck::{
    BodyView, Checked, Expr, InferCtx, ItemKey, Mutbl, Name, Needs, Outcome, PNode, PTy, Pat,
    PortableTys, UintTy, UsingParam, fixture::Fx,
    zir::{
        self, Refused, TypeckBody, Types, ZirTypeckError, lower_zir_item_to_typeck,
        lower_zir_item_to_typeck_expanding, to_typeck,
    },
};
use blaze_zir::{
    Extensions, ItemIdx, ZirFile, ZirView, lower_file,
    body::{
        BodyCall, BodyOut, CallInput, Cfg, CfgAnswer, ConstIdx, DiagKind, Edition, Expand, Expansion,
        NoModule, TypeId, Why, ZirBodyView, by_name::ByName, lower_body, lower_body_expanding,
    },
};

#[derive(Debug)]
enum Failure {
    Parse(&'static str),
    ItemIndex(&'static str, Narrowed),
    Lower(&'static str),
    Convert(&'static str, Refused),
    Expr,
    Binding,
    Using,
    Macro,
    Span,
    Structure(&'static str),
    Check(&'static str),
    Checker(blaze_typeck::CheckError),
}

impl fmt::Display for Failure {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Parse(path) => write!(out, "parse or materialize {path}"),
            Self::ItemIndex(path, cause) => write!(out, "{path} item index: {cause:?}"),
            Self::Lower(path) => write!(out, "lower {path}"),
            Self::Convert(path, error) => write!(out, "convert {path}: {error:?}"),
            Self::Structure(column) => write!(out, "different body column {column}"),
            Self::Check(path) => write!(out, "check {path}"),
            Self::Checker(error) => write!(out, "check body: {error:?}"),
            Self::Expr | Self::Binding | Self::Using | Self::Macro | Self::Span => write!(out, "{self:?}"),
        }
    }
}

plants! {
    enum Plant breaks Failure {
        None,
        DropExpr => Failure::Expr,
        SwapBinding => Failure::Binding,
        DropUsing => Failure::Using,
        BreakMacro => Failure::Macro,
        MoveSpan => Failure::Span,
    }
}

const EXPRESSIONS: &[&str] = &[
    "let _ = (x + 2 * 3, x.wrapping_add(1), step(x));",
    "let _ = if x == 0 { 1 } else { match x { 1 => 2, _ => 3 } };",
    "loop { break; } while x > 0 { x -= 1; } for i in 0..=x { let _ = i; }",
    "while let Some(v) = Some(x) { let _ = v; break; } if let Some(v) = Some(x) { x = v; }",
    "let pair = ({ let r = &x; *r }, [1, 2, 3]); x = pair.0 + pair.1[0] as u32;",
    "let _ = (..x, x.., x..5); let _ = (|| { let v = Some(x)?; Some(v) })();",
];

const PATTERNS: &[&str] = &[
    "let (left, _, right) = (x, x, x); let _ = left + right;",
    "let Pair { value: ref left, .. } = Pair { value: x, spare: x }; let _ = left;",
    "match Choice::First(x) { Choice::First(value) | Choice::Second(value) => { let _ = value; } }",
    "let mut values = [x, x, x]; let [ref mut first, rest @ ..] = values; let _ = (first, rest);",
    "let _ = match x { 0 | 1 => (), _ => () }; let (_, ..) = (x, x, x);",
];

const CLOSURES: &[&str] = &[
    "let f = |a| a + x; let _ = f(3u32);",
    "let f = move |a: u32, b| -> u32 { a + b + x }; let _ = f(1u32, 2u32);",
];

const MACROS: &str = concat!(
    "macro_rules! value { () => { 1 + 2 }; (wrong) => { 3u32 }; } ",
    "macro_rules! stmt { () => { let _ = 7u32; }; } ",
    "macro_rules! pat { () => { _ }; } ",
    "macro_rules! ty { () => { u32 }; } ",
    "stmt!(); let pat!(): ty!() = value!(); let _ = format_args!(\"{}\", 3u32);",
);
const SUPPORT: &str = concat!(
    "// Keep probe's spans distinct from whole-file offsets.\n",
    "struct Pair { value: u32, spare: u32 } enum Choice { First(u32), Second(u32) } ",
    "struct Generic<T>(T); trait Bound {} fn helper<T, const N: usize>() {} ",
    "struct Alloc<'a>(&'a ()); fn step(x: u32) -> u32 { x }\n",
);

#[derive(Clone, Copy, PartialEq, Eq)]
enum Domain {
    Expr,
    Pattern,
    Closure,
    Generics,
    Macro,
    Using,
    Arithmetic,
}

fn expand_at() -> DefAt {
    DefAt {
        site: DefSite { krate: CrateItemKey(ContentId([7; 32])), module: None },
        edition: MacroEdition::E2024,
        export: Export::Local,
        local_inner: LocalInner::No,
        transparency: None,
    }
}

struct NoHostReads;

impl ExpandCx for NoHostReads {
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

struct Expander<'a> {
    inner: ByName<'static, 'a, NoHostReads>,
    wrong_arm: bool,
}

impl<'a> Expander<'a> {
    fn new(wrong_arm: bool, alloc: Alloc<'a>) -> Self {
        Self { inner: ByName::new(&[], expand_at(), NoHostReads, alloc), wrong_arm }
    }
}

impl Expand for Expander<'_> {
    fn begin_body(&mut self) {
        self.inner.begin_body();
    }

    fn expand_body<'out>(
        &mut self, mut call: BodyCall<'_>, cfg: &mut dyn Cfg, out: &mut BodyOut<'out>,
    ) -> Expansion using alloc: Alloc<'out> {
        if self.wrong_arm && call.path == "value" {
            call.input = CallInput::Text("(wrong)");
        }
        self.inner.expand_body(call, cfg, out)
    }
}

struct TestCfg;

impl Cfg for TestCfg {
    fn atom(&mut self, _: &str, _: Option<&str>) -> CfgAnswer {
        CfgAnswer::No
    }
}

struct WrittenTypes;

impl Types for WrittenTypes {
    fn ty(&mut self, view: &ZirBodyView<'_>, ty: TypeId, tys: &mut PortableTys<'_>) -> Result<PTy, Refused> {
        let range = view.type_range(ty)?;
        let node = match view.text_at(range)? {
            "u32" => PNode::Uint(UintTy::U32),
            "T" => PNode::Param(0),
            _ => return Err(Refused::Form { what: "unexpected test type", range: view.site(range)? }),
        };
        Ok(tys.intern(node)?)
    }

    fn repeat_len(&mut self, view: &ZirBodyView<'_>, len: blaze_zir::body::ExprId) -> Result<u64, Refused> {
        let range = view.expr_range(len)?;
        match view.text_at(range)?.parse() {
            Ok(value) => Ok(value),
            Err(_) => Err(Refused::Form { what: "expected a test array length", range: view.site(range)? }),
        }
    }

    fn const_arg(&mut self, view: &ZirBodyView<'_>, arg: ConstIdx, _: &mut PortableTys<'_>) -> Result<PTy, Refused> {
        Err(zir::no_const_arg(view, arg))
    }
}

fn guarded<T: DropWith<Alloc<'static>>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'static>,
) -> LinearGuard<T, impl FnOnce(T)> {
    LinearGuard::new(value, move |value| value.drop_with(alloc))
}

fn item(view: ZirView<'_>) -> Result<usize, Failure> {
    (0..view.item_kind.len()).find(|&i| view.item_name_text(i) == "probe")
        .ok_or(Failure::Parse("probe item"))
}

fn direct<'a>(
    source: &str, domain: Domain, owner: ItemKey, tys: &mut PortableTys<'_>, alloc: Alloc<'a>,
) -> Result<zir::Guarded<'a, TypeckBody>, Failure> {
    let body = if domain == Domain::Macro {
        lower_body_expanding(
            source, Edition::E2024, &mut TestCfg, &mut NoModule, &mut Expander::new(false, alloc), alloc,
        )
    } else {
        lower_body(source, Edition::E2024, &mut TestCfg, &mut NoModule, alloc)
    }.map_err(|_| Failure::Lower("text"))?;
    with alloc = alloc { to_typeck(&body.view(), owner, tys, &mut WrittenTypes) }
        .map_err(|error| Failure::Convert("text", error))
}

fn cursor<'a>(
    view: ZirView<'_>, index: usize, domain: Domain, owner: ItemKey,
    wrong_arm: bool, tys: &mut PortableTys<'_>, alloc: Alloc<'a>,
) -> Result<zir::Guarded<'a, TypeckBody>, Failure> {
    let result = if domain == Domain::Macro {
        with alloc = alloc {
            lower_zir_item_to_typeck_expanding(
                view, index, owner, &mut TestCfg, &mut NoModule, &mut Expander::new(wrong_arm, alloc),
                tys, &mut WrittenTypes,
            )
        }
    } else {
        with alloc = alloc { lower_zir_item_to_typeck(view, index, owner, &mut TestCfg, &mut NoModule, tys, &mut WrittenTypes) }
    };
    match result {
        Ok(body) => Ok(body),
        Err(ZirTypeckError::Typeck(error)) => Err(Failure::Convert("cursor", error)),
        Err(ZirTypeckError::NoItem(_) | ZirTypeckError::Lower(_) | ZirTypeckError::LoweringDiag { .. }
            | ZirTypeckError::Unhandled { .. }) => Err(Failure::Lower("cursor")),
    }
}

fn compare_column<T: PartialEq>(name: &'static str, expected: T, actual: T) -> Result<(), Failure> {
    if expected == actual { Ok(()) } else { Err(Failure::Structure(name)) }
}

fn compare(expected: BodyView<'_>, actual: BodyView<'_>, domain: Domain, source: &str) -> Result<(), Failure> {
    if expected.params != actual.params || expected.with_stmts != actual.with_stmts
        || expected.with_blocks != actual.with_blocks
    {
        return Err(Failure::Using);
    }
    if expected.exprs != actual.exprs {
        return Err(if domain == Domain::Macro { Failure::Macro } else { Failure::Expr });
    }
    if expected.pats != actual.pats {
        return Err(Failure::Binding);
    }
    if expected.expr_ranges != actual.expr_ranges || expected.pat_ranges != actual.pat_ranges
        || actual.expr_ranges.len() != actual.exprs.len() || actual.pat_ranges.len() != actual.pats.len()
        || actual.expr_ranges.iter().chain(actual.pat_ranges).any(|r| {
            source.get(idx(r.start)..idx(r.end)).is_none()
        })
    {
        return Err(Failure::Span);
    }
    compare_column("owner", expected.owner, actual.owner)?;
    compare_column("fn_mode", expected.fn_mode, actual.fn_mode)?;
    compare_column("edition", expected.edition, actual.edition)?;
    compare_column("blaze_edition", expected.blaze_edition, actual.blaze_edition)?;
    compare_column("root", expected.root, actual.root)?;
    compare_column("source_exprs", expected.source_exprs, actual.source_exprs)?;
    compare_column("source_pats", expected.source_pats, actual.source_pats)?;
    compare_column("stmts", expected.stmts, actual.stmts)?;
    compare_column("expr_lists", expected.expr_lists, actual.expr_lists)?;
    compare_column("pat_lists", expected.pat_lists, actual.pat_lists)?;
    compare_column("stmt_lists", expected.stmt_lists, actual.stmt_lists)?;
    compare_column("arms", expected.arms, actual.arms)?;
    compare_column("field_inits", expected.field_inits, actual.field_inits)?;
    compare_column("field_pats", expected.field_pats, actual.field_pats)?;
    compare_column("paths", expected.paths, actual.paths)?;
    compare_column("segments", expected.segments, actual.segments)?;
    compare_column("segment_ranges", expected.segment_ranges, actual.segment_ranges)?;
    compare_column("type_lists", expected.type_lists, actual.type_lists)?;
    compare_column("type_list_ranges", expected.type_list_ranges, actual.type_list_ranges)?;
    compare_column("method_name_ranges", expected.method_name_ranges, actual.method_name_ranges)?;
    compare_column("opt_types", expected.opt_types, actual.opt_types)?;
    compare_column("fmt_uses", expected.fmt_uses, actual.fmt_uses)?;
    compare_column("coroutine", expected.coroutine, actual.coroutine)?;
    compare_column("super_lets", expected.super_lets, actual.super_lets)?;
    compare_column("ghost_lets", expected.ghost_lets, actual.ghost_lets)?;
    compare_column("ghost_blocks", expected.ghost_blocks, actual.ghost_blocks)?;
    compare_column("proof_blocks", expected.proof_blocks, actual.proof_blocks)?;
    compare_column("asm_pieces", expected.asm_pieces, actual.asm_pieces)?;
    compare_column("asm_operands", expected.asm_operands, actual.asm_operands)?;
    compare_column("asm_clobbers", expected.asm_clobbers, actual.asm_clobbers)?;
    compare_column("asm_text", expected.asm_text, actual.asm_text)?;
    compare_column("call_arg_ints", expected.call_arg_ints, actual.call_arg_ints)?;
    compare_column("legacy_args", expected.legacy_args, actual.legacy_args)?;
    compare_column("unsafe_blocks", expected.unsafe_blocks, actual.unsafe_blocks)?;
    compare_column("synthetic_matches", expected.synthetic_matches, actual.synthetic_matches)?;
    compare_column("expr_editions", expected.expr_editions, actual.expr_editions)?;
    compare_column("pat_editions", expected.pat_editions, actual.pat_editions)?;
    compare_column("record_expr_schemas", expected.record_expr_schemas, actual.record_expr_schemas)?;
    compare_column("closure_param_regions", expected.closure_param_regions, actual.closure_param_regions)?;
    compare_column("loop_marks", expected.loop_marks, actual.loop_marks)?;
    compare_column("for_indices_loops", expected.for_indices_loops, actual.for_indices_loops)?;
    compare_column("mut_method_bases", expected.mut_method_bases, actual.mut_method_bases)?;
    compare_column("requires", expected.requires, actual.requires)?;
    compare_column("decreases", expected.decreases, actual.decreases)?;
    compare_column("recommends", expected.recommends, actual.recommends)?;
    compare_column("ensures", expected.ensures, actual.ensures)?;
    compare_column("ensures_ret", expected.ensures_ret, actual.ensures_ret)?;
    compare_column("region_stmts", expected.region_stmts, actual.region_stmts)?;
    compare_column("pat_regions", expected.pat_regions, actual.pat_regions)?;
    compare_column("expr_regions", expected.expr_regions, actual.expr_regions)?;
    if expected.types.nodes().ne(actual.types.nodes()) || expected.types.lists().ne(actual.types.lists()) {
        return Err(Failure::Structure("written types"));
    }
    Ok(())
}

fn checked<'a>(view: BodyView<'_>, world: &Fx, alloc: Alloc<'a>) -> Result<Checked<'a>, Failure> {
    let mut cx = InferCtx::new_in(alloc);
    match blaze_typeck::check(&view, world, &mut cx, &Needs::new_in(alloc), alloc) {
        Ok(Outcome::Done(result)) if result.expr_ty.len() == view.exprs.len()
            && result.pat_ty.len() == view.pats.len() && result.local_ty.len() == view.pats.len() => Ok(result),
        Ok(Outcome::Done(_)) => Err(Failure::Check("column lengths")),
        Ok(Outcome::Need(_)) => Err(Failure::Check("missing world facts")),
        Err(error) => Err(Failure::Checker(error)),
    }
}

fn world(domain: Domain) -> (Fx, ItemKey) {
    let mut world = Fx::new();
    let u32_ty = world.u32();
    let unit = world.unit();
    world.func("step", 0, &[u32_ty], u32_ty, Default::default());
    let owner = match domain {
        Domain::Using => {
            let alloc = world.strukt("Alloc", 0, &[("value", u32_ty)]);
            let cap = world.adt(alloc, &[]);
            let owner = world.func("probe", 0, &[cap], unit, Default::default());
            world.set_using_params(owner, &[UsingParam { name: Name::of("alloc"), mutbl: Mutbl::Not, param_index: 0 }]);
            owner
        }
        Domain::Expr | Domain::Pattern | Domain::Closure => world.func("probe", 0, &[u32_ty], unit, Default::default()),
        Domain::Generics => {
            let usize_ty = world.usize();
            let helper = world.func("helper", 2, &[], unit, Default::default());
            world.const_param(helper, 1, usize_ty);
            world.func("probe", 1, &[], unit, Default::default())
        }
        Domain::Arithmetic => world.func("probe", 0, &[], u32_ty, Default::default()),
        Domain::Macro => world.func("probe", 0, &[], unit, Default::default()),
    };
    world.finish();
    (world, owner)
}

fn exercise(source: &str, domain: Domain, plant: Plant) -> Result<(), Failure> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut file_text = FixedString::<4096>::new();
    write!(file_text, "{SUPPORT}{source}").unwrap();
    let eager = with alloc = alloc { ZirFile::parse(&file_text) }.map_err(|_| Failure::Parse("eager file"))?;
    let eager = guarded(eager, alloc);
    let lazy = with alloc = alloc { lower_file(file_text.as_bytes(), blaze_zir::Edition::CURRENT, Extensions::NONE) }
        .map_err(|_| Failure::Parse("outlined file"))?;
    let lazy = guarded(lazy, alloc);
    let eager_index = item(eager.view())?;
    let lazy_index = item(lazy.view())?;
    if eager.view().item_source_text(eager_index) != Some(source) || lazy.view().item_source_text(lazy_index) != Some(source) {
        return Err(Failure::Parse("item text"));
    }

    let (world, owner) = world(domain);
    let mut direct_types = PortableTys::new_in(alloc);
    let direct_body = direct(source, domain, owner, &mut direct_types, alloc)?;
    let expected = direct_body.view(direct_types.view());
    let mut eager_types = PortableTys::new_in(alloc);
    let converted = cursor(eager.view(), eager_index, domain, owner, plant.has(Plant::BreakMacro), &mut eager_types, alloc)?;
    // Plant faults in the borrowed view, copying only the columns we overwrite.
    let mut observed = converted.view(eager_types.view());
    let mut pats;
    let mut ranges;
    if plant.has(Plant::DropExpr) {
        observed.exprs = observed.exprs.split_last().ok_or(Failure::Structure("plant expression"))?.1;
    }
    if plant.has(Plant::SwapBinding) && domain == Domain::Pattern {
        pats = guarded(with alloc = alloc { blaze_own::cap::Vec::from_slice(observed.pats) }, alloc);
        let mut binds = pats.iter_mut().filter_map(|pat| match pat {
            Pat::Bind { name, .. } => Some(name),
            Pat::Missing | Pat::Wild | Pat::Tuple { .. } | Pat::Ref { .. } | Pat::Lit(_)
            | Pat::NegLit(_) | Pat::Path(_) | Pat::TupleStruct { .. } | Pat::Struct { .. }
            | Pat::Record { .. } | Pat::Or { .. } | Pat::Slice { .. } | Pat::Range { .. }
            | Pat::Regex { .. } => None,
        });
        let first = binds.next().ok_or(Failure::Structure("first planted binding"))?;
        let second = binds.find(|name| **name != *first).ok_or(Failure::Structure("distinct planted binding"))?;
        core::mem::swap(first, second);
        observed.pats = &pats;
    }
    if plant.has(Plant::DropUsing) && domain == Domain::Using {
        observed.params = observed.params.split_last().ok_or(Failure::Structure("plant using parameter"))?.1;
    }
    if plant.has(Plant::MoveSpan) {
        ranges = guarded(with alloc = alloc { blaze_own::cap::Vec::from_slice(observed.expr_ranges) }, alloc);
        ranges[observed.root.ix()].start += 1;
        observed.expr_ranges = &ranges;
    }

    let mut lazy_types = PortableTys::new_in(alloc);
    let lazy_body = cursor(lazy.view(), lazy_index, domain, owner, false, &mut lazy_types, alloc)?;
    // The independently materialized slab is a block. Restore its signature so the
    // checker sees the same parameter scope and item-relative coordinates.
    let lazy_item = ItemIdx(len32(lazy_index).map_err(|cause| Failure::ItemIndex("lazy", cause))?);
    let slab = with alloc = alloc { lazy.lower_body(lazy_item) }
        .map_err(|_| Failure::Parse("lazy body slab"))?;
    let slab = guarded(slab, alloc);
    let eager_view = eager.view();
    let eager_item = ItemIdx(len32(eager_index).map_err(|cause| Failure::ItemIndex("eager", cause))?);
    let block_range = eager_view.outline().item(eager_item)
        .and_then(|item| item.body()).ok_or(Failure::Parse("eager body range"))?;
    let slab_view = slab.view();
    let block = slab_view.outline().source();
    let body_inst = idx(eager_view.item_body_range[eager_index].start);
    let tokens = eager_view.inst_tokens[body_inst].as_range();
    if file_text.get(block_range.as_range()) != Some(block)
        || eager_view.raw_tokens.get(tokens) != Some(slab_view.raw_tokens)
    {
        return Err(Failure::Parse("materialized block"));
    }
    let mut materialized_text = FixedString::<4096>::new();
    let signature = source.strip_suffix(block).ok_or(Failure::Parse("materialized block range"))?;
    write!(materialized_text, "{signature}{block}").unwrap();
    let mut materialized_types = PortableTys::new_in(alloc);
    let materialized = direct(&materialized_text, domain, owner, &mut materialized_types, alloc)?;

    if domain == Domain::Using && (expected.params.len() != 1 || expected.with_blocks.is_empty()) {
        return Err(Failure::Structure("capability coverage"));
    }
    if domain == Domain::Macro && (expected.fmt_uses.is_empty()
        || !expected.exprs.iter().any(|e| matches!(e, Expr::Binary { .. })))
    {
        return Err(Failure::Structure("macro coverage"));
    }
    if domain == Domain::Closure && !expected.exprs.iter().any(|e| matches!(e, Expr::Closure { .. })) {
        return Err(Failure::Structure("closure coverage"));
    }
    let expected_check = checked(expected, &world, alloc)?;
    if matches!(domain, Domain::Arithmetic | Domain::Generics) && !expected_check.diags.is_empty() {
        return Err(Failure::Check("unexpected diagnostics"));
    }
    for (body, actual) in [
        (&converted, observed),
        (&lazy_body, lazy_body.view(lazy_types.view())),
        (&materialized, materialized.view(materialized_types.view())),
    ] {
        compare(expected, actual, domain, source)?;
        if body.path_marks != direct_body.path_marks || body.path_ns != direct_body.path_ns {
            return Err(Failure::Structure("path resolution context"));
        }
        if body.const_gaps != direct_body.const_gaps || body.inline_fors != direct_body.inline_fors {
            return Err(Failure::Structure("deferred conversion"));
        }
        let actual = checked(actual, &world, alloc)?;
        if actual.expr_ty.as_slice() != expected_check.expr_ty.as_slice()
            || actual.pat_ty.as_slice() != expected_check.pat_ty.as_slice()
            || actual.local_ty.as_slice() != expected_check.local_ty.as_slice()
            || actual.diags.as_slice() != expected_check.diags.as_slice()
            || actual.types.view().nodes().ne(expected_check.types.view().nodes())
            || actual.types.view().lists().ne(expected_check.types.view().lists())
        {
            return Err(Failure::Check("different checker output"));
        }
    }
    Ok(())
}

fn with_body(body: &str, value: u64) -> FixedString<2048> {
    let mut source = FixedString::new();
    write!(source, "fn probe(mut x: u32) {{ x += {value}u32; {body} }}").unwrap();
    source
}

fn special_source(domain: Domain, value: u64) -> FixedString<2048> {
    let mut source = FixedString::new();
    match domain {
        Domain::Generics => write!(source, "fn probe<T>() where T: Bound {{ let _ = helper::<T, {value}>(); }}"),
        Domain::Macro => write!(source, "fn probe() {{ let _ = {value}u32; {MACROS} }}"),
        Domain::Using => write!(
            source,
            "fn probe() using alloc: Alloc<'_> {{ let a = alloc; with alloc = a {{ let _ = (alloc, {value}u32); }} }}"
        ),
        Domain::Expr | Domain::Pattern | Domain::Closure | Domain::Arithmetic => unreachable!(),
    }.unwrap();
    source
}

fn generated(tape: &Tape) -> Result<(), Failure> {
    let value = tape.below(32, "literal");
    let domain = *tape.one_of(
        &[Domain::Expr, Domain::Pattern, Domain::Closure, Domain::Generics, Domain::Macro, Domain::Using],
        "body domain",
    );
    let source = match domain {
        Domain::Expr => with_body(tape.one_of(EXPRESSIONS, "expression form"), value),
        Domain::Pattern => with_body(tape.one_of(PATTERNS, "pattern form"), value),
        Domain::Closure => with_body(tape.one_of(CLOSURES, "closure form"), value),
        Domain::Generics | Domain::Macro | Domain::Using => special_source(domain, value),
        Domain::Arithmetic => unreachable!(),
    };
    exercise(&source, domain, Plant::None)
}

#[test]
fn only_written_matches_survive_the_synthetic_match_filter() {
    let alloc = blaze_own::testing::heap().alloc();
    let (_, owner) = world(Domain::Macro);
    for (source, matches, synthetic) in [
        ("fn probe() { if let Some(_) = x {} while let Some(_) = x {} let Some(_) = x else { return }; }", 0, 0),
        ("fn probe() { for _ in xs {} }", 2, 2),
        ("fn probe() { let _ = x?; }", 1, 1),
        ("fn probe() { let _ = x ?: 0; }", 1, 1),
        ("fn probe() { macro_rules! matches { () => { match x { A => true, _ => false } }; } let _ = matches!(); }", 1, 1),
        ("fn probe() { match x { A => true, _ => false } }", 1, 0),
    ] {
        let mut types = PortableTys::new_in(alloc);
        let body = direct(source, Domain::Macro, owner, &mut types, alloc).unwrap();
        let view = body.view(types.view());
        let ids = (0..=u32::MAX).zip(view.exprs.iter()).filter_map(|(i, expr)| {
            matches!(expr, Expr::Match { .. }).then_some(blaze_typeck::ExprId(i))
        });
        assert_eq!(ids.clone().count(), matches, "{source}");
        assert!(ids.take(synthetic).eq(view.synthetic_matches.iter().copied()), "{source}");
    }
}

#[test]
fn macro_written_match_inside_an_item_keeps_its_mark() {
    use blaze_expand::origin_column::OriginsRef;
    use blaze_zir::body::{lower_body_expanding_marked, mark_site::{ItemMarks, TextMark, TextMarks, column_of_copy}};

    let alloc = blaze_own::testing::heap().alloc();
    let (_, owner) = world(Domain::Macro);
    let text = "fn probe() { match x { _ => () } match y { _ => () } }";
    let mark = TextMark {
        site: expand_at().site,
        transparency: blaze_surface::Transparency::SemiOpaque,
        edition: MacroEdition::E2024,
        local_inner: false,
        hygiene: 1,
    };
    let marked = [(len32(text.find("match").unwrap()).expect("match offset fits u32"), mark)];
    let bytes = guarded(with alloc = alloc { column_of_copy(text, &marked).unwrap() }, alloc);
    let (column, _) = OriginsRef::open(&bytes).unwrap();
    let item = ItemMarks::of(text, TextMarks { text, column }).unwrap();
    let zir = lower_body_expanding_marked(
        item, Edition::E2024, &mut TestCfg, &mut NoModule, &mut Expander::new(false, alloc), alloc,
    ).unwrap();
    let mut types = PortableTys::new_in(alloc);
    let body = with alloc = alloc { to_typeck(&zir.view(), owner, &mut types, &mut WrittenTypes) }.unwrap();
    let first = body.exprs.iter().position(|e| matches!(e, Expr::Match { .. })).unwrap();
    let first = blaze_typeck::ExprId(len32(first).expect("test expression id fits u32"));
    assert_eq!(&body.synthetic_matches[..], &[first]);
}

#[test]
fn generated_bodies() {
    check(Config::cases(96), |tape| generated(tape).map_err(Broken::Oracle));
}

#[test]
fn planted_controls() {
    controls(Config::cases(1), |tape, plant| {
        let value = tape.below(32, "literal");
        // Every tape reaches a distinct pair of bindings, a macro with two arms,
        // and a `using` parameter. The pattern case also supplies an expr and root span.
        exercise(&with_body(PATTERNS[0], value), Domain::Pattern, plant).map_err(Broken::Oracle)?;
        for domain in [Domain::Macro, Domain::Using] {
            exercise(&special_source(domain, value), domain, plant).map_err(Broken::Oracle)?;
        }
        Ok(())
    });
}

#[test]
fn both_bridges_refuse_recovered_syntax_at_the_item_offset() {
    let alloc = blaze_own::testing::heap().alloc();
    let source = "fn probe() -> u32 { let n = 2u32 n }";
    let mut file_text = FixedString::<4096>::new();
    write!(file_text, "{SUPPORT}{source}").unwrap();
    let file = with alloc = alloc { lower_file(file_text.as_bytes(), blaze_zir::Edition::CURRENT, Extensions::NONE) }
        .expect("outline defers the erroneous block");
    let file = guarded(file, alloc);
    let view = file.view();
    let index = item(view).unwrap();
    let body = view.lower_item_body(index, &mut TestCfg, &mut NoModule, alloc).unwrap();
    assert!(body.view().body().is_some(), "recovery produced a body to type-check");
    let (_, owner) = world(Domain::Arithmetic);
    let mut types = PortableTys::new_in(alloc);
    let plain = with alloc = alloc { lower_zir_item_to_typeck(view, index, owner, &mut TestCfg, &mut NoModule, &mut types, &mut WrittenTypes) };
    let expanded = with alloc = alloc {
        lower_zir_item_to_typeck_expanding(
            view, index, owner, &mut TestCfg, &mut NoModule, &mut Expander::new(false, alloc),
            &mut types, &mut WrittenTypes,
        )
    };
    let offset = len32(source.find("2u32").unwrap() + "2u32".len()).expect("test offset fits u32");
    for result in [plain, expanded] {
        let Err(ZirTypeckError::LoweringDiag { kind: DiagKind::Syntax, range }) = result else {
            panic!("a recovered parser error must refuse conversion");
        };
        assert_eq!(range, blaze_surface::Range::new(offset, offset));
    }
}

#[test]
fn expanding_bridge_preserves_macro_refusals() {
    let alloc = blaze_own::testing::heap().alloc();
    let source = "fn probe() -> u32 { missing!(); 1u32 }";
    let file = with alloc = alloc { lower_file(source.as_bytes(), blaze_zir::Edition::CURRENT, Extensions::NONE) }
        .expect("outlined macro call");
    let file = guarded(file, alloc);
    let view = file.view();
    let index = item(view).unwrap();
    let (_, owner) = world(Domain::Arithmetic);
    let mut types = PortableTys::new_in(alloc);
    let result = with alloc = alloc {
        lower_zir_item_to_typeck_expanding(
            view, index, owner, &mut TestCfg, &mut NoModule, &mut Expander::new(false, alloc),
            &mut types, &mut WrittenTypes,
        )
    };
    let Err(ZirTypeckError::Unhandled { syntax: blaze_zir::SyntaxKind::MACRO_CALL, why: Why::NotExpanded, range }) = result else {
        panic!("a missing macro definition must refuse conversion");
    };
    assert_eq!(&source[idx(range.start)..idx(range.end)], "missing!()");
}

#[test]
fn targeted_body_forms() {
    check(Config::cases(1), |_| {
        for (domain, bodies) in [(Domain::Expr, EXPRESSIONS), (Domain::Pattern, PATTERNS), (Domain::Closure, CLOSURES)] {
            for body in bodies {
                exercise(&with_body(body, 3), domain, Plant::None).map_err(Broken::Oracle)?;
            }
        }
        for domain in [Domain::Generics, Domain::Macro, Domain::Using] {
            exercise(&special_source(domain, 4), domain, Plant::None).map_err(Broken::Oracle)?;
        }
        exercise(
            "fn probe() -> u32 { let n = 2u32; n * 3u32 + 1u32 }",
            Domain::Arithmetic, Plant::None,
        ).map_err(Broken::Oracle)
    });
}
