//! Production source traversal and ZIR/AIR corpus verification, shared with integration tests.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use blaze_air::{AirFunc, AirInstruction, AirLayout, AirToSink, SsaSink, StageB, compile};
use blaze_air::native::{DirectAArch64Sink, NativeEmitError};
use blaze_air::tys::{AirRecordInput, AirRecordView, encode_air_record, open_air_record};
use blaze_emit::opt::direct_isel::DirectIselError;
use blaze_zir::{Alloc, DropWith, Heap, ItemKind, LinearGuard, NONE, ZirFile, ZirView};

pub const RUNG3_CRATES: &[&str] = &["blaze-cli", "blaze-emit", "blaze-export"];

/// Verification counts for one production crate, in corpus traversal order.
#[derive(Debug, PartialEq, Eq)]
pub struct CrateCounts {
    pub name: &'static str,
    pub files: usize,
    pub verified_files: usize,
    pub items: usize,
    pub functions: usize,
    pub lowered: usize,
    pub native_emitted: usize,
    pub rejected: usize,
}

/// A verification failure together with counts for every crate completed before the failure.
#[derive(Debug)]
pub struct VerificationError {
    pub counts: Vec<CrateCounts>,
    pub message: String,
}

impl std::fmt::Display for VerificationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(&self.message, formatter)
    }
}

#[derive(Default)]
pub(super) struct StreamSummary {
    blocks: usize,
    pub(super) instructions: u32,
    expected_blocks: usize,
}

impl SsaSink for StreamSummary {
    type Error = &'static str;

    fn begin_function(&mut self, layout: AirLayout<'_>) -> Result<(), Self::Error> {
        self.expected_blocks = layout.block_starts.len();
        Ok(())
    }

    fn begin_block(&mut self, label: u32, _kind: u8) -> Result<(), Self::Error> {
        if label != self.instructions {
            return Err("AIR block label is out of order");
        }
        self.blocks += 1;
        Ok(())
    }

    fn instruction(&mut self, instruction: AirInstruction<'_>) -> Result<(), Self::Error> {
        if instruction.index != self.instructions {
            return Err("AIR instruction is out of order");
        }
        self.instructions += 1;
        Ok(())
    }

    fn end_function(&mut self) -> Result<(), Self::Error> {
        if self.blocks != self.expected_blocks {
            return Err("AIR block directory and stream disagree");
        }
        Ok(())
    }
}

pub(super) fn sources(directory: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    for entry in std::fs::read_dir(directory)
        .map_err(|why| format!("read {}: {why}", directory.display()))?
    {
        let entry = entry.map_err(|why| format!("read entry in {}: {why}", directory.display()))?;
        let path = entry.path();
        let kind = entry.file_type().map_err(|why| format!("stat {}: {why}", path.display()))?;
        if kind.is_dir() {
            sources(&path, out)?;
        } else if kind.is_file() && path.extension().is_some_and(|extension| extension == "rs") {
            out.push(path);
        }
    }
    Ok(())
}

pub(super) fn trivia_insert_at(text: &str, file: &ZirFile) -> usize {
    // Keep the entire script preamble ahead of the edit, including any shebang
    // and frontmatter. For an itemless script the caller inserts at EOF.
    file.item_tokens.first()
        .and_then(|item| file.token_ranges.get(item.start as usize))
        .map_or(text.len(), |token| token.start as usize)
}

pub(super) fn check_zir(path: &Path, text: &str, file: &ZirFile) -> Result<(), String>
    using alloc: Alloc<'_>
{
    let bytes = blaze_format::to_bytes(file, blaze_format::Own(alloc));
    let decoded = ZirView::read(&bytes)
        .map_err(|why| format!("{}: read BZZIR01: {why:?}", path.display()))?;
    if decoded != file.view() {
        return Err(format!("{}: BZZIR01 round-trip changed columns", path.display()));
    }
    let topology = decoded.item_bp_tree();
    if topology.len() as usize != decoded.item_parent.len()
        || decoded.item_parent.iter().enumerate().any(|(item, &parent)| {
            topology.parent(item as u32).unwrap_or(NONE) != parent
        })
    {
        return Err(format!("{}: BPT1 disagrees with the item directory", path.display()));
    }

    let leading = trivia_insert_at(text, file);
    let edited = format!("{}\n// Trivia before existing items\n{}\n// Unrelated item\nconst __ZIR_DIGEST_PROBE: () = ();\n",
        &text[..leading], &text[leading..]);
    let shifted = LinearGuard::new(
        ZirFile::parse(&edited)
            .map_err(|why| format!("{}: parse edited source: {why:?}", path.display()))?,
        |file: ZirFile| file.drop_with(alloc),
    );
    if shifted.item_count() != file.item_count() + 1
        || shifted.item_sig_hash.get(..file.item_count()) != Some(decoded.item_sig_hash)
        || shifted.item_body_hash.get(..file.item_count()) != Some(decoded.item_body_hash)
    {
        return Err(format!("{}: digest drift after an unrelated edit", path.display()));
    }
    Ok(())
}

/// Verify Rust sources in the requested production crates.
///
/// Every Rust source must pass ZIR round-trip and digest checks. Function bodies outside the
/// supported scalar subset are counted as rejected; admitted bodies must verify and stream.
/// `VerificationError` retains completed crate counts; file diagnostics go to stderr in path order.
pub fn verify(
    root: &Path, names: &[&'static str], heap: &Heap,
) -> Result<Vec<CrateCounts>, VerificationError> {
    let mut counts = Vec::new();
    let mut failures = 0;
    let parallelism = std::thread::available_parallelism()
        .map_err(|why| VerificationError {
            counts: Vec::new(),
            message: format!("determine corpus verification parallelism: {why}"),
        })?
        .get()
        .min(8);
    for &name in names {
        let mut files = Vec::new();
        if let Err(message) = sources(&root.join("crates").join(name), &mut files) {
            return Err(VerificationError { counts, message });
        }
        files.sort();
        if files.is_empty() {
            return Err(VerificationError {
                counts,
                message: format!("{name}: no Rust sources"),
            });
        }
        let mut schedule = Vec::with_capacity(files.len());
        for (index, path) in files.iter().enumerate() {
            let size = std::fs::metadata(path).map_err(|why| VerificationError {
                counts: std::mem::take(&mut counts),
                message: format!("stat {}: {why}", path.display()),
            })?.len();
            schedule.push((std::cmp::Reverse(size), index));
        }
        schedule.sort_unstable();
        let next = AtomicUsize::new(0);
        let workers = parallelism.min(files.len());
        let (total, diagnostics) = std::thread::scope(|scope| {
            let mut jobs = Vec::with_capacity(workers);
            for _ in 0..workers {
                let (next, schedule, files) = (&next, &schedule, &files);
                jobs.push(scope.spawn(move || {
                    let alloc = heap.alloc();
                    let mut partial = empty_counts(name);
                    let mut diagnostics = Vec::new();
                    // The queue only assigns indices into the immutable schedule.
                    while let Some(&(_, index)) = schedule.get(next.fetch_add(1, Ordering::Relaxed)) {
                        let mut file_diagnostics = Vec::new();
                        with alloc = alloc {
                            verify_file(&files[index], &mut partial, &mut file_diagnostics);
                        }
                        if !file_diagnostics.is_empty() {
                            diagnostics.push((index, file_diagnostics));
                        }
                    }
                    (partial, diagnostics)
                }));
            }
            let mut total = empty_counts(name);
            total.files = files.len();
            let mut diagnostics = Vec::new();
            for job in jobs {
                let (partial, messages) = job.join().expect("corpus verification worker panicked");
                total.verified_files += partial.verified_files;
                total.items += partial.items;
                total.functions += partial.functions;
                total.lowered += partial.lowered;
                total.native_emitted += partial.native_emitted;
                total.rejected += partial.rejected;
                diagnostics.extend(messages);
            }
            diagnostics.sort_unstable_by_key(|(index, _)| *index);
            (total, diagnostics)
        });
        counts.push(total);
        for (_, messages) in diagnostics {
            failures += messages.len();
            for message in messages {
                eprintln!("{message}");
            }
        }
    }
    if failures != 0 {
        return Err(VerificationError {
            counts,
            message: format!("{failures} failures during ZIR/AIR corpus verification"),
        });
    }
    Ok(counts)
}

fn empty_counts(name: &'static str) -> CrateCounts {
    CrateCounts {
        name, files: 0, verified_files: 0, items: 0, functions: 0,
        lowered: 0, native_emitted: 0, rejected: 0,
    }
}

fn verify_file(path: &Path, counts: &mut CrateCounts, diagnostics: &mut Vec<String>)
    using alloc: Alloc<'_>
{
    let text = match std::fs::read_to_string(path) {
        Ok(text) => text,
        Err(why) => {
            diagnostics.push(format!("read {}: {why}", path.display()));
            return;
        }
    };
    let file = match ZirFile::parse(&text) {
        Ok(file) => LinearGuard::new(file, |file: ZirFile| file.drop_with(alloc)),
        Err(why) => {
            diagnostics.push(format!("{}: parse: {why:?}", path.display()));
            return;
        }
    };
    if let Err(why) = check_zir(path, &text, &file) {
        diagnostics.push(why);
    } else {
        counts.verified_files += 1;
        counts.items += file.item_count();
    }
    for item in 0..file.item_count() {
        if file.item_kind[item] != ItemKind::Fn as u8 || file.item_body_range[item].is_empty() {
            continue;
        }
        counts.functions += 1;
        let result = compile(&file, item).and_then(|stage_a| {
            with alloc = alloc {
                let identity = stage_a.buffer_identity();
                let stage_b = stage_a.lower()?;
                assert_eq!(identity, stage_b.buffer_identity());
                Ok(stage_b)
            }
        });
        match result {
            Ok(stage_b) => {
                let stage_b = LinearGuard::new(stage_b, |air: AirFunc<StageB>| air.drop_with(alloc));
                match verify_air_record(&stage_b) {
                    Ok(emitted) => {
                        counts.lowered += 1;
                        counts.native_emitted += usize::from(emitted);
                    }
                    Err(why) => {
                        diagnostics.push(format!("{}::{}: {why}", path.display(), file.item_name_text(item)));
                    }
                }
            }
            Err(why) => {
                why.drop_with(alloc);
                counts.rejected += 1;
            }
        }
    }
}

fn verify_air_record(air: &AirFunc<StageB>) -> Result<bool, String> using alloc: Alloc<'_> {
    let proof = air.verify().map_err(|why| why.describe(alloc, |why| format!("verify AIR: {why}")))?;
    let bytes = encode_air_record(AirRecordInput::StageB(proof), blaze_format::Own(alloc));
    let view = open_air_record(&bytes).map_err(|why| {
        let message = format!("open BZAIR01: {why}");
        why.drop_with(alloc);
        message
    })?;
    let AirRecordView::StageB(view) = view else {
        return Err("BZAIR01 changed the AIR stage".to_owned());
    };
    let reopened = LinearGuard::new(
        view.to_owned().map_err(|why| {
            let message = format!("reopen BZAIR01: {why}");
            why.drop_with(alloc);
            message
        })?,
        |air: AirFunc<StageB>| air.drop_with(alloc),
    );
    let proof = reopened
        .verify()
        .map_err(|why| why.describe(alloc, |why| format!("verify BZAIR01: {why}")))?;
    let mut stream = StreamSummary::default();
    AirToSink::emit(&proof, &mut stream).map_err(|why| format!("stream BZAIR01: {why}"))?;
    if stream.instructions as usize != air.ops.len() {
        return Err("BZAIR01 stream changed the instruction count".to_owned());
    }
    if proof.to_record(blaze_format::Own(alloc)).as_slice() != bytes.as_slice() {
        return Err("BZAIR01 changed after reopening".to_owned());
    }
    let emitted = match DirectAArch64Sink::emit(&proof, alloc) {
        Ok(output) => {
            assert_eq!(output.stats.lir_op_allocs, 0);
            true
        }
        Err(NativeEmitError::UnsupportedOp { .. } | NativeEmitError::UnsupportedType(_)
            | NativeEmitError::UnsupportedAbi { .. } | NativeEmitError::UnsupportedBlock { .. }
            | NativeEmitError::UnsupportedDrop { .. } | NativeEmitError::ValueOrder { .. }
            | NativeEmitError::EnumCapacity { .. }
            | NativeEmitError::Isel(DirectIselError::UnsupportedOp { .. })) => false,
        Err(why) => return Err(format!("emit native AArch64: {why}")),
    };
    Ok(emitted)
}
