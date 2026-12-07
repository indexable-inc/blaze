//! Production source traversal and ZIR/AIR corpus verification, shared with integration tests.

use std::path::{Path, PathBuf};

use blaze_air::{AirFunc, AirInstruction, AirLayout, AirToSink, SsaSink, StageB, compile};
use blaze_zir::{Alloc, DropWith, ItemKind, LinearGuard, ZirFile, ZirView};

/// Verification counts for one production crate, in corpus traversal order.
#[derive(Debug, PartialEq, Eq)]
pub struct CrateCounts {
    pub name: &'static str,
    pub files: usize,
    pub verified_files: usize,
    pub items: usize,
    pub functions: usize,
    pub lowered: usize,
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

pub(super) fn check_zir(path: &Path, text: &str, file: &ZirFile) -> Result<(), String>
    using alloc: Alloc<'_>
{
    let bytes = blaze_format::to_bytes(file, blaze_format::Own(alloc));
    let decoded = ZirView::read(&bytes)
        .map_err(|why| format!("{}: read BZZIR01: {why:?}", path.display()))?;
    if decoded != file.view() {
        return Err(format!("{}: BZZIR01 round-trip changed columns", path.display()));
    }

    let edited = format!("{text}\n// Unrelated item and trailing comment\nconst __ZIR_DIGEST_PROBE: () = ();\n");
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

/// Verify the real `blaze-cas`, `blaze-std`, and `blaze-core` source trees under a checkout.
///
/// Every Rust source must pass ZIR round-trip and digest checks. Function bodies outside the
/// supported scalar subset are counted as rejected; admitted bodies must verify and stream.
/// `VerificationError` retains completed crate counts; parse/digest diagnostics go to stderr.
pub fn verify(root: &Path, names: &[&'static str]) -> Result<Vec<CrateCounts>, VerificationError>
    using alloc: Alloc<'_>
{
    let mut counts = Vec::new();
    let mut failures = 0;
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
        let mut verified_files = 0;
        let mut items = 0;
        let mut functions = 0;
        let mut lowered = 0;
        let mut rejected = 0;
        for path in &files {
            let text = match std::fs::read_to_string(path) {
                Ok(text) => text,
                Err(why) => {
                    return Err(VerificationError {
                        counts,
                        message: format!("read {}: {why}", path.display()),
                    });
                }
            };
            let file = match ZirFile::parse(&text) {
                Ok(file) => LinearGuard::new(file, |file: ZirFile| file.drop_with(alloc)),
                Err(why) => {
                    eprintln!("{}: parse: {why:?}", path.display());
                    failures += 1;
                    continue;
                }
            };
            if let Err(why) = check_zir(path, &text, &file) {
                eprintln!("{why}");
                failures += 1;
            } else {
                verified_files += 1;
                items += file.item_count();
            }
            for item in 0..file.item_count() {
                if file.item_kind[item] != ItemKind::Fn as u8 || file.item_body_range[item].is_empty() {
                    continue;
                }
                functions += 1;
                let result = compile(&file, item).and_then(|stage_a| {
                    let identity = stage_a.buffer_identity();
                    let stage_b = stage_a.lower()?;
                    assert_eq!(identity, stage_b.buffer_identity());
                    Ok(stage_b)
                });
                match result {
                    Ok(stage_b) => {
                        match verify_air_record(&stage_b) {
                            Ok(()) => lowered += 1,
                            Err(why) => {
                                eprintln!("{}::{}: {why}", path.display(), file.item_name_text(item));
                                failures += 1;
                            }
                        }
                    }
                    Err(_) => rejected += 1,
                }
            }
        }
        counts.push(CrateCounts {
            name,
            files: files.len(),
            verified_files,
            items,
            functions,
            lowered,
            rejected,
        });
    }
    if failures != 0 {
        return Err(VerificationError {
            counts,
            message: format!("{failures} failures during ZIR/AIR corpus verification"),
        });
    }
    Ok(counts)
}

fn verify_air_record(air: &AirFunc<StageB>) -> Result<(), String> using alloc: Alloc<'_> {
    let proof = air.verify().map_err(|why| format!("verify AIR: {why}"))?;
    let bytes = proof.to_record(blaze_format::Own(alloc));
    let reopened = AirFunc::<StageB>::read_record(&bytes)
        .map_err(|why| format!("reopen BZAIR01: {why}"))?;
    let proof = reopened.verify().map_err(|why| format!("verify BZAIR01: {why}"))?;
    let mut stream = StreamSummary::default();
    AirToSink::emit(&proof, &mut stream).map_err(|why| format!("stream BZAIR01: {why}"))?;
    if stream.instructions as usize != air.ops.len() {
        return Err("BZAIR01 stream changed the instruction count".to_owned());
    }
    if proof.to_record(blaze_format::Own(alloc)).as_slice() != bytes.as_slice() {
        return Err("BZAIR01 changed after reopening".to_owned());
    }
    Ok(())
}
