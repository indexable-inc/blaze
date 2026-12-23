//! `blaze-site-gen`: pure Blaze static site generator CLI driver over `bstd::fs` and `blaze-ecs`.
//!
//! Generates every HTML page, typed CSS stylesheet, `search.json`, `sitemap.xml`, and `.gen/`
//! metadata into `packages/site-web/dist/` and `packages/site-web/.gen/` with zero TypeScript, zero Bun/Node, and zero
//! hand-written `.css`/`.html`/`.flecs` files.

#![forbid(unsafe_code)]
#![feature(allocator_api, macro_attr, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]

use core::fmt;
use core::fmt::Write as _;

use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith as _, LinearGuard};
use blaze_site_gen::{BuildInputs, RenderBuffer, SiteGenError, generate_site};
use std::Cx;
use std::args::Args;
use std::entry::{Error, Status};
use std::fs::{Content, Dir, EntryKind, FsError, FsKind, ReadWrite, Unsynced, WalkError, WalkLimits};
use std::mem::Bytes;
use std::out::{Out, OutError};
use std::path::{Path, PathError};

const STATIC_WALK_LIMITS: WalkLimits = WalkLimits {
    folders: 4096,
    entries: 32_768,
    depth: 32,
};

#[derive(Debug)]
enum GenCliError {
    Format(fmt::Error),
    Path(PathError),
    Fs(FsError),
    Walk(WalkError<core::convert::Infallible>),
    Out(OutError),
    Site(SiteGenError),
    Utf8(&'static str, core::str::Utf8Error),
    Usage(&'static str),
}

impl fmt::Display for GenCliError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            GenCliError::Format(e) => write!(f, "formatting site summary: {e}"),
            GenCliError::Path(e) => write!(f, "{e}"),
            GenCliError::Fs(e) => write!(f, "{e}"),
            GenCliError::Walk(e) => write!(f, "{e}"),
            GenCliError::Out(e) => write!(f, "{e}"),
            GenCliError::Site(e) => write!(f, "{e}"),
            GenCliError::Utf8(file, e) => write!(f, "invalid UTF-8 in {file}: {e}"),
            GenCliError::Usage(msg) => f.write_str(msg),
        }
    }
}

impl core::error::Error for GenCliError {}

impl From<PathError> for GenCliError {
    fn from(e: PathError) -> Self {
        GenCliError::Path(e)
    }
}
impl From<FsError> for GenCliError {
    fn from(e: FsError) -> Self {
        GenCliError::Fs(e)
    }
}
impl From<OutError> for GenCliError {
    fn from(e: OutError) -> Self {
        GenCliError::Out(e)
    }
}
impl From<SiteGenError> for GenCliError {
    fn from(e: SiteGenError) -> Self {
        GenCliError::Site(e)
    }
}

fn read_asset<'a>(
    cx: &'a Cx,
    dir: &Dir<ReadWrite>,
    rel: &str,
    required: bool,
) -> Result<Bytes<'a>, GenCliError> {
    let p = Path::new(rel)?;
    let mut buf = Bytes::new_in(cx.frame(), "site asset");
    match dir.read_all(cx, &p, &mut buf) {
        Ok(_) => {}
        Err(e) if !required && e.kind == FsKind::NotFound => buf.clear(),
        Err(e) => return Err(GenCliError::Fs(e)),
    }
    Ok(buf)
}

fn copy_tree<'a>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    src_prefix: &str,
    dst: &Dir<ReadWrite>,
    alloc: Alloc<'a>,
) -> Result<usize, GenCliError> {
    let src_path = Path::new(src_prefix)?;
    if root.stat(cx, &src_path)?.is_none() {
        return Ok(0);
    }
    let mut rel_files = LinearGuard::new(Vec::new(), move |v: Vec<Path>| v.drop_with(alloc));
    let walk_res = root.walk(cx, Some(&src_path), STATIC_WALK_LIMITS, cx.frame(), |entries, enter| {
        for i in 0..entries.len() {
            match entries.kind(i) {
                EntryKind::Dir => {
                    enter.enter(i);
                }
                EntryKind::File => {
                    let path = entries.path(i)?;
                    with alloc = alloc {
                        rel_files.try_push(path).map_err(|r| SiteGenError::Alloc(r.why))?;
                    }
                }
                EntryKind::Link
                | EntryKind::Other
                | EntryKind::Gone
                | EntryKind::Unknown => {}
            }
        }
        Ok::<(), GenCliError>(())
    });
    match walk_res {
        Ok(_) => {}
        Err(WalkError::Fs(e)) => return Err(GenCliError::Fs(e)),
        Err(WalkError::Name(e)) => return Err(GenCliError::Path(e)),
        Err(WalkError::Visit(e)) => return Err(e),
        Err(WalkError::Limit { folder, limit }) => {
            return Err(GenCliError::Walk(WalkError::Limit { folder, limit }));
        }
        Err(WalkError::NotAFolder { entry, kind }) => {
            return Err(GenCliError::Walk(WalkError::NotAFolder { entry, kind }));
        }
        Err(WalkError::NoSuchEntry { folder, index }) => {
            return Err(GenCliError::Walk(WalkError::NoSuchEntry { folder, index }));
        }
    }

    rel_files.as_mut_slice().sort_unstable();
    let mut copied = 0usize;
    let mut buf = Bytes::new_in(cx.frame(), "static copy");
    for p in rel_files.as_slice() {
        let s = p.as_str();
        let tail = s
            .strip_prefix(src_prefix)
            .and_then(|t| t.strip_prefix('/'))
            .ok_or(GenCliError::Usage("static asset outside source directory"))?;
        let dst_p = Path::new(tail)?;
        buf.clear();
        root.read_all(cx, p, &mut buf)?;
        dst.publish_unsynced(cx, &dst_p, Content::bytes(buf.as_slice()), Unsynced::No)?;
        copied += 1;
    }
    Ok(copied)
}

#[std::main(root = dir("."))]
fn main(
    cx: &Cx,
    out: Out,
    args: Args,
    heap: std::mem::Heap,
    root: Dir<ReadWrite>,
) -> Result<Status, Error> {
    let heap = heap.root();
    let alloc = heap.alloc();

    let mut out_dir = "packages/site-web/dist";
    let mut gen_dir = "packages/site-web/.gen";
    let mut wasm_override = None;
    let mut iter = args.each().skip(1);
    while let Some(arg) = iter.next() {
        match arg {
            "--out" => {
                out_dir = iter.next().ok_or(GenCliError::Usage("expected path after --out"))?;
            }
            "--gen" => {
                gen_dir = iter.next().ok_or(GenCliError::Usage("expected path after --gen"))?;
            }
            "--wasm" => {
                wasm_override = Some(iter.next().ok_or(GenCliError::Usage("expected path after --wasm"))?);
            }
            "--help" | "-h" => {
                let msg = "usage: blaze-site-gen [--out <dist-dir>] [--gen <gen-dir>] [--wasm <wasm-path>]\n";
                out.write_all(cx, msg.as_bytes()).map_err(GenCliError::from)?;
                return Ok(Status::OK);
            }
            _ => return Err(Error::from(GenCliError::Usage("unknown argument; pass --help"))),
        }
    }

    let dist = root.subdir(&Path::new(out_dir).map_err(GenCliError::from)?);
    let meta = root.subdir(&Path::new(gen_dir).map_err(GenCliError::from)?);
    let yc_bytes = read_asset(cx, &root, "packages/site/assets/yc.svg", false)?;
    let sig_bytes = read_asset(cx, &root, "packages/site/assets/signature.svg", false)?;
    let tweets_bytes = read_asset(cx, &root, "packages/site-web/gen/tweets.json", false)?;
    let github_bytes = read_asset(cx, &root, "packages/site-web/gen/github.json", false)?;
    let brand_bytes = read_asset(cx, &root, "packages/site-web/gen/brand.json", false)?;
    let shim_bytes = read_asset(cx, &root, "packages/site-web/static/blaze_shim.js", false)?;
    let wasm_path = wasm_override.unwrap_or("packages/site-web/static/blaze_site.wasm");
    let wasm_bytes = read_asset(cx, &root, wasm_path, wasm_override.is_some())?;
    if wasm_override.is_some() && wasm_bytes.is_empty() {
        return Err(Error::from(GenCliError::Usage("--wasm requires a nonempty file")));
    }

    let inputs = BuildInputs {
        yc_svg: core::str::from_utf8(yc_bytes.as_slice())
            .map_err(|e| GenCliError::Utf8("yc.svg", e))?.trim(),
        signature_svg: core::str::from_utf8(sig_bytes.as_slice())
            .map_err(|e| GenCliError::Utf8("signature.svg", e))?.trim(),
        tweets_json: core::str::from_utf8(tweets_bytes.as_slice())
            .map_err(|e| GenCliError::Utf8("tweets.json", e))?,
        github_json: core::str::from_utf8(github_bytes.as_slice())
            .map_err(|e| GenCliError::Utf8("github.json", e))?,
        brand_json: core::str::from_utf8(brand_bytes.as_slice())
            .map_err(|e| GenCliError::Utf8("brand.json", e))?,
        shim_js_bytes: shim_bytes.as_slice(),
        wasm_bytes: wasm_bytes.as_slice(),
    };

    let generated = generate_site(&inputs, alloc).map_err(GenCliError::from)?;
    let generated = LinearGuard::new(generated, move |files| files.drop_with_alloc_elems(alloc));
    for file in generated.as_slice() {
        let dir = if file.is_gen_meta { &meta } else { &dist };
        let p = Path::new(file.rel_path).map_err(GenCliError::from)?;
        dir.publish_unsynced(cx, &p, Content::bytes(file.bytes.as_slice()), Unsynced::No)
            .map_err(GenCliError::from)?;
    }

    // Publish the exact --wasm bytes hashed above after copying any bundled default.
    let copied = copy_tree(cx, &root, "packages/site-web/static", &dist, alloc)?;
    if wasm_override.is_some() {
        let p = Path::new("blaze_site.wasm").map_err(GenCliError::from)?;
        dist.publish_unsynced(cx, &p, Content::bytes(wasm_bytes.as_slice()), Unsynced::No)
            .map_err(GenCliError::from)?;
    }
    for &(src, dst_leaf) in &[
        ("packages/site-web/install.sh", "install.sh"),
        ("packages/site-web/install.ps1", "install.ps1"),
        ("packages/site-web/paper/blaze.pdf", "paper.pdf"),
    ] {
        let data = read_asset(cx, &root, src, false)?;
        if !data.is_empty() {
            let p = Path::new(dst_leaf).map_err(GenCliError::from)?;
            dist.publish_unsynced(cx, &p, Content::bytes(data.as_slice()), Unsynced::No)
                .map_err(GenCliError::from)?;
        }
    }

    let mut summary = RenderBuffer::new_in(128, alloc);
    writeln!(
        summary,
        "blaze-site-gen: wrote {} generated files and copied {} static assets into {}",
        generated.len(),
        copied,
        out_dir
    ).map_err(GenCliError::Format)?;
    let summary = summary.as_str().map_err(SiteGenError::Alloc).map_err(GenCliError::from)?;
    out.write_all(cx, summary.as_bytes()).map_err(GenCliError::from)?;
    Ok(Status::OK)
}
