//! `blaze-site-gen`: pure Blaze static site generator CLI driver over `bstd::fs` and `blaze-ecs`.
//!
//! Generates every HTML page, typed CSS stylesheet, `search.json`, `sitemap.xml`, and `.gen/`
//! metadata into `site/dist/` and `site/.gen/` with zero TypeScript, zero Bun/Node, and zero
//! hand-written `.css`/`.html`/`.flecs` files.

#![forbid(unsafe_code)]
#![feature(allocator_api, macro_attr, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]

use core::fmt;
use core::fmt::Write as _;

use blaze_own::{Alloc, String as OwnString, Vec as OwnVec};
use blaze_site_gen::{BuildInputs, SiteGenError, generate_site};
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
    Path(PathError),
    Fs(FsError),
    Walk(WalkError<core::convert::Infallible>),
    Out(OutError),
    Site(SiteGenError),
    Usage(&'static str),
}

impl fmt::Display for GenCliError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            GenCliError::Path(e) => write!(f, "{e}"),
            GenCliError::Fs(e) => write!(f, "{e}"),
            GenCliError::Walk(e) => write!(f, "{e}"),
            GenCliError::Out(e) => write!(f, "{e}"),
            GenCliError::Site(e) => write!(f, "{e}"),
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
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    rel: &str,
    required: bool,
    alloc: Alloc<'a>,
) -> Result<OwnVec<u8, Alloc<'a>>, GenCliError> {
    let mut out = OwnVec::new_in(alloc);
    let p = Path::new(rel)?;
    let mut buf = Bytes::new_in(cx.frame(), "site asset");
    match dir.read_all(cx, &p, &mut buf) {
        Ok(_) => out.extend_from_slice(buf.as_slice()),
        Err(e) if !required && e.kind == FsKind::NotFound => {}
        Err(e) => return Err(GenCliError::Fs(e)),
    }
    Ok(out)
}

fn copy_tree<'a>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    src_prefix: &str,
    dst_prefix: &str,
    alloc: Alloc<'a>,
) -> Result<usize, GenCliError> {
    let Ok(src_path) = Path::new(src_prefix) else { return Ok(0) };
    if root.stat(cx, &src_path)?.is_none() {
        return Ok(0);
    }
    let mut rel_files: OwnVec<Path, Alloc<'a>> = OwnVec::new_in(alloc);
    let walk_res = root.walk(cx, Some(&src_path), STATIC_WALK_LIMITS, cx.frame(), |entries, enter| {
        for i in 0..entries.len() {
            match entries.kind(i) {
                EntryKind::Dir => {
                    enter.enter(i);
                }
                EntryKind::File => {
                    rel_files.push(entries.path(i)?);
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

    let mut copied = 0usize;
    let mut buf = Bytes::new_in(cx.frame(), "static copy");
    let mut dst_str = OwnString::new_in(alloc);
    for p in rel_files.as_slice() {
        let s = p.as_str();
        let tail = s
            .strip_prefix(src_prefix)
            .and_then(|t| t.strip_prefix('/'))
            .unwrap_or(s);
        dst_str.clear();
        dst_str.push_str(dst_prefix);
        dst_str.push('/');
        dst_str.push_str(tail);
        let dst_p = Path::new(dst_str.as_str())?;
        buf.clear();
        root.read_all(cx, p, &mut buf)?;
        root.publish_unsynced(cx, &dst_p, Content::bytes(buf.as_slice()), Unsynced::No)?;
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

    let mut out_dir = "site/dist";
    let mut gen_dir = "site/.gen";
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

    let yc_bytes = read_asset(cx, &root, "crates/blaze-site/assets/yc.svg", false, alloc)?;
    let sig_bytes = read_asset(cx, &root, "crates/blaze-site/assets/signature.svg", false, alloc)?;
    let tweets_bytes = read_asset(cx, &root, "site/gen/tweets.json", false, alloc)?;
    let github_bytes = read_asset(cx, &root, "site/gen/github.json", false, alloc)?;
    let brand_bytes = read_asset(cx, &root, "site/gen/brand.json", false, alloc)?;
    let shim_bytes = read_asset(cx, &root, "site/static/blaze_shim.js", false, alloc)?;
    let wasm_path = wasm_override.unwrap_or("site/static/blaze_site.wasm");
    let wasm_bytes = read_asset(cx, &root, wasm_path, wasm_override.is_some(), alloc)?;
    if wasm_override.is_some() && wasm_bytes.is_empty() {
        return Err(Error::from(GenCliError::Usage("--wasm requires a nonempty file")));
    }

    let inputs = BuildInputs {
        yc_svg: core::str::from_utf8(yc_bytes.as_slice()).unwrap_or("").trim(),
        signature_svg: core::str::from_utf8(sig_bytes.as_slice()).unwrap_or("").trim(),
        tweets_json: core::str::from_utf8(tweets_bytes.as_slice()).unwrap_or("{}"),
        github_json: core::str::from_utf8(github_bytes.as_slice()).unwrap_or("{}"),
        brand_json: core::str::from_utf8(brand_bytes.as_slice()).unwrap_or("{}"),
        shim_js_bytes: shim_bytes.as_slice(),
        wasm_bytes: wasm_bytes.as_slice(),
    };

    let generated = generate_site(&inputs, alloc).map_err(GenCliError::from)?;
    let mut joined = OwnString::new_in(alloc);
    for file in generated.as_slice() {
        joined.clear();
        joined.push_str(if file.is_gen_meta { gen_dir } else { out_dir });
        joined.push('/');
        joined.push_str(file.rel_path.as_str());
        let p = Path::new(joined.as_str()).map_err(GenCliError::from)?;
        root.publish_unsynced(cx, &p, Content::bytes(file.bytes.as_slice()), Unsynced::No)
            .map_err(GenCliError::from)?;
    }

    // Publish the exact --wasm bytes hashed above after copying any bundled default.
    let copied = copy_tree(cx, &root, "site/static", out_dir, alloc)?;
    if wasm_override.is_some() {
        joined.clear();
        joined.push_str(out_dir);
        joined.push_str("/blaze_site.wasm");
        let p = Path::new(joined.as_str()).map_err(GenCliError::from)?;
        root.publish_unsynced(cx, &p, Content::bytes(wasm_bytes.as_slice()), Unsynced::No)
            .map_err(GenCliError::from)?;
    }
    for &(src, dst_leaf) in &[
        ("site/install.sh", "install.sh"),
        ("site/install.ps1", "install.ps1"),
        ("docs/paper/blaze.pdf", "paper.pdf"),
    ] {
        let data = read_asset(cx, &root, src, false, alloc)?;
        if !data.is_empty() {
            joined.clear();
            joined.push_str(out_dir);
            joined.push('/');
            joined.push_str(dst_leaf);
            let p = Path::new(joined.as_str()).map_err(GenCliError::from)?;
            root.publish_unsynced(cx, &p, Content::bytes(data.as_slice()), Unsynced::No)
                .map_err(GenCliError::from)?;
        }
    }

    let mut summary = OwnString::with_capacity_in(128, alloc);
    let _ = writeln!(
        summary,
        "blaze-site-gen: wrote {} generated files and copied {} static assets into {}",
        generated.len(),
        copied,
        out_dir
    );
    out.write_all(cx, summary.as_bytes()).map_err(GenCliError::from)?;
    Ok(Status::OK)
}
