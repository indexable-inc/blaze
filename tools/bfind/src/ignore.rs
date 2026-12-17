//! Zero-overhead noise directory pruning, file-type classification, project-root detection,
//! and pre-compiled hierarchical `.gitignore` / `.ignore` rule evaluation.
//!
//! Each rule is classified once when loaded:
//! `Exact` -> `Suffix` (`*.o`, `*.log`) -> `Prefix` (`build-*`) -> `Contains` (`*cache*`) ->
//! `Glob` (iterative, allocation-free `blaze_glob::PathPattern`).
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, zero `unsafe`, explicit allocators.

use blaze_glob::PathPattern;
use bfind_expr::GuardedVec;
use blaze_own::{AllocFailure, SharedAlloc, ThinStr};

use crate::tokenize::{eq_ignore_ascii_case, file_extension};

pub const MAX_GITIGNORE_BYTES: usize = 128 << 10;
const MAX_IGNORE_LINE: usize = 4096;
const MAX_IGNORE_RULES: usize = 16_384;

/// Coarse file category driving both content-scan skipping and ranking priors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileClass {
    /// Binary / media / archive / compiled artifact — never opened for content search!
    Binary,
    /// Lockfile, minified bundle, sourcemap, snapshot — deprioritized in ranking.
    LockOrGenerated,
    /// Source code, shell scripts, build files — highest content prior.
    Code,
    /// Markdown, prose docs, READMEs — high content prior.
    Doc,
    /// JSON, TOML, YAML, INI, env configs — normal content prior.
    Config,
    /// Other text / unknown extension — scanned with NUL-byte binary check.
    OtherText,
}

impl FileClass {
    /// Returns true if this file should be skipped for content scanning (zero `openat`!).
    #[inline(always)]
    pub const fn skip_content_scan(self) -> bool {
        matches!(self, FileClass::Binary)
    }

    /// Prior multiplier applied during ranking.
    #[inline(always)]
    pub const fn rank_prior(self) -> f32 {
        match self {
            FileClass::Code => 1.08,
            FileClass::Doc => 1.05,
            FileClass::Config => 0.96,
            FileClass::OtherText => 0.92,
            FileClass::LockOrGenerated => 0.25,
            FileClass::Binary => 0.55,
        }
    }

    /// Stable wire tag for persistent index serialization.
    #[inline(always)]
    pub const fn to_u8(self) -> u8 {
        match self {
            FileClass::Binary => 0,
            FileClass::LockOrGenerated => 1,
            FileClass::Code => 2,
            FileClass::Doc => 3,
            FileClass::Config => 4,
            FileClass::OtherText => 5,
        }
    }

    /// Decodes a wire tag back into a [`FileClass`].
    #[inline(always)]
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(FileClass::Binary),
            1 => Some(FileClass::LockOrGenerated),
            2 => Some(FileClass::Code),
            3 => Some(FileClass::Doc),
            4 => Some(FileClass::Config),
            5 => Some(FileClass::OtherText),
            _ => None,
        }
    }
}

/// Fast O(1) directory noise check: prunes build outputs, VCS internals, and package caches
/// BEFORE ever calling `openat` on them!
#[inline]
pub fn is_default_noise_dir(name: &str) -> bool {
    matches!(
        name,
        ".git"
            | ".bgit"
            | ".hg"
            | ".svn"
            | ".jj"
            | "node_modules"
            | "target"
            | ".blaze"
            | ".next"
            | ".nuxt"
            | ".svelte-kit"
            | ".venv"
            | "venv"
            | "__pycache__"
            | ".pytest_cache"
            | ".mypy_cache"
            | ".ruff_cache"
            | ".cache"
            | ".cargo"
            | ".rustup"
            | ".turbo"
            | ".parcel-cache"
            | ".gradle"
            | ".idea"
            | ".vscode"
            | ".DS_Store"
            | ".Trash"
            | ".Spotlight-V100"
            | ".fseventsd"
            | ".worktrees"
            | "Pods"
            | "DerivedData"
            | "dist"
            | "build"
            | "out"
            | "coverage"
            | ".zig-cache"
            | "zig-out"
            | ".nix-profile"
            | "bower_components"
            | "jspm_packages"
            | ".pnpm-store"
            | ".yarn"
    )
}

/// Returns true if a directory containing a child with `name` is a project / repo root!
#[inline]
pub fn is_project_marker(name: &str) -> bool {
    matches!(
        name,
        ".git"
            | ".bgit"
            | "Cargo.toml"
            | "package.json"
            | "pyproject.toml"
            | "go.mod"
            | "flake.nix"
            | "Makefile"
            | "CMakeLists.txt"
            | "README.md"
            | "README"
            | "deno.json"
            | "bun.lockb"
            | "bun.lock"
            | "Justfile"
            | "justfile"
    )
}

/// Classifies a file by basename + extension with zero I/O.
pub fn classify_file(basename: &str) -> FileClass {
    if matches!(
        basename,
        "Cargo.lock"
            | "blaze.lock"
            | "package-lock.json"
            | "yarn.lock"
            | "pnpm-lock.yaml"
            | "uv.lock"
            | "poetry.lock"
            | "flake.lock"
            | "Gemfile.lock"
            | "composer.lock"
            | "go.sum"
            | "bun.lock"
            | ".DS_Store"
    ) {
        return FileClass::LockOrGenerated;
    }
    if basename.ends_with(".min.js")
        || basename.ends_with(".min.css")
        || basename.ends_with(".bundle.js")
        || basename.ends_with(".d.ts.map")
        || basename.ends_with(".js.map")
        || basename.ends_with(".css.map")
    {
        return FileClass::LockOrGenerated;
    }

    let Some(ext) = file_extension(basename) else {
        if matches!(basename, "Makefile" | "Justfile" | "justfile" | "Dockerfile" | "Rakefile") {
            return FileClass::Code;
        }
        if eq_ignore_ascii_case(basename.as_bytes(), b"readme")
            || eq_ignore_ascii_case(basename.as_bytes(), b"license")
        {
            return FileClass::Doc;
        }
        return FileClass::OtherText;
    };

    let mut lower_buf = [0u8; 12];
    let Some(lower) = lower_buf.get_mut(..ext.len()) else {
        return FileClass::OtherText;
    };
    for (dst, src) in lower.iter_mut().zip(ext.bytes()) {
        *dst = src.to_ascii_lowercase();
    }
    let Ok(ext_l) = core::str::from_utf8(lower) else {
        return FileClass::OtherText;
    };

    match ext_l {
        "png" | "jpg" | "jpeg" | "gif" | "webp" | "bmp" | "ico" | "icns" | "tiff" | "tif"
        | "heic" | "avif" | "psd" | "ai" | "eps" | "pdf" | "mp4" | "mov" | "mkv" | "avi"
        | "webm" | "mp3" | "wav" | "flac" | "ogg" | "m4a" | "aac" | "zip" | "tar" | "gz"
        | "tgz" | "bz2" | "xz" | "zst" | "7z" | "rar" | "dmg" | "pkg" | "iso" | "img"
        | "wasm" | "o" | "obj" | "a" | "lib" | "so" | "dylib" | "dll" | "exe" | "bin"
        | "rlib" | "rmeta" | "d" | "pyc" | "pyo" | "class" | "jar" | "war" | "ear"
        | "ttf" | "otf" | "woff" | "woff2" | "eot" | "sqlite" | "sqlite3" | "db" | "mdb"
        | "pack" | "idx" | "rev" | "cbor" | "parquet" | "arrow" | "pb" | "onnx" | "pt"
        | "pth" | "safetensors" | "gguf" | "lockb" | "dsym" | "nib" | "car" | "xcassets"
        | "stl" | "glb" | "gltf" | "fbx" | "blend" | "profraw" | "profdata" => FileClass::Binary,

        "lock" | "map" | "snap" | "svg" => FileClass::LockOrGenerated,

        "rs" | "js" | "mjs" | "cjs" | "ts" | "mts" | "cts" | "tsx" | "jsx" | "py" | "pyi"
        | "go" | "c" | "h" | "cc" | "cpp" | "cxx" | "hpp" | "hh" | "m" | "mm" | "swift"
        | "zig" | "sh" | "bash" | "zsh" | "fish" | "nu" | "rb" | "java" | "kt" | "kts"
        | "scala" | "cs" | "fs" | "php" | "lua" | "pl" | "r" | "jl" | "ex" | "exs" | "erl"
        | "hs" | "ml" | "mli" | "clj" | "cljs" | "el" | "vim" | "sql" | "graphql" | "gql"
        | "proto" | "wgsl" | "msl" | "glsl" | "hlsl" | "flecs" | "nix" | "lean" | "svelte"
        | "vue" | "astro" | "html" | "htm" | "css" | "scss" | "sass" | "less" => FileClass::Code,

        "md" | "mdx" | "rst" | "txt" | "org" | "adoc" | "tex" | "rtf" => FileClass::Doc,

        "json" | "jsonc" | "json5" | "toml" | "yaml" | "yml" | "ini" | "cfg" | "conf"
        | "env" | "xml" | "plist" | "csv" | "tsv" | "tab" => FileClass::Config,

        _ => FileClass::OtherText,
    }
}

/// Pre-compiled `.gitignore` matcher mode — ZERO heap allocations during `is_ignored`!
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MatchMode {
    Exact,
    /// `*.ext` or `*suffix` -> `target.ends_with(s)` in ~1 ns!
    Suffix,
    /// `prefix*` -> `target.starts_with(s)` in ~1 ns!
    Prefix,
    /// `*mid*` -> `target.contains(s)` in ~2 ns!
    Contains,
    /// Complex or anchored glob with segment-aware wildcards.
    Glob,
}

fn has_glob_wildcard(s: &str) -> bool {
    s.bytes().any(|b| matches!(b, b'*' | b'?' | b'[' | b'\\'))
}

/// One pre-compiled `.gitignore` / `.ignore` rule.
#[derive(Clone, Debug)]
pub struct IgnoreRule<'a> {
    /// Directory prefix where this `.gitignore` lives (`""` for search root).
    pub base_dir: ThinStr<SharedAlloc<'a>>,
    mode: MatchMode,
    /// Exact literal, suffix, prefix, contains substring, or raw glob pattern (for `MatchMode::Glob`).
    literal: ThinStr<SharedAlloc<'a>>,
    pub negated: bool,
    pub dir_only: bool,
    pub anchored: bool,
}

impl<'a> IgnoreRule<'a> {
    #[inline(always)]
    fn matches(&self, target: &str) -> bool {
        match self.mode {
            MatchMode::Exact => target == self.literal.as_str(),
            MatchMode::Suffix => target.ends_with(self.literal.as_str()),
            MatchMode::Prefix => target.starts_with(self.literal.as_str()),
            MatchMode::Contains => target.contains(self.literal.as_str()),
            MatchMode::Glob => match PathPattern::new(self.literal.as_str()) {
                Ok(p) => p.matches(target),
                Err(_) => false,
            },
        }
    }
}

/// Immutable stack of pre-compiled `.gitignore` rules for a directory subtree.
#[derive(Debug)]
pub struct IgnoreStack<'a> {
    pub rules: GuardedVec<'a, IgnoreRule<'a>>,
}

impl<'a> IgnoreStack<'a> {
    pub fn new(alloc: SharedAlloc<'a>) -> Self {
        Self { rules: GuardedVec::new_in(alloc) }
    }

    pub fn try_clone_in(&self, alloc: SharedAlloc<'a>) -> Result<Self, AllocFailure> {
        Ok(Self { rules: GuardedVec::try_from_slice_in(self.rules.as_slice(), alloc)? })
    }

    /// Reject an invalid or over-budget file atomically, preserving inherited rules.
    pub fn push_gitignore_bytes(&mut self, base_dir: &str, bytes: &[u8], alloc: SharedAlloc<'a>) -> bool {
        if bytes.len() > MAX_GITIGNORE_BYTES || bytes.contains(&0)
            || base_dir.len() > MAX_IGNORE_LINE || base_dir.contains('\0')
        {
            return false;
        }
        let inherited = self.rules.len();
        if !self.append_rules(base_dir, bytes, alloc) {
            self.rules.truncate(inherited);
            return false;
        }
        true
    }

    fn append_rules(&mut self, base_dir: &str, bytes: &[u8], alloc: SharedAlloc<'a>) -> bool {
        // A long directory prefix is shared by every rule and inherited stack.
        let Ok(base_dir) = ThinStr::try_from_str_in(base_dir, alloc) else {
            return false;
        };
        for bytes in bytes.split(|&b| b == b'\n') {
            if bytes.len() > MAX_IGNORE_LINE {
                return false;
            }
            let Ok(raw_line) = core::str::from_utf8(bytes) else {
                continue;
            };
            let line = raw_line.trim_end_matches(['\r', ' ', '\t']);
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let (negated, rest) = match line.strip_prefix('!') {
                Some(r) => (true, r),
                None => (false, line),
            };
            let (dir_only, rest) = match rest.strip_suffix('/') {
                Some(r) => (true, r),
                None => (false, rest),
            };
            let (anchored, rest) = match rest.strip_prefix('/') {
                Some(r) => (true, r),
                None => (rest.contains('/'), rest),
            };
            if rest.is_empty() {
                continue;
            }

            let mut mode = MatchMode::Glob;
            let mut lit_slice = rest;
            if !has_glob_wildcard(rest) {
                mode = MatchMode::Exact;
            } else if anchored {
                // A single star cannot cross a path separator, even in /*.log.
                mode = MatchMode::Glob;
            } else if let Some(after_star) = rest.strip_prefix('*') {
                if let Some(mid) = after_star.strip_suffix('*') {
                    if !mid.is_empty() && !has_glob_wildcard(mid) {
                        mode = MatchMode::Contains;
                        lit_slice = mid;
                    }
                } else if !after_star.is_empty() && !has_glob_wildcard(after_star) {
                    mode = MatchMode::Suffix;
                    lit_slice = after_star;
                }
            } else if let Some(pre) = rest.strip_suffix('*') {
                if !pre.is_empty() && !has_glob_wildcard(pre) {
                    mode = MatchMode::Prefix;
                    lit_slice = pre;
                }
            }

            if self.rules.len() >= MAX_IGNORE_RULES {
                return false;
            }
            let Ok(literal) = ThinStr::try_from_str_in(lit_slice, alloc) else {
                return false;
            };
            let rule = IgnoreRule {
                base_dir: base_dir.clone(),
                mode,
                literal,
                negated,
                dir_only,
                anchored,
            };
            if self.rules.try_push(rule).is_err() {
                return false;
            }
        }
        true
    }

    /// Evaluates whether `rel_path` (with basename `leaf`, `is_dir`) is ignored by any rule.
    #[inline]
    pub fn is_ignored(&self, rel_path: &str, leaf: &str, is_dir: bool, _alloc: SharedAlloc<'a>) -> bool {
        if self.rules.is_empty() {
            return false;
        }
        let mut ignored = false;
        for rule in self.rules.iter() {
            if rule.dir_only && !is_dir {
                continue;
            }
            if ignored && !rule.negated {
                continue;
            }
            if !ignored && rule.negated {
                continue;
            }
            let target = if rule.anchored {
                if rule.base_dir.is_empty() {
                    rel_path
                } else if let Some(rest) = rel_path.strip_prefix(rule.base_dir.as_str()) {
                    match rest.strip_prefix('/') {
                        Some(r) => r,
                        None => continue,
                    }
                } else {
                    continue;
                }
            } else {
                leaf
            };
            if rule.matches(target) {
                ignored = !rule.negated;
            }
        }
        ignored
    }
}
