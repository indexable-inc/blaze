//! Deterministic, self-contained synthetic Rust workspace generators for `perfladder`.
//!
//! Zero external crates, zero network, `edition = "2024"`, safe Rust.
//! Parameterized by size `N` along four orthogonal compiler axes:
//! - [`Stressor::Breadth`]: `N` functions across modules (lex/ZIR/Wave-0/Names/store commit).
//! - [`Stressor::CfgBorrow`]: single hotspot with `N` diamond CFG blocks, `Drop`-origin locals,
//!   shared+mutable loans, and closures (catches `O(B^2 * |dl|)` borrowck/flow/typeck traps).
//! - [`Stressor::Dag`]: `N` layered workspace crates with chain + skip-edges (Kahn critical path).
//! - [`Stressor::IncStore`]: `N` prior items in `seed_crate` + 1-line edit in `leaf_crate`
//!   with scoped `-p leaf_crate` rebuild (catches bulk store retirement / scan regressions).

use std::{fmt::Write as _, fs, path::Path};

use super::check_format;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Stressor {
    Breadth,
    CfgBorrow,
    Dag,
    IncStore,
}

impl Stressor {
    pub(super) const ALL: [Self; 4] = [Self::Breadth, Self::CfgBorrow, Self::Dag, Self::IncStore];

    pub(super) fn parse(raw: &str) -> Result<Self, String> {
        match raw {
            "breadth" => Ok(Self::Breadth),
            "cfg-borrow" | "cfg_borrow" => Ok(Self::CfgBorrow),
            "dag" => Ok(Self::Dag),
            "inc-store" | "inc_store" => Ok(Self::IncStore),
            other => Err(format!(
                "unknown stressor {other:?}; expected one of: breadth, cfg-borrow, dag, inc-store"
            )),
        }
    }

    pub(super) fn as_str(self) -> &'static str {
        match self {
            Self::Breadth => "breadth",
            Self::CfgBorrow => "cfg-borrow",
            Self::Dag => "dag",
            Self::IncStore => "inc-store",
        }
    }

    // Bound generated source before any per-item allocation or capacity arithmetic.
    pub(super) fn validate_size(self, n: usize) -> Result<(), String> {
        let max = match self {
            Self::Dag => 256,
            Self::Breadth | Self::CfgBorrow | Self::IncStore => 1_048_576,
        };
        if n == 0 || n > max {
            return Err(format!("{} size {n} outside 1..={max}", self.as_str()));
        }
        Ok(())
    }

    pub(super) fn default_sizes(self) -> &'static [usize] {
        match self {
            Self::Breadth | Self::IncStore => &[64, 128, 256, 512, 1024],
            Self::CfgBorrow => &[32, 64, 128, 256, 512],
            Self::Dag => &[4, 8, 16, 32],
        }
    }

    pub(super) fn default_single_size(self) -> usize {
        match self {
            Self::Breadth | Self::IncStore => 256,
            Self::CfgBorrow => 128,
            Self::Dag => 16,
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct EditSpec {
    pub(super) rel_path: String,
    pub(super) needle_prefix: String,
}

#[derive(Clone, Debug)]
pub(super) struct GeneratedWorkspace {
    pub(super) name: String,
    pub(super) files: Vec<(String, String)>,
    /// Optional `-p <pkg>` for the timed build step (used by `dag` and `inc-store`).
    pub(super) scoped_package: Option<String>,
    /// Whether the stressor needs an initial full warmup build before a 1-line edit (`inc-store`).
    pub(super) requires_seed_warmup: bool,
    pub(super) edit_spec: EditSpec,
}

pub(super) fn generate_stressor(stressor: Stressor, n: usize) -> GeneratedWorkspace {
    match stressor {
        Stressor::Breadth => generate_breadth(n.max(1)),
        Stressor::CfgBorrow => generate_cfg_borrow(n.max(1)),
        Stressor::Dag => generate_dag(n.max(1)),
        Stressor::IncStore => generate_inc_store(n.max(1)),
    }
}

pub(super) fn generate_hello_world() -> GeneratedWorkspace {
    let manifest = "\
[package]
name = \"hello_world\"
version = \"0.1.0\"
edition = \"2024\"
";
    let main_rs = "\
const EDIT_TAG: u32 = 1;

fn value() -> u32 {
    (1..=10).sum::<u32>() + EDIT_TAG
}

fn main() {
    println!(\"hello: {}\", value());
}
";
    GeneratedWorkspace {
        name: "hello_world".to_owned(),
        files: vec![
            ("Cargo.toml".to_owned(), manifest.to_owned()),
            ("src/main.rs".to_owned(), main_rs.to_owned()),
        ],
        scoped_package: None,
        requires_seed_warmup: false,
        edit_spec: EditSpec {
            rel_path: "src/main.rs".to_owned(),
            needle_prefix: "const EDIT_TAG: u32 = ".to_owned(),
        },
    }
}

fn generate_breadth(n: usize) -> GeneratedWorkspace {
    let num_mods = (n / 16).max(1);
    let mut files = Vec::with_capacity(num_mods + 2);
    files.push((
        "Cargo.toml".to_owned(),
        "[package]\nname = \"bench_breadth\"\nversion = \"0.1.0\"\nedition = \"2024\"\n".to_owned(),
    ));

    let mut main_rs = String::with_capacity(num_mods * 36 + 256);
    for m in 0..num_mods {
        check_format(writeln!(main_rs, "mod m{m};"));
    }
    main_rs.push_str("\nconst EDIT_TAG: u64 = 1;\n\nfn main() {\n    let mut acc = EDIT_TAG;\n");
    for m in 0..num_mods {
        check_format(writeln!(main_rs, "    acc = acc.wrapping_add(m{m}::sum_mod(acc));"));
    }
    main_rs.push_str("    println!(\"breadth:{acc}\");\n}\n");
    files.push(("src/main.rs".to_owned(), main_rs));

    let base_per_mod = n / num_mods;
    let rem = n % num_mods;
    let mut global_idx = 0_u64;
    for m in 0..num_mods {
        let count = base_per_mod + usize::from(m < rem);
        let mut src = String::with_capacity(count * 120 + 256);
        check_format(writeln!(
            src,
            "struct Bag{m} {{\n    a: u64,\n    b: u64,\n}}\n\n\
             impl Bag{m} {{\n    #[inline(never)]\n    fn mix(self, k: u64) -> u64 {{\n\
             \x20       self.a.wrapping_mul(31).wrapping_add(self.b ^ k)\n    }}\n}}\n"
        ));
        let start = global_idx;
        for _ in 0..count {
            let idx = global_idx;
            let k1 = idx.wrapping_mul(0x9e37).wrapping_add(17);
            let k2 = (idx % 13) + 1;
            check_format(writeln!(
                src,
                "#[inline(never)]\nfn f_{idx}(x: u64) -> u64 {{\n\
                 \x20   let bag = Bag{m} {{ a: x.rotate_left({k2}), b: x ^ {k1} }};\n\
                 \x20   bag.mix({idx})\n}}"
            ));
            global_idx += 1;
        }
        check_format(writeln!(
            src,
            "\npub(super) fn sum_mod(seed: u64) -> u64 {{\n    let mut acc = seed;"
        ));
        for idx in start..global_idx {
            check_format(writeln!(src, "    acc = acc.wrapping_add(f_{idx}(acc));"));
        }
        src.push_str("    acc\n}\n");
        files.push((format!("src/m{m}.rs"), src));
    }

    GeneratedWorkspace {
        name: format!("breadth_{n}"),
        files,
        scoped_package: None,
        requires_seed_warmup: false,
        edit_spec: EditSpec {
            rel_path: "src/main.rs".to_owned(),
            needle_prefix: "const EDIT_TAG: u64 = ".to_owned(),
        },
    }
}

fn generate_cfg_borrow(n: usize) -> GeneratedWorkspace {
    let locals = (n / 8).clamp(4, 32);
    let mut main_rs = String::with_capacity(n * 240 + 1024);
    main_rs.push_str(
        "const EDIT_TAG: u64 = 1;\n\n\
         struct Guard(u64);\n\n\
         impl Drop for Guard {\n\
         \x20   fn drop(&mut self) {\n\
         \x20       self.0 = self.0.wrapping_add(1);\n\
         \x20   }\n\
         }\n\n\
         #[inline(never)]\n\
         fn cfg_borrow_hotspot(mut acc: u64) -> u64 {\n",
    );
    for k in 0..locals {
        let qualifier = if k <= n { "mut " } else { "" };
        check_format(writeln!(
            main_rs,
            "    let {qualifier}g{k} = Guard(acc.wrapping_add({}));",
            k + 1
        ));
    }
    let mut xor = String::new();
    for i in 0..n {
        let a = i % locals;
        let b = (i + 1) % locals;
        let shift = i & 31;
        if shift == 0 {
            main_rs.push_str("    if (acc & 1) == 0 {\n");
        } else {
            check_format(writeln!(main_rs, "    if ((acc >> {shift}) & 1) == 0 {{"));
        }
        if i != 0 {
            xor.clear();
            check_format(write!(xor, " ^ {i}"));
        }
        check_format(writeln!(
            main_rs,
            "        let ra = &mut g{a};\n\
             \x20       let rb = &g{b};\n\
             \x20       let step = |v: u64| v.wrapping_add(rb.0).rotate_left(3);\n\
             \x20       ra.0 = step(ra.0{xor});\n\
             \x20       acc = acc.wrapping_add(ra.0);\n\
             \x20   }} else {{\n\
             \x20       let ra = &g{a};\n\
             \x20       let rb = &mut g{b};\n\
             \x20       let step = |v: u64| v.wrapping_mul(3).wrapping_add(ra.0);\n\
             \x20       rb.0 = step(rb.0{xor});\n\
             \x20       acc ^= rb.0;\n\
             \x20   }}"
        ));
    }
    for k in 0..locals {
        check_format(writeln!(main_rs, "    acc = acc.wrapping_add(g{k}.0);"));
    }
    main_rs.push_str(
        "    acc\n\
         }\n\n\
         fn main() {\n\
         \x20   println!(\"cfg_borrow:{}\", cfg_borrow_hotspot(EDIT_TAG));\n\
         }\n",
    );

    GeneratedWorkspace {
        name: format!("cfg_borrow_{n}"),
        files: vec![
            (
                "Cargo.toml".to_owned(),
                "[package]\nname = \"bench_cfg_borrow\"\nversion = \"0.1.0\"\nedition = \"2024\"\n"
                    .to_owned(),
            ),
            ("src/main.rs".to_owned(), main_rs),
        ],
        scoped_package: None,
        requires_seed_warmup: false,
        edit_spec: EditSpec {
            rel_path: "src/main.rs".to_owned(),
            needle_prefix: "const EDIT_TAG: u64 = ".to_owned(),
        },
    }
}

fn generate_dag(n_crates: usize) -> GeneratedWorkspace {
    let mut files = Vec::with_capacity(n_crates * 2 + 2);
    files.push((
        "Cargo.toml".to_owned(),
        "[workspace]\nmembers = [\"crates/*\"]\nresolver = \"2\"\n".to_owned(),
    ));

    for k in 0..n_crates {
        let mut cargo = format!(
            "[package]\nname = \"c{k}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\n"
        );
        let mut deps = Vec::new();
        if k >= 1 {
            deps.push(k - 1);
            let skip = k / 2;
            if k >= 2 && skip != k - 1 {
                deps.push(skip);
            }
        }
        for &d in &deps {
            check_format(writeln!(cargo, "c{d} = {{ path = \"../c{d}\" }}"));
        }
        files.push((format!("crates/c{k}/Cargo.toml"), cargo));

        let mut lib = if deps.is_empty() {
            format!("pub fn layer(x: u64) -> u64 {{\n    let v = x.wrapping_add({});\n", k + 1)
        } else {
            format!("pub fn layer(x: u64) -> u64 {{\n    let mut v = x.wrapping_add({});\n", k + 1)
        };
        for &d in &deps {
            check_format(writeln!(lib, "    v = v.wrapping_add(c{d}::layer(v ^ {k}));"));
        }
        lib.push_str("    v.rotate_left(1)\n}\n");
        files.push((format!("crates/c{k}/src/lib.rs"), lib));
    }

    let last = n_crates - 1;
    let top_main = format!(
        "const EDIT_TAG: u64 = 1;\n\nfn main() {{\n    println!(\"dag:{{}}\", c{last}::layer(EDIT_TAG));\n}}\n"
    );
    files.push((format!("crates/c{last}/src/main.rs"), top_main));

    GeneratedWorkspace {
        name: format!("dag_{n_crates}"),
        files,
        scoped_package: Some(format!("c{last}")),
        requires_seed_warmup: false,
        edit_spec: EditSpec {
            rel_path: format!("crates/c{last}/src/main.rs"),
            needle_prefix: "const EDIT_TAG: u64 = ".to_owned(),
        },
    }
}

fn generate_inc_store(n_seed_items: usize) -> GeneratedWorkspace {
    let num_mods = (n_seed_items / 16).max(1);
    let mut files = Vec::with_capacity(num_mods + 6);
    files.push((
        "Cargo.toml".to_owned(),
        "[workspace]\nmembers = [\"crates/seed_crate\", \"crates/leaf_crate\"]\nresolver = \"2\"\n"
            .to_owned(),
    ));
    files.push((
        "crates/seed_crate/Cargo.toml".to_owned(),
        "[package]\nname = \"seed_crate\"\nversion = \"0.1.0\"\nedition = \"2024\"\n".to_owned(),
    ));

    let mut seed_lib = String::with_capacity(num_mods * 32 + 256);
    for m in 0..num_mods {
        check_format(writeln!(seed_lib, "pub mod s{m};"));
    }
    seed_lib.push_str("\npub fn seed_entry(x: u64) -> u64 {\n    let mut acc = x;\n");
    for m in 0..num_mods {
        check_format(writeln!(seed_lib, "    acc = acc.wrapping_add(s{m}::fold(acc));"));
    }
    seed_lib.push_str("    acc\n}\n");
    files.push(("crates/seed_crate/src/lib.rs".to_owned(), seed_lib));

    let base_per_mod = n_seed_items / num_mods;
    let rem = n_seed_items % num_mods;
    let mut idx = 0_u64;
    for m in 0..num_mods {
        let cnt = base_per_mod + usize::from(m < rem);
        let mut src = String::with_capacity(cnt * 80 + 128);
        let start = idx;
        for _ in 0..cnt {
            let k = idx.wrapping_mul(2_654_435_761).wrapping_add(1);
            check_format(writeln!(
                src,
                "#[inline(never)]\npub fn seed_{idx}(x: u64) -> u64 {{\n    x.wrapping_mul(33).wrapping_add({k})\n}}"
            ));
            idx += 1;
        }
        src.push_str("\npub fn fold(x: u64) -> u64 {\n    let mut acc = x;\n");
        for i in start..idx {
            check_format(writeln!(src, "    acc = acc.wrapping_add(seed_{i}(acc));"));
        }
        src.push_str("    acc\n}\n");
        files.push((format!("crates/seed_crate/src/s{m}.rs"), src));
    }

    files.push((
        "crates/leaf_crate/Cargo.toml".to_owned(),
        "[package]\nname = \"leaf_crate\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
         [dependencies]\nseed_crate = { path = \"../seed_crate\" }\n"
            .to_owned(),
    ));
    files.push((
        "crates/leaf_crate/src/lib.rs".to_owned(),
        "const EDIT_TAG: u64 = 1;\n\n\
         pub fn leaf_value(x: u64) -> u64 {\n\
         \x20   seed_crate::s0::seed_0(x.wrapping_add(EDIT_TAG))\n\
         }\n"
        .to_owned(),
    ));
    files.push((
        "crates/leaf_crate/src/main.rs".to_owned(),
        "fn main() {\n    println!(\"leaf:{}\", leaf_crate::leaf_value(7));\n}\n".to_owned(),
    ));

    GeneratedWorkspace {
        name: format!("inc_store_{n_seed_items}"),
        files,
        scoped_package: Some("leaf_crate".to_owned()),
        requires_seed_warmup: true,
        edit_spec: EditSpec {
            rel_path: "crates/leaf_crate/src/lib.rs".to_owned(),
            needle_prefix: "const EDIT_TAG: u64 = ".to_owned(),
        },
    }
}

/// Each generated workspace owns a fresh directory inside its run.
pub(super) fn materialize_workspace(root: &Path, ws: &GeneratedWorkspace) -> Result<(), String> {
    fs::create_dir(root).map_err(|err| format!("mkdir {}: {err}", root.display()))?;
    for (rel, body) in &ws.files {
        let full = root.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent)
                .map_err(|err| format!("mkdir {}: {err}", parent.display()))?;
        }
        fs::write(&full, body).map_err(|err| format!("write {}: {err}", full.display()))?;
    }
    Ok(())
}

/// Applies a deterministic 1-line edit to the generated workspace's edit anchor.
pub(super) fn apply_one_line_edit(
    root: &Path,
    spec: &EditSpec,
    generation: usize,
) -> Result<(), String> {
    let path = root.join(&spec.rel_path);
    let text =
        fs::read_to_string(&path).map_err(|err| format!("read {}: {err}", path.display()))?;
    // Allow for a full u64, semicolon and final newline even on a truncated anchor.
    let mut out = String::new();
    out.try_reserve_exact(text.len().saturating_add(22))
        .map_err(|err| format!("reserve edited source for {}: {err}", path.display()))?;
    let mut replaced = false;
    for line in text.lines() {
        if !replaced && line.starts_with(&spec.needle_prefix) {
            writeln!(out, "{}{generation};", spec.needle_prefix)
                .map_err(|err| format!("format edit for {}: {err}", path.display()))?;
            replaced = true;
        } else {
            out.push_str(line);
            out.push('\n');
        }
    }
    if !replaced {
        return Err(format!(
            "edit anchor {:?} not found in {}",
            spec.needle_prefix,
            path.display()
        ));
    }
    super::atomic::write(&path, out.as_bytes())
        .map_err(|err| format!("write {}: {err}", path.display()))
}

#[cfg(test)]
mod tests {
    #[test]
    fn cfg_borrow_omits_identity_operations_at_shift_wraparound() -> Result<(), String> {
        let workspace = super::generate_cfg_borrow(33);
        let (_, source) = workspace
            .files
            .iter()
            .find(|(path, _)| path == "src/main.rs")
            .ok_or("missing cfg-borrow source")?;
        assert_eq!(source.matches("if (acc & 1) == 0").count(), 2);
        assert!(source.contains("if ((acc >> 31) & 1) == 0"));
        for guard in ["ra", "rb"] {
            assert!(source.contains(&format!("step({guard}.0);")));
            assert!(source.contains(&format!("step({guard}.0 ^ 32);")));
        }
        Ok(())
    }

    #[test]
    fn breadth_only_exposes_the_module_sum_to_main() {
        let workspace = super::generate_breadth(32);
        let mut modules = 0;
        for (path, source) in workspace.files {
            if path.starts_with("src/m") && path != "src/main.rs" {
                modules += 1;
                assert_eq!(source.matches("pub").count(), 1);
                assert!(source.contains("pub(super) fn sum_mod("));
            }
        }
        assert_eq!(modules, 2);
    }

    #[test]
    fn small_cfg_borrow_only_marks_mutably_borrowed_guards_mutable() -> Result<(), String> {
        for n in [1, 2] {
            let workspace = super::generate_cfg_borrow(n);
            let (_, source) = workspace
                .files
                .iter()
                .find(|(path, _)| path == "src/main.rs")
                .ok_or("missing cfg-borrow source")?;
            for k in 0..4 {
                let borrowed = source.contains(&format!("&mut g{k};"));
                assert_eq!(source.contains(&format!("let mut g{k} = Guard(")), borrowed);
                assert_eq!(source.contains(&format!("let g{k} = Guard(")), !borrowed);
            }
        }
        Ok(())
    }
}
