// Follows `src/tools/rustfmt/src/modules.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use std::borrow::Cow;
use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};

use crate::ast;
use crate::ast::ThinVec;
use crate::span::Span;
use crate::span::symbol::{self, Symbol, sym};

use crate::attr::MetaVisitor;
use crate::config::FileName;
use crate::items::is_mod_decl;
use crate::parse::macros::cfg_if::parse_cfg_if;
use crate::parse::macros::cfg_select::parse_items_from_cfg_select;
use crate::parse::parser::{
    Directory, DirectoryOwnership, ModError, ModulePathSuccess, Parser,
};
use crate::parse::session::ParseSess;
use crate::utils::{contains_custom_attributes, contains_skip, mk_sp};

mod visitor;

type FileModMap<'ast> = BTreeMap<FileName, Module<'ast>>;

/// Represents module with its inner attributes.
#[derive(Debug, Clone)]
pub(crate) struct Module<'a> {
    ast_mod_kind: Option<Cow<'a, ast::ModKind>>,
    pub(crate) items: Cow<'a, ThinVec<Box<ast::Item>>>,
    inner_attr: ast::AttrVec,
    pub(crate) span: Span,
}

impl<'a> Module<'a> {
    pub(crate) fn new(
        mod_span: Span,
        ast_mod_kind: Option<Cow<'a, ast::ModKind>>,
        mod_items: Cow<'a, ThinVec<Box<ast::Item>>>,
        mod_attrs: &[ast::Attribute],
    ) -> Self {
        let inner_attr = mod_attrs
            .iter()
            .filter(|attr| attr.style == ast::AttrStyle::Inner)
            .cloned()
            .collect();
        Module {
            items: mod_items,
            inner_attr,
            span: mod_span,
            ast_mod_kind,
        }
    }

    pub(crate) fn attrs(&self) -> &[ast::Attribute] {
        &self.inner_attr
    }
}

/// Maps each module to the corresponding file.
pub(crate) struct ModResolver<'ast, 'psess> {
    psess: &'psess ParseSess,
    directory: Directory,
    file_map: FileModMap<'ast>,
    // Deduplicate by physical path, but keep the declared path for child lookup and output.
    visited: HashSet<PathBuf>,
    config_output: Option<&'psess Path>,
    recursive: bool,
    /// blaze: every `mod` whose file could not be resolved, in the order met. The walk goes on
    /// past each one, so one run names them all instead of stopping at the first.
    errors: Vec<ModuleResolutionError>, // alloc: a crate's resolution errors, reported once
}

/// Represents errors while trying to resolve modules.
#[derive(Debug)]
pub(crate) struct ModuleResolutionError {
    pub(crate) module: String,
    /// blaze: where the `mod` is declared (`file:line:col`), so the error names both the missing
    /// file and the declaration that points at it.
    pub(crate) declared_at: String,
    pub(crate) kind: ModuleResolutionErrorKind,
}

impl core::fmt::Display for ModuleResolutionError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "failed to resolve `mod {}` declared at {}: {}",
            self.module, self.declared_at, self.kind
        )
    }
}

impl core::error::Error for ModuleResolutionError {}

/// blaze: every module of one crate that could not be resolved, one per line.
#[derive(Debug)]
pub struct ModuleResolutionErrors(pub(crate) Vec<ModuleResolutionError>);

impl core::fmt::Display for ModuleResolutionErrors {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        for (at, error) in self.0.iter().enumerate() {
            if at > 0 {
                writeln!(f)?;
            }
            write!(f, "{error}")?;
        }
        Ok(())
    }
}

impl core::error::Error for ModuleResolutionErrors {}

/// Defines variants similar to those of [crate::expand_module::ModError]
#[derive(Debug)]
pub(crate) enum ModuleResolutionErrorKind {
    Resolve { file: PathBuf, error: std::io::Error },
    /// Find a file that cannot be parsed.
    ParseError { file: PathBuf },
    /// File cannot be found.
    NotFound { file: PathBuf },
    /// File a.rs and a/mod.rs both exist
    MultipleCandidates {
        default_path: PathBuf,
        secondary_path: PathBuf,
    },
}

impl core::fmt::Display for ModuleResolutionErrorKind {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ModuleResolutionErrorKind::Resolve { file, error } => {
                write!(f, "cannot resolve {}: {error}", file.display())
            }
            ModuleResolutionErrorKind::ParseError { file } => {
                write!(f, "cannot parse {}", file.display())
            }
            ModuleResolutionErrorKind::NotFound { file } => {
                write!(f, "{} does not exist", file.display())
            }
            ModuleResolutionErrorKind::MultipleCandidates {
                default_path,
                secondary_path,
            } => write!(
                f,
                "file for module found at both {default_path:?} and {secondary_path:?}"
            ),
        }
    }
}

impl core::error::Error for ModuleResolutionErrorKind {}

#[derive(Clone)]
enum SubModKind<'a, 'ast> {
    /// `mod foo;`
    External(PathBuf, DirectoryOwnership, Module<'ast>),
    /// `mod foo;` with multiple sources.
    MultiExternal(Vec<(PathBuf, DirectoryOwnership, Module<'ast>)>),
    /// `mod foo {}`
    Internal(symbol::Ident, &'a [ast::Attribute]),
}

impl<'ast, 'psess, 'c> ModResolver<'ast, 'psess> {
    /// Creates a new `ModResolver`.
    pub(crate) fn new(
        psess: &'psess ParseSess,
        directory_ownership: DirectoryOwnership,
        recursive: bool,
        config_output: Option<&'psess Path>,
    ) -> Self {
        ModResolver {
            directory: Directory {
                path: PathBuf::new(),
                ownership: directory_ownership,
            },
            file_map: BTreeMap::new(),
            visited: HashSet::new(),
            config_output,
            psess,
            recursive,
            errors: Vec::new(),
        }
    }

    /// Creates a map that maps a file name to the module in AST.
    ///
    /// blaze: the map holds every module that resolved; the second value is every one that did
    /// not (`None` when all did). Check the config output against every visited path,
    /// including skipped children, before returning the files to format.
    pub(crate) fn visit_crate(
        mut self,
        krate: &'ast ast::Crate,
    ) -> std::io::Result<(FileModMap<'ast>, Option<ModuleResolutionErrors>)> {
        let root_filename = self.psess.span_to_filename(krate.spans.inner_span);
        self.directory.path = match root_filename {
            FileName::Real(ref p) => p.parent().unwrap_or(Path::new("")).to_path_buf(),
            FileName::Stdin => PathBuf::new(),
        };

        // Skip visiting sub modules when the input is from stdin.
        if self.recursive {
            if let FileName::Real(path) = &root_filename {
                if !self.psess.is_file_parsed(path) {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::InvalidData,
                        format!("missing parsed source for {}", path.display()),
                    ));
                }
                match path.canonicalize() {
                    Ok(root) => {
                        self.visited.insert(root);
                        if let Err(error) = self.visit_mod_from_ast(&krate.items) {
                            self.errors.push(error);
                        }
                    }
                    Err(error) => self.errors.push(ModuleResolutionError {
                        module: "crate".to_owned(),
                        declared_at: path.display().to_string(),
                        kind: ModuleResolutionErrorKind::Resolve { file: path.clone(), error },
                    }),
                }
            }
        }

        if let Some(path) = self.config_output {
            if self.visited.contains(path) {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidInput,
                    format!("refusing to overwrite module {} with minimal config", path.display()),
                ));
            }
        }
        let snippet_provider = self.psess.snippet_provider(krate.spans.inner_span);

        self.file_map.insert(
            root_filename,
            Module::new(
                mk_sp(snippet_provider.start_pos(), snippet_provider.end_pos()),
                None,
                Cow::Borrowed(&krate.items),
                &krate.attrs,
            ),
        );
        let errors = (!self.errors.is_empty()).then(|| ModuleResolutionErrors(self.errors));
        Ok((self.file_map, errors))
    }

    fn visit_cfg_items(
        &mut self,
        parsed: Result<Vec<ast::Item>, &'static str>,
    ) -> Result<(), ModuleResolutionError> {
        match parsed {
            Ok(items) => {
                for item in items {
                    self.visit_owned_mod(&item)?;
                }
            }
            Err(e) => blaze_trace::debug!("{}", e),
        }
        Ok(())
    }

    fn visit_owned_mod(&mut self, item: &ast::Item) -> Result<(), ModuleResolutionError> {
        if let ast::ItemKind::Mod(_, ident, kind) = &item.kind {
            self.visit_sub_mod(
                *ident,
                item,
                Module::new(
                    item.span,
                    Some(Cow::Owned(kind.clone())),
                    Cow::Owned(Vec::new()),
                    &[],
                ),
            )?;
        }
        Ok(())
    }

    /// Visit modules defined inside macro calls.
    fn visit_mod_outside_ast(
        &mut self,
        items: ThinVec<Box<ast::Item>>,
    ) -> Result<(), ModuleResolutionError> {
        for item in items {
            if let ast::ItemKind::MacCall(mac) = &item.kind {
                if is_cfg_if(mac) {
                    self.visit_cfg_items(parse_cfg_if(self.psess, mac))?;
                } else if is_cfg_select(mac) {
                    self.visit_cfg_items(parse_items_from_cfg_select(self.psess, mac))?;
                }
            } else {
                self.visit_owned_mod(&item)?;
            }
        }
        Ok(())
    }

    /// Visit modules from AST.
    fn visit_mod_from_ast(
        &mut self,
        items: &'ast [Box<ast::Item>],
    ) -> Result<(), ModuleResolutionError> {
        for item in items {
            if let ast::ItemKind::MacCall(mac) = &item.kind {
                if is_cfg_if(mac) {
                    self.visit_cfg_items(parse_cfg_if(self.psess, mac))?;
                }
                if is_cfg_select(mac) {
                    self.visit_cfg_items(parse_items_from_cfg_select(self.psess, mac))?;
                }
            }

            if let ast::ItemKind::Mod(_, ident, ref sub_mod_kind) = item.kind {
                let span = item.span;
                self.visit_sub_mod(
                    ident,
                    item,
                    Module::new(
                        span,
                        Some(Cow::Borrowed(sub_mod_kind)),
                        Cow::Owned(Vec::new()),
                        &item.attrs,
                    ),
                )?;
            }
        }
        Ok(())
    }

    fn visit_sub_mod(
        &mut self,
        ident: symbol::Ident,
        item: &'c ast::Item,
        sub_mod: Module<'ast>,
    ) -> Result<(), ModuleResolutionError> {
        let old_directory = self.directory.clone();
        // blaze: a `mod` that does not resolve is recorded with where it is declared, and the
        // walk goes on to its siblings (keep-going); nothing under it can be visited anyway.
        let sub_mod_kind = match self.peek_sub_mod(ident, item, &sub_mod) {
            Ok(kind) => kind,
            Err(mut error) => {
                error.declared_at = self.psess.span_to_debug_info(item.span);
                self.errors.push(error); // alloc: kept until the crate reports
                None
            }
        };
        if let Some(sub_mod_kind) = sub_mod_kind {
            self.insert_sub_mod(sub_mod_kind.clone())?;
            self.visit_sub_mod_inner(sub_mod, sub_mod_kind)?;
        }
        self.directory = old_directory;
        Ok(())
    }

    /// Inspect the given sub-module which we are about to visit and returns its kind.
    fn peek_sub_mod(
        &mut self,
        ident: symbol::Ident,
        item: &'c ast::Item,
        sub_mod: &Module<'ast>,
    ) -> Result<Option<SubModKind<'c, 'ast>>, ModuleResolutionError> {
        let skipped = contains_skip(&item.attrs);
        if skipped && (self.config_output.is_none() || !is_mod_decl(item)) {
            return Ok(None);
        }

        if is_mod_decl(item) {
            // mod foo;
            // Look for an extern file.
            self.find_external_module(ident, &item.attrs, sub_mod, skipped)
        } else {
            // An internal module (`mod foo { /* ... */ }`);
            Ok(Some(SubModKind::Internal(ident, &item.attrs)))
        }
    }

    fn insert_sub_mod(
        &mut self,
        sub_mod_kind: SubModKind<'c, 'ast>,
    ) -> Result<(), ModuleResolutionError> {
        match sub_mod_kind {
            SubModKind::External(mod_path, _, sub_mod) => {
                self.file_map
                    .entry(FileName::Real(mod_path))
                    .or_insert(sub_mod);
            }
            SubModKind::MultiExternal(mods) => {
                for (mod_path, _, sub_mod) in mods {
                    self.file_map
                        .entry(FileName::Real(mod_path))
                        .or_insert(sub_mod);
                }
            }
            SubModKind::Internal(..) => (),
        }
        Ok(())
    }

    fn visit_sub_mod_inner(
        &mut self,
        sub_mod: Module<'ast>,
        sub_mod_kind: SubModKind<'c, 'ast>,
    ) -> Result<(), ModuleResolutionError> {
        match sub_mod_kind {
            SubModKind::External(mod_path, directory_ownership, sub_mod) => {
                let directory = Directory {
                    path: mod_path.parent().unwrap_or(Path::new("")).to_path_buf(),
                    ownership: directory_ownership,
                };
                self.visit_sub_mod_after_directory_update(sub_mod, Some(directory))
            }
            SubModKind::Internal(ident, attrs) => {
                self.push_inline_mod_directory(ident, attrs);
                self.visit_sub_mod_after_directory_update(sub_mod, None)
            }
            SubModKind::MultiExternal(mods) => {
                for (mod_path, directory_ownership, sub_mod) in mods {
                    let directory = Directory {
                        path: mod_path.parent().unwrap_or(Path::new("")).to_path_buf(),
                        ownership: directory_ownership,
                    };
                    self.visit_sub_mod_after_directory_update(sub_mod, Some(directory))?;
                }
                Ok(())
            }
        }
    }

    fn visit_sub_mod_after_directory_update(
        &mut self,
        sub_mod: Module<'ast>,
        directory: Option<Directory>,
    ) -> Result<(), ModuleResolutionError> {
        if let Some(directory) = directory {
            self.directory = directory;
        }
        match (sub_mod.ast_mod_kind, sub_mod.items) {
            (Some(Cow::Borrowed(ast::ModKind::Loaded(items, _, _))), _) => {
                self.visit_mod_from_ast(items)
            }
            (Some(Cow::Owned(ast::ModKind::Loaded(items, _, _))), _) | (_, Cow::Owned(items)) => {
                self.visit_mod_outside_ast(items)
            }
            (_, _) => Ok(()),
        }
    }

    /// Find a file path in the filesystem which corresponds to the given module.
    fn find_external_module(
        &mut self,
        mod_name: symbol::Ident,
        attrs: &[ast::Attribute],
        sub_mod: &Module<'ast>,
        skipped: bool,
    ) -> Result<Option<SubModKind<'c, 'ast>>, ModuleResolutionError> {
        let error = |kind| ModuleResolutionError {
            module: mod_name.to_string(),
            declared_at: String::new(),
            kind,
        };
        // A direct #[path] takes precedence over nested paths and the default location.
        let (file_path, dir_ownership, outside) = if let Some(path) =
            Parser::submod_path_from_attr(attrs, &self.directory.path)
        {
            (
                path,
                DirectoryOwnership::Owned { relative: None },
                None,
            )
        } else {
            let outside = self.find_mods_outside_of_ast(attrs, sub_mod.span, mod_name, skipped);
            let relative = match self.directory.ownership {
                DirectoryOwnership::Owned { relative } => relative,
                DirectoryOwnership::UnownedViaBlock => None,
            };
            match self
                .psess
                .default_submod_path(mod_name, relative, &self.directory.path)
            {
                Ok(ModulePathSuccess {
                    file_path,
                    dir_ownership,
                }) => (file_path, dir_ownership, outside),
                Err(ModError::Resolve { file, error: cause }) => {
                    return Err(error(ModuleResolutionErrorKind::Resolve { file, error: cause }));
                }
                Err(ModError::FileNotFound(..)) if skipped || outside.is_some() => {
                    return Ok(outside.map(SubModKind::MultiExternal));
                }
                Err(ModError::FileNotFound(file, _)) => {
                    // A custom macro may consume the module tokens before expansion.
                    if contains_custom_attributes(attrs) {
                        blaze_trace::warn!("Couldn't find file for mod {};`", mod_name.to_string());
                        return Ok(None);
                    }
                    return Err(error(ModuleResolutionErrorKind::NotFound { file }));
                }
                Err(ModError::MultipleCandidates(default_path, secondary_path)) => {
                    return Err(error(ModuleResolutionErrorKind::MultipleCandidates {
                        default_path,
                        secondary_path,
                    }));
                }
            }
        };

        // A declaration's span belongs to the parent. Never use it as the body of a
        // skipped, failed or already visited external file.
        let Some(module) = self.parse_external(&file_path, sub_mod.span, mod_name, skipped) else {
            return Ok(outside.map(SubModKind::MultiExternal));
        };
        if let Some(mut modules) = outside {
            modules.push((file_path, dir_ownership, module));
            Ok(Some(SubModKind::MultiExternal(modules)))
        } else {
            Ok(Some(SubModKind::External(file_path, dir_ownership, module)))
        }
    }

    fn parse_external(
        &mut self,
        path: &Path,
        span: Span,
        mod_name: symbol::Ident,
        skipped: bool,
    ) -> Option<Module<'ast>> {
        let error = |kind| ModuleResolutionError {
            module: mod_name.to_string(),
            declared_at: self.psess.span_to_debug_info(span),
            kind,
        };
        let canonical = match path.canonicalize() {
            Ok(path) => path,
            Err(cause) if skipped && cause.kind() == std::io::ErrorKind::NotFound => return None,
            Err(cause) => {
                self.errors.push(error(ModuleResolutionErrorKind::Resolve {
                    file: path.to_owned(),
                    error: cause,
                }));
                return None;
            }
        };
        // Protect skipped declarations from config writes without parsing them or
        // preventing a later, unskipped declaration from loading the same file.
        if skipped && self.config_output != Some(canonical.as_path()) {
            return None;
        }
        if !self.visited.insert(canonical) || skipped {
            return None;
        }
        let Ok((attrs, items, span)) = Parser::parse_file_as_module(self.psess, path, span) else {
            self.errors.push(error(ModuleResolutionErrorKind::ParseError { file: path.to_owned() }));
            // finish_parse checks session-wide errors. This failure is already
            // recorded and must not cause valid siblings to fail as well.
            self.psess.reset_errors();
            return None;
        };
        (!contains_skip(&attrs)).then(|| {
            Module::new(
                span,
                Some(Cow::Owned(ast::ModKind::Unloaded)),
                Cow::Owned(items),
                &attrs,
            )
        })
    }

    fn push_inline_mod_directory(&mut self, id: symbol::Ident, attrs: &[ast::Attribute]) {
        if let Some(path) = find_path_value(attrs) {
            self.directory.path.push(path.as_str());
            self.directory.ownership = DirectoryOwnership::Owned { relative: None };
        } else {
            let id = id.as_str();
            // We have to push on the current module name in the case of relative
            // paths in order to ensure that any additional module paths from inline
            // `mod x { ... }` come after the relative extension.
            //
            // For example, a `mod z { ... }` inside `x/y.rs` should set the current
            // directory path to `/x/y/z`, not `/x/z` with a relative offset of `y`.
            if let DirectoryOwnership::Owned { relative } = &mut self.directory.ownership {
                if let Some(ident) = relative.take() {
                    // remove the relative offset
                    self.directory.path.push(ident.as_str());

                    // In the case where there is an x.rs and an ./x directory we want
                    // to prevent adding x twice. For example, ./x/x
                    if self.directory.path.exists() && !self.directory.path.join(id).exists() {
                        return;
                    }
                }
            }
            self.directory.path.push(id);
        }
    }

    fn find_mods_outside_of_ast(
        &mut self,
        attrs: &[ast::Attribute],
        span: Span,
        mod_name: symbol::Ident,
        skipped: bool,
    ) -> Option<Vec<(PathBuf, DirectoryOwnership, Module<'ast>)>> {
        // Filter nested path, like `#[cfg_attr(feature = "foo", path = "bar.rs")]`.
        let mut path_visitor = visitor::PathVisitor::default();
        for attr in attrs.iter() {
            if let Some(meta) = attr.meta() {
                path_visitor.visit_meta_item(&meta)
            }
        }
        // Some(empty) still supplies the module when all candidates were already visited.
        let mut result = None;
        for path in path_visitor.paths() {
            let actual_path = self.directory.path.join(&path);
            // Missing conditional variants are optional. Let canonicalize report all
            // other failures, including looping symlinks.
            if !matches!(actual_path.try_exists(), Ok(false)) {
                let modules = result.get_or_insert_with(Vec::new);
                if let Some(module) = self.parse_external(&actual_path, span, mod_name, skipped) {
                    modules.push((
                        actual_path,
                        DirectoryOwnership::Owned { relative: None },
                        module,
                    ));
                }
            }
        }
        result
    }
}

fn path_value(attr: &ast::Attribute) -> Option<Symbol> {
    if attr.has_name(sym::path) {
        attr.value_str()
    } else {
        None
    }
}

// N.B., even when there are multiple `#[path = ...]` attributes, we just need to
// examine the first one, since rustc ignores the second and the subsequent ones
// as unused attributes.
fn find_path_value(attrs: &[ast::Attribute]) -> Option<Symbol> {
    attrs.iter().flat_map(path_value).next()
}

// Accept both cfg_if! and cfg_if::cfg_if!, and any qualified cfg_select!.
fn is_cfg_if(mac: &ast::MacCall) -> bool {
    mac.path
        .segments
        .first()
        .is_some_and(|s| s.ident.name == Symbol::intern("cfg_if"))
}

fn is_cfg_select(mac: &ast::MacCall) -> bool {
    mac.path
        .segments
        .last()
        .is_some_and(|s| s.ident.name == Symbol::intern("cfg_select"))
}
