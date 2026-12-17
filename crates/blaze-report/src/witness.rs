//! Evidence behind a diagnostic and exact source edits for its fixes.

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum WitnessKind {
    EffectCall,
    Counterexample,
    Capability,
    Origin,
    Note,
}

impl WitnessKind {
    /// Stable wire spelling.
    pub const fn label(self) -> &'static str {
        match self {
            Self::EffectCall => "effect_call",
            Self::Counterexample => "counterexample",
            Self::Capability => "capability",
            Self::Origin => "origin",
            Self::Note => "note",
        }
    }

    pub const fn prefix(self) -> &'static str {
        match self {
            Self::EffectCall => "effect",
            Self::Counterexample => "SMT counterexample",
            Self::Capability => "capability",
            Self::Origin => "origin",
            Self::Note => "witness",
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct WitnessStep {
    pub at: Option<String>,
    pub kind: WitnessKind,
    pub detail: String,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WitnessStepRef<'a> {
    pub at: Option<&'a str>,
    pub kind: WitnessKind,
    pub detail: &'a str,
}

impl WitnessStep {
    pub fn new(kind: WitnessKind, detail: impl Into<String>, at: Option<&str>) -> Self {
        Self { at: at.map(str::to_owned), kind, detail: detail.into() }
    }

    pub fn effect_call(detail: impl Into<String>, at: Option<&str>) -> Self {
        Self::new(WitnessKind::EffectCall, detail, at)
    }

    pub fn counterexample(detail: impl Into<String>, at: Option<&str>) -> Self {
        Self::new(WitnessKind::Counterexample, detail, at)
    }

    pub fn capability(detail: impl Into<String>, at: Option<&str>) -> Self {
        Self::new(WitnessKind::Capability, detail, at)
    }

    pub fn origin(detail: impl Into<String>, at: Option<&str>) -> Self {
        Self::new(WitnessKind::Origin, detail, at)
    }

    pub fn note(detail: impl Into<String>, at: Option<&str>) -> Self {
        Self::new(WitnessKind::Note, detail, at)
    }

    pub fn as_ref(&self) -> WitnessStepRef<'_> {
        WitnessStepRef { at: self.at.as_deref(), kind: self.kind, detail: &self.detail }
    }
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct WitnessChain {
    pub steps: Vec<WitnessStep>,
    pub summary: Option<String>,
}

impl WitnessChain {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_summary(mut self, summary: impl Into<String>) -> Self {
        self.summary = Some(summary.into());
        self
    }

    pub fn step(mut self, step: WitnessStep) -> Self {
        self.steps.push(step);
        self
    }

    pub fn effect_call(self, detail: impl Into<String>, at: Option<&str>) -> Self {
        self.step(WitnessStep::effect_call(detail, at))
    }

    pub fn counterexample(self, detail: impl Into<String>, at: Option<&str>) -> Self {
        self.step(WitnessStep::counterexample(detail, at))
    }

    pub fn capability(self, detail: impl Into<String>, at: Option<&str>) -> Self {
        self.step(WitnessStep::capability(detail, at))
    }

    pub fn is_empty(&self) -> bool {
        self.steps.is_empty() && self.summary.is_none()
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum PatchError {
    ReversedRange { start: u32, end: u32 },
    ReplaceLengthMismatch { expected: u32, actual: usize },
    OverlappingEdits {
        path: String,
        first_start: u32,
        first_end: u32,
        second_start: u32,
        second_end: u32,
    },
}

impl core::fmt::Display for PatchError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::ReversedRange { start, end } => write!(f, "reversed patch range {start}..{end}"),
            Self::ReplaceLengthMismatch { expected, actual } => {
                write!(f, "patch replaces {expected} bytes but original text has {actual} bytes")
            }
            Self::OverlappingEdits { path, first_start, first_end, second_start, second_end } => {
                write!(f, "overlapping edits in {path}: {first_start}..{first_end} and {second_start}..{second_end}")
            }
        }
    }
}

impl core::error::Error for PatchError {}

/// Insertions at either boundary are valid, but two insertions at a single point are ambiguous.
pub(crate) fn edits_overlap(a_start: u32, a_end: u32, b_start: u32, b_end: u32) -> bool {
    (a_start < b_end && b_start < a_end)
        || (a_start == a_end && b_start == b_end && a_start == b_start)
}

fn split_rooted_drive(path: &str) -> (Option<&str>, &str) {
    path.split_once(':')
        .filter(|(letter, rest)| {
            matches!(letter.as_bytes(), [b'a'..=b'z' | b'A'..=b'Z']) && rest.starts_with(['/', '\\'])
        })
        .map_or((None, path), |(letter, rest)| (Some(letter), rest))
}

fn is_unc(path: &str) -> bool {
    matches!(path.as_bytes(), [b'\\', b'\\', next, ..] | [b'/', b'/', next, ..] if *next != b'/' && *next != b'\\')
}

/// Resolve relative paths against the workspace before lexical normalization.
pub fn normalize_path_with_root(path: &str, workspace: Option<&str>) -> String {
    let (path_drive, path_rest) = split_rooted_drive(path);
    if path_drive.is_none() && let Some(root) = workspace {
        if !path_rest.starts_with(['/', '\\']) {
            let separator = if root.ends_with(['/', '\\']) { "" } else { "/" };
            return normalize_path(&format!("{root}{separator}{path}"));
        }
        if !is_unc(path)
            && let (Some(root_drive), _) = split_rooted_drive(root)
        {
            return normalize_path(&format!("{root_drive}:{path}"));
        }
    }
    normalize_path(path)
}

/// Lexical comparison key only. Keep the original path in the report.
fn normalize_path(path: &str) -> String {
    let unc = is_unc(path);
    // The server and share belong to the UNC root.
    let root_depth = if unc { 2 } else { 0 };
    // Keep a rooted drive outside the component stack so ".." cannot remove it.
    let (drive, path) = split_rooted_drive(path);
    let rooted = path.starts_with(['/', '\\']);
    let mut parts = Vec::new();
    for part in path.split(['/', '\\']) {
        match part {
            "" | "." => {}
            ".." if parts.len() > root_depth && parts.last().is_some_and(|last| *last != "..") => {
                let _ = parts.pop();
            }
            ".." if rooted => {}
            component => parts.push(component),
        }
    }
    if let Some(letter) = drive {
        format!("{}:/{}", letter.to_ascii_lowercase(), parts.join("/"))
    } else if unc {
        format!("//{}", parts.join("/"))
    } else if rooted {
        format!("/{}", parts.join("/"))
    } else if parts.is_empty() {
        String::from(".")
    } else {
        parts.join("/")
    }
}

/// Replace bytes `start..end` in `path` only if they still equal `replace`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PatchEdit {
    end: u32,
    path: String,
    with: String,
    start: u32,
    reason: String,
    replace: String,
}

impl PatchEdit {
    pub fn new(
        path: impl Into<String>,
        start: u32,
        end: u32,
        replace: impl Into<String>,
        with: impl Into<String>,
        reason: impl Into<String>,
    ) -> Result<Self, PatchError> {
        let edit = Self {
            end,
            path: path.into(),
            with: with.into(),
            start,
            reason: reason.into(),
            replace: replace.into(),
        };
        edit.validate()?;
        Ok(edit)
    }

    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn start(&self) -> u32 {
        self.start
    }

    pub fn end(&self) -> u32 {
        self.end
    }

    pub fn replace(&self) -> &str {
        &self.replace
    }

    pub fn with(&self) -> &str {
        &self.with
    }

    pub fn reason(&self) -> &str {
        &self.reason
    }

    pub fn validate(&self) -> Result<(), PatchError> {
        let expected = self.end.checked_sub(self.start).ok_or(PatchError::ReversedRange {
            start: self.start,
            end: self.end,
        })?;
        let actual = self.replace.len();
        if usize::try_from(expected) != Ok(actual) {
            return Err(PatchError::ReplaceLengthMismatch { expected, actual });
        }
        Ok(())
    }

    fn normalized_range(&self, workspace: Option<&str>) -> (String, u32, u32) {
        (normalize_path_with_root(self.path(), workspace), self.start, self.end)
    }

    pub(super) fn check_pair(&self, other: &Self) -> Result<(), PatchError> {
        Self::check_ranges(&self.normalized_range(None), &other.normalized_range(None))
    }

    fn check_ranges(
        (path, start, end): &(String, u32, u32),
        (other_path, other_start, other_end): &(String, u32, u32),
    ) -> Result<(), PatchError> {
        if path == other_path && edits_overlap(*start, *end, *other_start, *other_end) {
            return Err(PatchError::OverlappingEdits {
                path: path.clone(),
                first_start: *start,
                first_end: *end,
                second_start: *other_start,
                second_end: *other_end,
            });
        }
        Ok(())
    }

    /// Check lexical overlap without a workspace root. Callers with a workspace should use
    /// `PatchEdit::validate_group_with_root(fix.patches(), roots.workspace)`.
    pub fn validate_group(edits: &[Self]) -> Result<(), PatchError> {
        Self::validate_group_with_root(edits, None)
    }

    /// Resolve relative paths against the workspace and check overlap without reordering edits.
    pub fn validate_group_with_root(edits: &[Self], workspace: Option<&str>) -> Result<(), PatchError> {
        for edit in edits {
            edit.validate()?;
        }
        if edits.len() < 2 {
            return Ok(());
        }
        let mut sorted: Vec<_> = edits.iter().map(|edit| edit.normalized_range(workspace)).collect();
        // At equal starts, insertions precede replacements so they cannot hide an overlap.
        sorted.sort_unstable();
        for (first, second) in sorted.iter().zip(sorted.iter().skip(1)) {
            Self::check_ranges(first, second)?;
        }
        Ok(())
    }
}

/// An edit relative to a plain finding. Its file and original bytes come from the finding.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PatchRef<'a> {
    pub end: u32,
    pub with: &'a str,
    pub start: u32,
    pub reason: &'a str,
}

#[cfg(test)]
mod tests {
    use super::{PatchEdit, PatchError, normalize_path, normalize_path_with_root};
    use crate::Fix;

    #[test]
    fn unc_shares_are_distinct_from_single_slash_and_drive_roots() -> Result<(), PatchError> {
        let unc = r"\\server\share\a.rs";
        let rooted = "/server/share/a.rs";
        assert_eq!(normalize_path(unc), "//server/share/a.rs");
        assert_eq!(normalize_path("//server/share/dir/../../../a.rs"), normalize_path(unc));
        assert_eq!(normalize_path_with_root("server/share/a.rs", Some("/")), rooted);
        PatchEdit::validate_group(&[
            PatchEdit::new(unc, 0, 1, "a", "b", "")?,
            PatchEdit::new(rooted, 0, 1, "a", "b", "")?,
            PatchEdit::new(r"C:\server\share\a.rs", 0, 1, "a", "b", "")?,
        ])
    }

    #[test]
    fn parent_components_cannot_pop_a_drive_root() {
        assert_eq!(normalize_path("C:\\a\\..\\..\\b"), "c:/b");
        assert_eq!(normalize_path("C:/b"), normalize_path("c:/b"));
        assert_eq!(normalize_path("C:/.."), "c:/");
    }

    #[test]
    fn patch_ranges_count_bytes() -> Result<(), PatchError> {
        assert_eq!(
            PatchEdit::new("a", 5, 3, "", "", ""),
            Err(PatchError::ReversedRange { start: 5, end: 3 })
        );
        assert_eq!(
            PatchEdit::new("a", 3, 4, "é", "", ""),
            Err(PatchError::ReplaceLengthMismatch { expected: 1, actual: 2 })
        );
        PatchEdit::new("a", 3, 5, "é", "", "")?.validate()
    }

    #[test]
    fn overlapping_replacements_reject_path_aliases() -> Result<(), PatchError> {
        let original = PatchEdit::new("src/lib.rs", 0, 2, "ab", "x", "")?;
        // This sorts between the dot-prefixed alias and the original before normalization.
        let between = PatchEdit::new("src/b.rs", 0, 2, "ab", "z", "")?;
        for path in ["./src/lib.rs", "src/a/../lib.rs", "src//./lib.rs", "src\\lib.rs"] {
            let alias = PatchEdit::new(path, 1, 3, "bc", "y", "")?;
            assert!(matches!(original.check_pair(&alias), Err(PatchError::OverlappingEdits { .. })));
            assert!(matches!(
                PatchEdit::validate_group(&[original.clone(), between.clone(), alias]),
                Err(PatchError::OverlappingEdits { .. })
            ));
        }
        Ok(())
    }

    #[test]
    fn workspace_resolves_relative_and_absolute_aliases() -> Result<(), PatchError> {
        let edits = [
            PatchEdit::new("src/lib.rs", 0, 2, "ab", "x", "")?,
            PatchEdit::new("/w/src/lib.rs", 1, 3, "bc", "y", "")?,
        ];
        PatchEdit::validate_group(&edits)?;
        PatchEdit::validate_group_with_root(&edits, Some("/other"))?;
        assert!(matches!(
            PatchEdit::validate_group_with_root(&edits, Some("/w")),
            Err(PatchError::OverlappingEdits { path, .. }) if path == "/w/src/lib.rs"
        ));
        Ok(())
    }

    #[test]
    fn triple_slash_paths_overlap_workspace_relative_edits() -> Result<(), PatchError> {
        let edits = [
            PatchEdit::new("///w/src/a.rs", 0, 2, "ab", "x", "")?,
            PatchEdit::new("src/a.rs", 1, 3, "bc", "y", "")?,
        ];
        assert!(matches!(
            PatchEdit::validate_group_with_root(&edits, Some("/w")),
            Err(PatchError::OverlappingEdits { path, .. }) if path == "/w/src/a.rs"
        ));
        Ok(())
    }

    #[test]
    fn rooted_paths_inherit_the_workspace_drive() -> Result<(), PatchError> {
        let edits = [
            PatchEdit::new("src\\lib.rs", 0, 2, "ab", "x", "")?,
            PatchEdit::new("\\w\\src\\lib.rs", 1, 3, "bc", "y", "")?,
        ];
        assert!(matches!(
            PatchEdit::validate_group_with_root(&edits, Some("C:\\w")),
            Err(PatchError::OverlappingEdits { path, .. }) if path == "c:/w/src/lib.rs"
        ));
        Ok(())
    }

    #[test]
    fn overlapping_replacements_accept_distinct_paths() -> Result<(), PatchError> {
        let original = PatchEdit::new("src/lib.rs", 0, 2, "ab", "x", "")?;
        let other = PatchEdit::new("src/other.rs", 1, 3, "bc", "y", "")?;
        original.check_pair(&other)?;
        PatchEdit::validate_group(&[original, other])
    }

    #[test]
    fn patches_conflict_only_within_the_same_path() -> Result<(), PatchError> {
        let middle = PatchEdit::new("a", 2, 5, "abc", "", "")?;
        let fix = Fix::patch(middle.clone())?
            .with_patch(PatchEdit::new("a", 0, 2, "ab", "x", "")?)?
            .with_patch(PatchEdit::new("b", 2, 5, "abc", "y", "")?)?;
        for conflicting in [
            PatchEdit::new("a", 4, 6, "cd", "", "")?,
            PatchEdit::new("a", 3, 3, "", "x", "")?,
        ] {
            assert!(matches!(fix.clone().with_patch(conflicting), Err(PatchError::OverlappingEdits { .. })));
        }
        let insertion = PatchEdit::new("a", 2, 2, "", "x", "")?;
        let boundaries = fix.with_patch(insertion.clone())?
            .with_patch(PatchEdit::new("a", 5, 5, "", "y", "")?)?
            .with_patch(PatchEdit::new("b", 2, 2, "", "z", "")?)?;
        PatchEdit::validate_group(boundaries.patches())?;
        assert!(matches!(boundaries.with_patch(insertion), Err(PatchError::OverlappingEdits { .. })));
        let interior = PatchEdit::new("a", 4, 4, "", "z", "")?;
        assert!(matches!(Fix::patch(interior)?.with_patch(middle), Err(PatchError::OverlappingEdits { .. })));
        Ok(())
    }
}
