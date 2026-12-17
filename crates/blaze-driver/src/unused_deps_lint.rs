//! Unused-dependency lint policy shared by manifest and crate-root readers.

use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};

/// Effective lint level for `unused-dependency` on a workspace member.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnusedDepLevel {
    Allow,
    Warn,
    Deny,
    Forbid,
}

impl UnusedDepLevel {
    /// Applies `next` over `self`, preserving `Forbid` (Rust E0453: `forbid` cannot be lowered).
    pub const fn override_with(self, next: UnusedDepLevel) -> UnusedDepLevel {
        match self {
            UnusedDepLevel::Forbid => UnusedDepLevel::Forbid,
            UnusedDepLevel::Allow | UnusedDepLevel::Warn | UnusedDepLevel::Deny => next,
        }
    }

    /// The same spellings apply in lint attributes and manifest tables.
    pub fn from_toml_level(s: &str) -> Option<UnusedDepLevel> {
        if matches!(s, "allow" | "expect") {
            Some(Self::Allow)
        } else if s == "warn" {
            Some(Self::Warn)
        } else if s == "deny" {
            Some(Self::Deny)
        } else if s == "forbid" {
            Some(Self::Forbid)
        } else {
            None
        }
    }

    /// Combine successive workspace, member and source overrides in declaration order.
    pub const fn resolve(base: Option<Self>, next: Option<Self>) -> Option<Self> {
        match (base, next) {
            (Some(prev), Some(level)) => Some(prev.override_with(level)),
            (None, level) | (level, None) => level,
        }
    }
}

/// Recognized aliases in manifest lookup order.
pub const LINT_NAMES: [&str; 5] = [
    "unused_crate_dependencies",
    "unused_dependencies",
    "unused-dependencies",
    "unused_dependency",
    "unused-dependency",
];

/// Recognize unqualified and Blaze-qualified unused-dependency lint names.
pub fn is_unused_dep_lint_name(tool: Option<&str>, name: &str) -> bool {
    matches!(tool, None | Some("blaze")) && LINT_NAMES.contains(&name)
}

/// Parses leading crate-root inner lint attributes (`#![allow(...)]`, `#![expect(...)]`,
/// `#![warn(...)]`, `#![deny(...)]`, `#![forbid(...)]`) for unused-dependency lints.
pub fn parse_crate_root_lint_level(text: &str) -> Option<UnusedDepLevel> {
    struct Sig<'t> {
        text: &'t str,
        pos: usize,
        tokens: blaze_lex::Tokens<'t>,
    }
    impl<'t> Iterator for Sig<'t> {
        type Item = (TokenKind, &'t str);
        fn next(&mut self) -> Option<Self::Item> {
            loop {
                let token = self.tokens.next()?;
                let start = self.pos;
                self.pos = start.saturating_add(bstd::int::Cast::<u32, usize>::widen(token.len));
                if matches!(
                    token.kind,
                    TokenKind::Whitespace
                        | TokenKind::LineComment { .. }
                        | TokenKind::BlockComment { .. }
                ) {
                    continue;
                }
                if token.kind == TokenKind::Eof {
                    return None;
                }
                return Some((token.kind, self.text.get(start..self.pos)?));
            }
        }
    }

    let depth_of = |kind: TokenKind, depth: usize| -> usize {
        if matches!(kind, TokenKind::OpenBracket | TokenKind::OpenParen | TokenKind::OpenBrace) {
            depth.saturating_add(1)
        } else if matches!(
            kind,
            TokenKind::CloseBracket | TokenKind::CloseParen | TokenKind::CloseBrace
        ) {
            depth.saturating_sub(1)
        } else {
            depth
        }
    };

    let mut sig =
        Sig { text, pos: 0, tokens: tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) }
            .peekable();
    let mut level: Option<UnusedDepLevel> = None;

    loop {
        if !matches!(sig.next(), Some((TokenKind::Pound, _)))
            || !matches!(sig.next(), Some((TokenKind::Bang, _)))
            || !matches!(sig.next(), Some((TokenKind::OpenBracket, _)))
        {
            return level;
        }
        let mut depth = 1usize;
        let head = match sig.next() {
            Some((TokenKind::Ident, word)) => word,
            Some((kind, _)) => {
                depth = depth_of(kind, depth);
                while depth > 0 {
                    let Some((k, _)) = sig.next() else { break };
                    depth = depth_of(k, depth);
                }
                continue;
            }
            None => return level,
        };
        if let Some(next_level) = UnusedDepLevel::from_toml_level(head)
            .filter(|_| matches!(sig.peek(), Some(&(TokenKind::OpenParen, _))))
        {
            sig.next();
            depth = depth.saturating_add(1);
            let mut paren_depth = 1usize;
            while paren_depth > 0 {
                let Some((kind, word)) = sig.next() else {
                    return level;
                };
                depth = depth_of(kind, depth);
                paren_depth = depth_of(kind, paren_depth);
                if paren_depth == 0 {
                    break;
                }
                if paren_depth == 1 && kind == TokenKind::Ident {
                    let mut matched = false;
                    if matches!(sig.peek(), Some(&(TokenKind::Colon, _))) {
                        sig.next();
                        if matches!(sig.peek(), Some(&(TokenKind::Colon, _))) {
                            sig.next();
                            if let Some((TokenKind::Ident, second)) = sig.next() {
                                matched = is_unused_dep_lint_name(Some(word), second);
                            }
                        }
                    } else if !matches!(sig.peek(), Some(&(TokenKind::Eq, _))) {
                        matched = is_unused_dep_lint_name(None, word);
                    }
                    if matched {
                        level = UnusedDepLevel::resolve(level, Some(next_level));
                    }
                }
            }
        }
        while depth > 0 {
            let Some((kind, _)) = sig.next() else {
                return level;
            };
            depth = depth_of(kind, depth);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{UnusedDepLevel, parse_crate_root_lint_level};

    #[test]
    fn overrides_preserve_forbid_and_ignore_missing_levels() {
        let deny = Some(UnusedDepLevel::Deny);
        let forbid = Some(UnusedDepLevel::Forbid);
        assert_eq!(UnusedDepLevel::resolve(None, None), None);
        assert_eq!(UnusedDepLevel::resolve(None, deny), deny);
        assert_eq!(UnusedDepLevel::resolve(deny, None), deny);
        assert_eq!(UnusedDepLevel::resolve(deny, forbid), forbid);
        assert_eq!(UnusedDepLevel::resolve(forbid, deny), forbid);
    }

    #[test]
    fn crate_root_lint_attribute_parsing_covers_allow_warn_deny_forbid_and_aliases() {
        assert_eq!(parse_crate_root_lint_level("pub fn main() {}"), None);
        assert_eq!(
            parse_crate_root_lint_level("#![allow(unused_dependencies)]\npub fn f() {}"),
            Some(UnusedDepLevel::Allow)
        );
        assert_eq!(
            parse_crate_root_lint_level("#![allow(unused_crate_dependencies)]\npub fn f() {}"),
            Some(UnusedDepLevel::Allow)
        );
        assert_eq!(
            parse_crate_root_lint_level(
                "#![allow(blaze::unused_dependency, reason = \"compat\")]\n"
            ),
            Some(UnusedDepLevel::Allow)
        );
        assert_eq!(
            parse_crate_root_lint_level("#![expect(blaze::unused_dependencies)]\n"),
            Some(UnusedDepLevel::Allow)
        );
        assert_eq!(
            parse_crate_root_lint_level("// leading comment\n#![warn(unused_dependencies)]\n"),
            Some(UnusedDepLevel::Warn)
        );
        // Forbid cannot be lowered by a later allow.
        assert_eq!(
            parse_crate_root_lint_level(
                "#![forbid(unused_dependencies)]\n#![allow(unused_dependencies)]\n"
            ),
            Some(UnusedDepLevel::Forbid)
        );
        // Comments / strings after items do not count as inner attributes.
        assert_eq!(
            parse_crate_root_lint_level("pub fn f() {}\n#![allow(unused_dependencies)]\n"),
            None
        );
    }
}
