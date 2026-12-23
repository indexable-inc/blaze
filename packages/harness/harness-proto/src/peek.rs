//! What the app asks the daemon about the things an agent's words point at, for their chips and hover cards: a GitHub
//! pull request's or issue's state ([`GhRef`] in, [`GhItem`] out, all of a chat's in one batched query) and a web page's
//! OpenGraph card ([`PageMeta`]); and, while a card shows a pull request whose checks are not all done, each check by
//! itself ([`GhChecks`]: what runs, its step, since when). The daemon fetches (packages/harness/harness/src/github.rs, page.rs); nothing here is
//! guessed: what could not be fetched comes back with `error` naming it and its state unset.
#![blaze::sans_io]

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::hash::{Hash, Hasher};

use blaze_data::{Cursor, FromValue, ShapeError, ToValue, Value};
use blaze_own::{DefaultIn, String};
use crate::OwnedVec;

use crate::wire::{Out, named, or_default, record};

/// A pull request or an issue.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GhKind {
    Pr,
    Issue,
}

impl GhKind {
    /// Its name on the wire.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Pr => "pr",
            Self::Issue => "issue",
        }
    }
}

impl<A: Allocator + Clone> ToValue<A> for GhKind {
    fn to_value(&self, alloc: A) -> Value<A> {
        self.name().to_value(alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for GhKind {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        named(c, [Self::Pr, Self::Issue], Self::name)
    }
}

/// One thing a chip names: `repo` is `owner/name`, `n` its number. Equal, ordered and hashed by those three, whatever
/// allocator holds the text.
#[derive(Clone)]
pub struct GhRef<A: Allocator> {
    pub kind: GhKind,
    pub repo: String<A>,
    pub n: u64,
}

impl<A: Allocator> GhRef<A> {
    fn key(&self) -> (GhKind, &str, u64) {
        (self.kind, self.repo.as_str(), self.n)
    }
}

impl<A: Allocator> PartialEq for GhRef<A> {
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}

impl<A: Allocator> Eq for GhRef<A> {}

impl<A: Allocator> PartialOrd for GhRef<A> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<A: Allocator> Ord for GhRef<A> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.key().cmp(&other.key())
    }
}

impl<A: Allocator> Hash for GhRef<A> {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.key().hash(h);
    }
}

/// Where it stands. A pull request is open, a draft, merged or closed; an issue open, closed (completed) or closed as not
/// planned.
// `Debug` (derived, the blaze-text exception) for `assert_eq!` in the harness's GitHub tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GhState {
    Open,
    Draft,
    Merged,
    Closed,
    NotPlanned,
}

impl GhState {
    /// Its name on the wire.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Open => "open",
            Self::Draft => "draft",
            Self::Merged => "merged",
            Self::Closed => "closed",
            Self::NotPlanned => "not_planned",
        }
    }
}

impl<A: Allocator + Clone> ToValue<A> for GhState {
    fn to_value(&self, alloc: A) -> Value<A> {
        self.name().to_value(alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for GhState {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        named(c, [Self::Open, Self::Draft, Self::Merged, Self::Closed, Self::NotPlanned], Self::name)
    }
}

/// A pull request's head commit's combined checks (GitHub's `statusCheckRollup`): `ERROR` reads as a failure, `EXPECTED`
/// as pending.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GhCi {
    Success,
    Failure,
    Pending,
}

impl GhCi {
    /// Its name on the wire.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Success => "success",
            Self::Failure => "failure",
            Self::Pending => "pending",
        }
    }
}

impl<A: Allocator + Clone> ToValue<A> for GhCi {
    fn to_value(&self, alloc: A) -> Value<A> {
        self.name().to_value(alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for GhCi {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        named(c, [Self::Success, Self::Failure, Self::Pending], Self::name)
    }
}

/// What the daemon found for one [`GhRef`]. With `error` set (the repository or number does not exist, `gh` is not
/// signed in, the query failed) `state` and `ci` are none: the chip shows its unknown state, never a guess.
#[derive(Clone, PartialEq)]
pub struct GhItem<A: Allocator> {
    pub kind: GhKind,
    pub repo: String<A>,
    pub n: u64,
    pub state: Option<GhState>,
    /// None for an issue, a pull request with no checks, or one whose checks could not be read.
    pub ci: Option<GhCi>,
    pub title: String<A>,
    pub url: String<A>,
    pub author: String<A>,
    /// Lines added and removed (a pull request's).
    pub additions: u64,
    pub deletions: u64,
    /// The first lines of its description, cut at [`BODY_MAX`] bytes on a character boundary.
    pub body: String<A>,
    /// Left out of the map when empty.
    pub error: String<A>,
}

impl<A: Allocator + Clone> GhItem<A> {
    /// An empty answer to `r`, nothing known yet, in `alloc`.
    #[must_use]
    pub fn of<B: Allocator>(r: &GhRef<B>, alloc: A) -> Self {
        Self {
            kind: r.kind,
            repo: String::from_str_in(&r.repo, alloc.clone()),
            n: r.n,
            state: None,
            ci: None,
            title: String::new_in(alloc.clone()),
            url: String::new_in(alloc.clone()),
            author: String::new_in(alloc.clone()),
            additions: 0,
            deletions: 0,
            body: String::new_in(alloc.clone()),
            error: String::new_in(alloc),
        }
    }

    /// One that could not be fetched, `error` saying why (it names the repository and number itself).
    #[must_use]
    pub fn failed<B: Allocator>(r: &GhRef<B>, error: String<A>) -> Self {
        let alloc = error.allocator().clone();
        Self { error, ..Self::of(r, alloc) }
    }

    /// The ref it answers, in `alloc`.
    #[must_use]
    pub fn at<B: Allocator>(&self, alloc: B) -> GhRef<B> {
        GhRef { kind: self.kind, repo: String::from_str_in(&self.repo, alloc), n: self.n }
    }
}

/// Where one check of a pull request's head commit stands, in the order a card lists them: what failed first, then what
/// runs, then what waits; passed and skipped ones are counted, not listed. A check run's `CANCELLED`, `TIMED_OUT`,
/// `ACTION_REQUIRED` and `STARTUP_FAILURE` read as failed, `NEUTRAL`, `SKIPPED` and `STALE` as skipped; a commit status's
/// `ERROR` as failed, `PENDING` as running and `EXPECTED` as queued.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GhCheckState {
    Failed,
    Running,
    Queued,
    Passed,
    Skipped,
}

impl GhCheckState {
    /// Its name on the wire.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Failed => "failed",
            Self::Running => "running",
            Self::Queued => "queued",
            Self::Passed => "passed",
            Self::Skipped => "skipped",
        }
    }
}

impl<A: Allocator + Clone> ToValue<A> for GhCheckState {
    fn to_value(&self, alloc: A) -> Value<A> {
        self.name().to_value(alloc)
    }
}

impl<A: Allocator + Clone> FromValue<A> for GhCheckState {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        named(c, [Self::Failed, Self::Running, Self::Queued, Self::Passed, Self::Skipped], Self::name)
    }
}

/// One check: a GitHub Actions job or another app's check run, or a commit status. Times are Unix seconds, 0 when GitHub
/// gave none (`started` is when it was queued while it waits, when it started once it runs).
#[derive(Clone, PartialEq)]
pub struct GhCheck<A: Allocator> {
    pub name: String<A>,
    pub state: GhCheckState,
    /// The workflow it is a job of (empty for a check run that is no job, or a commit status; left out when empty).
    pub workflow: String<A>,
    /// The step in progress while it runs, by the job's own step list (empty when it reports none; left out when empty).
    pub step: String<A>,
    pub started: i64,
    pub completed: i64,
    /// Its page: a job's log, a check run's details, a status's target (left out when empty).
    pub url: String<A>,
}

/// A pull request's head commit's checks one by one (`github_checks`): at most [`CHECKS_MAX`] of `total`. With `error`
/// set (the pull request could not be read, `gh` failed) `checks` is empty.
#[derive(Clone, PartialEq)]
pub struct GhChecks<A: Allocator> {
    pub repo: String<A>,
    pub n: u64,
    pub checks: OwnedVec<GhCheck<A>, A>,
    /// How many checks the commit has: `checks.len()`, or more past [`CHECKS_MAX`].
    pub total: u64,
    /// Left out of the map when empty.
    pub error: String<A>,
}

impl<A: Allocator + Clone> GhChecks<A> {
    /// Nothing known yet of `r`'s checks, in `alloc`.
    #[must_use]
    pub fn of<B: Allocator>(r: &GhRef<B>, alloc: A) -> Self {
        Self {
            repo: String::from_str_in(&r.repo, alloc.clone()),
            n: r.n,
            checks: OwnedVec::new_in(alloc.clone()),
            total: 0,
            error: String::new_in(alloc),
        }
    }

    /// `r`'s checks could not be read, `error` saying why (it names the repository and number itself).
    #[must_use]
    pub fn failed<B: Allocator>(r: &GhRef<B>, error: String<A>) -> Self {
        let alloc = error.allocator().clone();
        Self { error, ..Self::of(r, alloc) }
    }
}

impl<A: Allocator> GhChecks<A> {
    /// Whether a check has yet to finish (a shown card asks again while one has).
    #[must_use]
    pub fn unfinished(&self) -> bool {
        self.checks.iter().any(|c| matches!(c.state, GhCheckState::Running | GhCheckState::Queued))
    }
}

/// The most checks one `github_checks` answer lists.
pub const CHECKS_MAX: usize = 50;
/// The most steps of each check it reads to find the one in progress.
pub const STEPS_MAX: usize = 60;

/// How much of a description an item carries.
pub const BODY_MAX: usize = 600;
/// The most refs one request may ask after (a chat with more asks in batches).
pub const REFS_MAX: usize = 100;

/// A web page's card: its OpenGraph (else `<title>` and meta description) title, description and site name, its
/// `og:image` saved where the app can read it (`image`, a local path; empty when it has none or it could not be fetched),
/// and its favicon the same way (`icon`, a local PNG or JPEG: the page's `apple-touch-icon` or `icon` link, else the
/// site's `/favicon.ico`; empty when it has none the app can draw, and the app shows a globe). With `error` set nothing
/// else is known (`error` left out of the map when empty).
#[derive(Clone, PartialEq)]
pub struct PageMeta<A: Allocator> {
    pub url: String<A>,
    pub title: String<A>,
    pub description: String<A>,
    pub site: String<A>,
    pub image: String<A>,
    pub icon: String<A>,
    pub error: String<A>,
}

/// Every field empty, nothing allocated.
impl<A: Allocator + Clone> DefaultIn<A> for PageMeta<A> {
    fn try_default_in(alloc: A) -> Result<Self, blaze_own::AllocFailure> {
        Ok(Self {
            url: String::new_in(alloc.clone()),
            title: String::new_in(alloc.clone()),
            description: String::new_in(alloc.clone()),
            site: String::new_in(alloc.clone()),
            image: String::new_in(alloc.clone()),
            icon: String::new_in(alloc.clone()),
            error: String::new_in(alloc),
        })
    }
}

// ---------------------------------------------------------------- writing and reading

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for GhRef<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        o.field("kind", &self.kind).field("repo", &self.repo).field("n", &self.n);
        o.done()
    }
}

impl<A: Allocator + Clone> FromValue<A> for GhRef<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        record(c, |f| Ok(Self { kind: f.take("kind")?, repo: f.take("repo")?, n: f.take("n")? }))
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for GhItem<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        o.field("kind", &self.kind)
            .field("repo", &self.repo)
            .field("n", &self.n)
            .some("state", &self.state)
            .some("ci", &self.ci)
            .field("title", &self.title)
            .field("url", &self.url)
            .field("author", &self.author)
            .field("additions", &self.additions)
            .field("deletions", &self.deletions)
            .field("body", &self.body)
            .text_unless_empty("error", &self.error);
        o.done()
    }
}

impl<A: Allocator + Clone> FromValue<A> for GhItem<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        let a = &a;
        record(c, |f| {
            Ok(Self {
                kind: f.take("kind")?,
                repo: f.take("repo")?,
                n: f.take("n")?,
                state: f.take_opt("state")?,
                ci: f.take_opt("ci")?,
                title: or_default(f, "title", a)?,
                url: or_default(f, "url", a)?,
                author: or_default(f, "author", a)?,
                additions: or_default(f, "additions", a)?,
                deletions: or_default(f, "deletions", a)?,
                body: or_default(f, "body", a)?,
                error: or_default(f, "error", a)?,
            })
        })
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for GhCheck<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        o.field("name", &self.name)
            .field("state", &self.state)
            .text_unless_empty("workflow", &self.workflow)
            .text_unless_empty("step", &self.step)
            .field("started", &self.started)
            .field("completed", &self.completed)
            .text_unless_empty("url", &self.url);
        o.done()
    }
}

impl<A: Allocator + Clone> FromValue<A> for GhCheck<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        let a = &a;
        record(c, |f| {
            Ok(Self {
                name: f.take("name")?,
                state: f.take("state")?,
                workflow: or_default(f, "workflow", a)?,
                step: or_default(f, "step", a)?,
                started: or_default(f, "started", a)?,
                completed: or_default(f, "completed", a)?,
                url: or_default(f, "url", a)?,
            })
        })
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for GhChecks<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        o.field("repo", &self.repo)
            .field("n", &self.n)
            .field("checks", &self.checks)
            .field("total", &self.total)
            .text_unless_empty("error", &self.error);
        o.done()
    }
}

impl<A: Allocator + Clone> FromValue<A> for GhChecks<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        let a = &a;
        record(c, |f| {
            Ok(Self {
                repo: f.take("repo")?,
                n: f.take("n")?,
                checks: or_default(f, "checks", a)?,
                total: or_default(f, "total", a)?,
                error: or_default(f, "error", a)?,
            })
        })
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for PageMeta<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut o = Out::new(alloc);
        o.field("url", &self.url)
            .field("title", &self.title)
            .field("description", &self.description)
            .field("site", &self.site)
            .field("image", &self.image)
            .field("icon", &self.icon)
            .text_unless_empty("error", &self.error);
        o.done()
    }
}

impl<A: Allocator + Clone> FromValue<A> for PageMeta<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let a = c.alloc().clone();
        let a = &a;
        record(c, |f| {
            Ok(Self {
                url: f.take("url")?,
                title: or_default(f, "title", a)?,
                description: or_default(f, "description", a)?,
                site: or_default(f, "site", a)?,
                image: or_default(f, "image", a)?,
                icon: or_default(f, "icon", a)?,
                error: or_default(f, "error", a)?,
            })
        })
    }
}
