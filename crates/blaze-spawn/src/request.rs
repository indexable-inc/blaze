//! `SpawnRequest`: a spawned command as a canonical record keyed from text (READINESS.md 1a, S1;
//! 1d's time zone, locale and `SOURCE_DATE_EPOCH` rows).

use core::fmt;

use blaze_ids::{ContentId, Hasher};
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::guarded::GuardedVec;
use crate::{Malformed, Put, RecordBytes, Take, guest_path_ok};

/// The request record's layout word.
const LAYOUT: u64 = u64::from_le_bytes(*b"bzspreq1");

/// The key's domain.
const DOMAIN: &str = "blaze v2 spawn request 1";

/// The kernel interface the guest program is given.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum Personality {
    Xnu = 1,
    Linux = 2,
}

impl Personality {
    const fn tag(self) -> u8 {
        match self {
            Personality::Xnu => 1,
            Personality::Linux => 2,
        }
    }

    fn from_tag(tag: u8) -> Option<Personality> {
        match tag {
            1 => Some(Personality::Xnu),
            2 => Some(Personality::Linux),
            _ => None,
        }
    }
}

/// The machine the guest is told it runs on, whatever the host is: part of the key, so a tool that
/// sizes its work by the core count gives the same bytes everywhere.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Machine {
    pub cpus: u16,
    pub page: u32,
    pub memory: u64,
}

/// The one declared machine today.
pub const MACHINE_V1: Machine = Machine { cpus: 1, page: 16384, memory: 8 << 30 };

/// A program by its pinned bytes' SHA-256 and where the guest sees it; never a host path.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct Tool {
    pub name: String,
    pub digest: [u8; 32],
    pub guest_path: String,
}

/// One entry of the read grant, by content. A folder whole (`Tree`) is a coarse proof covering
/// all under it.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub enum Input {
    File { path: String, digest: ContentId },
    Tree { path: String, digest: ContentId },
}

impl Input {
    /// The guest path the entry grants.
    pub fn path(&self) -> &str {
        match self {
            Input::File { path, .. } | Input::Tree { path, .. } => path.as_str(),
        }
    }

    fn tag(&self) -> u8 {
        match self {
            Input::File { .. } => 1,
            Input::Tree { .. } => 2,
        }
    }

    fn digest(&self) -> &ContentId {
        match self {
            Input::File { digest, .. } | Input::Tree { digest, .. } => digest,
        }
    }
}

/// The environment every request holds, sorted by name: the C locale, the epoch as the build
/// date, and UTC as the time zone (READINESS.md 1d). A request may restate one with the same
/// value; another value is refused.
pub fn fixed_env() -> [(&'static str, &'static str); 4] {
    [("LANG", "C"), ("LC_ALL", "C"), ("SOURCE_DATE_EPOCH", "0"), ("TZ", "UTC0")]
}

/// A spawned command as a record. Field order is the encoding's order and the key's.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct SpawnRequest {
    /// The step's key: seeds the guest's clock and randomness.
    pub step: ContentId,
    pub personality: Personality,
    pub machine: Machine,
    /// The identity of the guest's dyld, shared cache and libSystem (the host's OS build digest
    /// on macOS).
    pub userland: ContentId,
    pub program: Tool,
    /// Further programs the program may start (nested spawns), sorted by name.
    pub tools: Vec<Tool>,
    pub args: Vec<String>,
    /// The whole environment, sorted by name, the fixed entries among it.
    pub env: Vec<(String, String)>,
    pub cwd: String,
    pub stdin: Vec<u8>,
    /// The read grant, sorted by path.
    pub reads: Vec<Input>,
    /// The writable folders, sorted.
    pub writes: Vec<String>,
    /// The files already in the writable folders, with their digests, sorted by path.
    pub present: Vec<(String, ContentId)>,
}

/// Why a request was not made. Each names the entry it refused.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub enum RequestError {
    /// The environment names one variable twice.
    EnvTwice { name: String },
    /// The environment sets a fixed variable (`fixed_env`) to another value.
    FixedEnv { name: &'static str },
    /// The read grant names one path twice.
    ReadTwice { path: String },
    /// The writable folders name one path twice.
    WriteTwice { path: String },
    /// Two tools have one name.
    ToolTwice { name: String },
    /// Two present files have one path.
    PresentTwice { path: String },
    /// A guest path is not absolute, or holds a `..` component or a NUL.
    Path { what: &'static str, path: String },
}

impl fmt::Display for RequestError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RequestError::EnvTwice { name } => {
                write!(f, "`{name}`: a spawn request's environment names it twice (one value per name)", name = name.as_str())
            }
            RequestError::FixedEnv { name } => write!(
                f,
                "`{name}`: a spawn request may not change it; every spawn runs with it fixed so its output is the same on every machine (READINESS.md 1d)"
            ),
            RequestError::ReadTwice { path } => write!(f, "`{path}`: a spawn request's read grant names it twice", path = path.as_str()),
            RequestError::WriteTwice { path } => {
                write!(f, "`{path}`: a spawn request's writable folders name it twice", path = path.as_str())
            }
            RequestError::ToolTwice { name } => write!(f, "`{name}`: a spawn request pins two tools by this name", name = name.as_str()),
            RequestError::PresentTwice { path } => {
                write!(f, "`{path}`: a spawn request's present files name it twice", path = path.as_str())
            }
            RequestError::Path { what, path } => write!(
                f,
                "`{path}`: a spawn request's {what} must be an absolute guest path without `..` or NUL", path = path.as_str()
            ),
        }
    }
}

impl fmt::Debug for RequestError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl core::error::Error for RequestError {}

impl DropWith<Alloc<'_>> for RequestError {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        match self {
            Self::EnvTwice { name } | Self::ToolTwice { name } => name.drop_with(alloc),
            Self::ReadTwice { path } | Self::WriteTwice { path } | Self::PresentTwice { path }
            | Self::Path { path, .. } => path.drop_with(alloc),
            Self::FixedEnv { .. } => {}
        }
    }
}

/// Sorts by key and copies only the key needed for a duplicate diagnostic.
fn sort_once<T>(items: &mut [T], key: fn(&T) -> &str) -> Option<String> using alloc: Alloc<'_> {
    items.sort_unstable_by(|a, b| key(a).cmp(key(b)));
    let pair = items.windows(2).find(|pair| key(&pair[0]) == key(&pair[1]))?;
    Some(String::from_str(key(&pair[1])))
}

/// Whether `items` is strictly increasing by `key` (so sorted, and each key once).
fn strictly_sorted<T>(items: &[T], key: fn(&T) -> &str) -> bool {
    items.windows(2).all(|pair| key(&pair[0]) < key(&pair[1]))
}

impl SpawnRequest {
    /// A canonical request: the environment sorted with the fixed entries inserted, every set
    /// sorted, and every repeat, changed fixed variable and ill-formed guest path refused.
    /// All owned fields must come from the same grant, used again for `drop_with`.
    pub fn new(
        step: ContentId,
        personality: Personality,
        machine: Machine,
        userland: ContentId,
        #[blaze::consumes] program: Tool,
        #[blaze::consumes] tools: Vec<Tool>,
        #[blaze::consumes] args: Vec<String>,
        #[blaze::consumes] env: Vec<(String, String)>,
        #[blaze::consumes] cwd: String,
        #[blaze::consumes] stdin: Vec<u8>,
        #[blaze::consumes] reads: Vec<Input>,
        #[blaze::consumes] writes: Vec<String>,
        #[blaze::consumes] present: Vec<(String, ContentId)>,
    ) -> Result<SpawnRequest, RequestError> using alloc: Alloc<'_> {
        let mut request = LinearGuard::new(
            Self { step, personality, machine, userland, program, tools, args, env, cwd, stdin, reads, writes, present },
            |request| request.drop_with(alloc),
        );
        let env = &mut request.env;
        if let Some(name) = sort_once(env.as_mut_slice(), |(name, _)| name.as_str()) {
            return Err(RequestError::EnvTwice { name });
        }
        for (name, value) in fixed_env() {
            match env.binary_search_by(|(have, _)| have.as_str().cmp(name)) {
                Ok(at) => {
                    if env[at].1.as_str() != value {
                        return Err(RequestError::FixedEnv { name });
                    }
                }
                Err(at) => env.insert_shift(at, (String::from_str(name), String::from_str(value))),
            }
        }
        if let Some(name) = sort_once(request.tools.as_mut_slice(), |tool| tool.name.as_str()) {
            return Err(RequestError::ToolTwice { name });
        }
        if let Some(path) = sort_once(request.reads.as_mut_slice(), |input| input.path()) {
            return Err(RequestError::ReadTwice { path });
        }
        if let Some(path) = sort_once(request.writes.as_mut_slice(), |path| path.as_str()) {
            return Err(RequestError::WriteTwice { path });
        }
        if let Some(path) = sort_once(request.present.as_mut_slice(), |(path, _)| path.as_str()) {
            return Err(RequestError::PresentTwice { path });
        }
        if let Some((what, path)) = request.ill_formed_path() {
            return Err(RequestError::Path { what, path: String::from_str(path) });
        }
        Ok(LinearGuard::dismiss(request))
    }

    /// Return the field and offending path together, without scanning it twice.
    fn ill_formed_path(&self) -> Option<(&'static str, &str)> {
        if !guest_path_ok(&self.cwd) {
            return Some(("cwd", self.cwd.as_str()));
        }
        if !guest_path_ok(&self.program.guest_path) {
            return Some(("program", self.program.guest_path.as_str()));
        }
        if let Some(tool) = self.tools.iter().find(|tool| !guest_path_ok(&tool.guest_path)) {
            return Some(("tools", tool.guest_path.as_str()));
        }
        if let Some(input) = self.reads.iter().find(|input| !guest_path_ok(input.path())) {
            return Some(("reads", input.path()));
        }
        if let Some(path) = self.writes.iter().find(|path| !guest_path_ok(path)) {
            return Some(("writes", path.as_str()));
        }
        if let Some((path, _)) = self.present.iter().find(|(path, _)| !guest_path_ok(path)) {
            return Some(("present", path.as_str()));
        }
        None
    }

    /// The one encoding: the layout word, then every field in declared order.
    pub fn encode(&self, out: &mut GuardedVec<'_, u8>) {
        self.write_record(out);
    }

    fn write_record(&self, out: &mut impl RecordBytes) {
        let mut put = Put { out };
        put.u64(LAYOUT);
        put.id(&self.step);
        put.u8(self.personality.tag());
        put.u16(self.machine.cpus);
        put.u32(self.machine.page);
        put.u64(self.machine.memory);
        put.id(&self.userland);
        put_tool(&mut put, &self.program);
        put.count(self.tools.len(), "tools");
        for tool in self.tools.iter() {
            put_tool(&mut put, tool);
        }
        put.count(self.args.len(), "args");
        for arg in self.args.iter() {
            put.str(arg, "args");
        }
        put.count(self.env.len(), "env");
        for (name, value) in self.env.iter() {
            put.str(name, "env");
            put.str(value, "env");
        }
        put.str(&self.cwd, "cwd");
        put.bytes(&self.stdin, "stdin");
        put.count(self.reads.len(), "reads");
        for input in self.reads.iter() {
            put.u8(input.tag());
            put.str(input.path(), "reads");
            put.id(input.digest());
        }
        put.count(self.writes.len(), "writes");
        for path in self.writes.iter() {
            put.str(path, "writes");
        }
        put.count(self.present.len(), "present");
        for (path, digest) in self.present.iter() {
            put.str(path, "present");
            put.id(digest);
        }
    }

    /// The request's key: its encoding under the domain `"blaze v2 spawn request 1"`.
    pub fn key(&self, _alloc: Alloc<'_>) -> ContentId {
        let mut hash = Hasher::new(DOMAIN);
        self.write_record(&mut hash);
        hash.finish()
    }

    /// The request in `bytes`, refused unless canonical: every set strictly sorted, the fixed
    /// environment present with its values, every guest path well formed, nothing after the end.
    pub fn decode(bytes: &[u8]) -> Result<SpawnRequest, Malformed> using alloc: Alloc<'_> {
        let mut take = Take::new(bytes);
        let layout = take.u64()?;
        if layout != LAYOUT {
            return Err(Malformed::Layout(layout));
        }
        let step = take.id()?;
        let Some(personality) = Personality::from_tag(take.u8()?) else {
            return Err(Malformed::NotCanonical { field: "personality" });
        };
        let machine = Machine { cpus: take.u16()?, page: take.u32()?, memory: take.u64()? };
        let userland = take.id()?;
        let program = take_tool(&mut take, "program")?;
        let mut request = LinearGuard::new(
            Self {
                step, personality, machine, userland, program,
                tools: Vec::new(), args: Vec::new(), env: Vec::new(), cwd: String::new(),
                stdin: Vec::new(), reads: Vec::new(), writes: Vec::new(), present: Vec::new(),
            },
            |request| request.drop_with(alloc),
        );
        take.record_list(&mut request.tools, |take| with alloc = alloc { take_tool(take, "tools") })?;
        take.record_list(&mut request.args, |take| with alloc = alloc { Ok(String::from_str(take.str("args")?)) })?;
        take.record_list(&mut request.env, |take| with alloc = alloc {
            let name = take.str("env")?;
            let value = take.str("env")?;
            Ok((String::from_str(name), String::from_str(value)))
        })?;
        request.cwd.push_str(take.str("cwd")?);
        request.stdin.extend_from_slice(take.bytes()?);
        take.record_list(&mut request.reads, |take| with alloc = alloc {
            let tag = take.u8()?;
            let path = take.str("reads")?;
            let digest = take.id()?;
            match tag {
                1 => Ok(Input::File { path: String::from_str(path), digest }),
                2 => Ok(Input::Tree { path: String::from_str(path), digest }),
                0 | 3..=u8::MAX => Err(Malformed::NotCanonical { field: "reads" }),
            }
        })?;
        take.record_list(&mut request.writes, |take| with alloc = alloc { Ok(String::from_str(take.str("writes")?)) })?;
        take.record_list(&mut request.present, |take| with alloc = alloc {
            let path = take.str("present")?;
            let digest = take.id()?;
            Ok((String::from_str(path), digest))
        })?;
        take.end()?;

        if !strictly_sorted(&request.tools, |tool| tool.name.as_str()) {
            return Err(Malformed::Unsorted { field: "tools" });
        }
        if !strictly_sorted(&request.env, |(name, _)| name.as_str()) {
            return Err(Malformed::Unsorted { field: "env" });
        }
        if !strictly_sorted(&request.reads, |input| input.path()) {
            return Err(Malformed::Unsorted { field: "reads" });
        }
        if !strictly_sorted(&request.writes, |path| path.as_str()) {
            return Err(Malformed::Unsorted { field: "writes" });
        }
        if !strictly_sorted(&request.present, |(path, _)| path.as_str()) {
            return Err(Malformed::Unsorted { field: "present" });
        }
        let fixed_held = fixed_env().iter().all(|&(name, value)| {
            request.env.binary_search_by(|(have, _)| have.as_str().cmp(name))
                .is_ok_and(|at| request.env[at].1.as_str() == value)
        });
        if !fixed_held {
            return Err(Malformed::NotCanonical { field: "env" });
        }
        if let Some((field, _)) = request.ill_formed_path() {
            return Err(Malformed::NotCanonical { field });
        }
        Ok(LinearGuard::dismiss(request))
    }
}

fn put_tool(put: &mut Put<'_, impl RecordBytes>, tool: &Tool) {
    put.str(&tool.name, "tool name");
    put.raw32(&tool.digest);
    put.str(&tool.guest_path, "tool guest path");
}

fn take_tool(take: &mut Take<'_>, field: &'static str) -> Result<Tool, Malformed> using alloc: Alloc<'_> {
    let name = take.str(field)?;
    let digest = take.array::<32>()?;
    let guest_path = take.str(field)?;
    Ok(Tool { name: String::from_str(name), digest, guest_path: String::from_str(guest_path) })
}

impl DropWith<Alloc<'_>> for Tool {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.name.drop_with(alloc);
        self.guest_path.drop_with(alloc);
    }
}

impl DropWith<Alloc<'_>> for Input {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        match self {
            Self::File { path, .. } | Self::Tree { path, .. } => path.drop_with(alloc),
        }
    }
}

impl DropWith<Alloc<'_>> for SpawnRequest {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.program.drop_with(alloc);
        self.tools.drop_with_alloc_elems(alloc);
        self.args.drop_with_alloc_elems(alloc);
        self.env.drop_with_fn(alloc, |(name, value)| {
            name.drop_with(alloc);
            value.drop_with(alloc);
        });
        self.cwd.drop_with(alloc);
        self.stdin.drop_with(alloc);
        self.reads.drop_with_alloc_elems(alloc);
        self.writes.drop_with_alloc_elems(alloc);
        self.present.drop_with_fn(alloc, |(path, _)| path.drop_with(alloc));
    }
}

impl fmt::Debug for Tool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Tool")
            .field("name", &self.name.as_str())
            .field("digest", &self.digest)
            .field("guest_path", &self.guest_path.as_str())
            .finish()
    }
}

impl fmt::Debug for Input {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let kind = match self {
            Self::File { .. } => "File",
            Self::Tree { .. } => "Tree",
        };
        f.debug_struct(kind).field("path", &self.path()).field("digest", self.digest()).finish()
    }
}

impl fmt::Debug for SpawnRequest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // A capability string has no formatter of its own. Expose borrowed text only.
        struct Rows<I>(I);
        impl<I: Iterator + Clone> fmt::Debug for Rows<I>
        where
            I::Item: fmt::Debug,
        {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_list().entries(self.0.clone()).finish()
            }
        }
        f.debug_struct("SpawnRequest")
            .field("step", &self.step)
            .field("personality", &self.personality)
            .field("machine", &self.machine)
            .field("userland", &self.userland)
            .field("program", &self.program)
            .field("tools", &self.tools)
            .field("args", &Rows(self.args.iter().map(|arg| arg.as_str())))
            .field("env", &Rows(self.env.iter().map(|(k, v)| (k.as_str(), v.as_str()))))
            .field("cwd", &self.cwd.as_str())
            .field("stdin", &self.stdin)
            .field("reads", &self.reads)
            .field("writes", &Rows(self.writes.iter().map(|path| path.as_str())))
            .field("present", &Rows(self.present.iter().map(|(path, id)| (path.as_str(), id))))
            .finish()
    }
}
