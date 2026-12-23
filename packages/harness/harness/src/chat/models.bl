//! The models each agent kind last listed (`models` events), kept by the daemon across its restarts in
//! `$HARNESS_HOME/models.cbor`, so a chat whose own log has none (one from before chats listed them, or one whose agent
//! is not running) can still choose: the picker shows this list ([`harness_proto::msg::Reply::Sessions`]'s `models`)
//! and [`super::Chat::choose`] checks against it. Every claude (or codex) that starts lists its models again, and the
//! newest list replaces the one kept.
//!
//! The file is one deterministic-CBOR map, kind to models. It is written beside (`models.cbor.tmp`), synced, renamed
//! over, and the directory synced, so a crash leaves the old list or the new one. A file that does not decode is
//! renamed aside (`models.cbor.corrupt-<ms>`) and named on stderr, never read as empty in place.
use crate::err::{Context, Error, Result};
use crate::proto::{self, H, List, ModelChoice, Str};
use crate::sync::Mutex;
use blaze_data::ToValue;
use blaze_own::BTreeMap;
use std::fs::File;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

/// By agent kind, the models it last listed: [`harness_proto::msg::Reply::Sessions`]'s `models` as it is.
pub type ByKind = BTreeMap<Str, List<ModelChoice>, H>;

/// The file's name under `$HARNESS_HOME`.
pub const FILE: &str = "models.cbor";

/// The kept lists and the file they persist to.
pub struct Cache {
    path: PathBuf,
    /// Shared with readers as a snapshot, replaced whole on a change.
    by_kind: Arc<ByKind>,
    /// What the lists are held in.
    a: H,
}

impl Cache {
    /// The lists kept at `path`, held in `a`: none when there is no file yet; a file that does not decode is renamed
    /// aside (named in the error's place on stderr) and the cache starts empty.
    pub fn restore(path: PathBuf, a: H) -> Self {
        let by_kind = match std::fs::read(&path) {
            Ok(bytes) => match decode(&bytes, a) {
                Ok(m) => m,
                Err(e) => {
                    let aside = path.with_extension(format!("cbor.corrupt-{}", super::now_ms()));
                    match std::fs::rename(&path, &aside) {
                        Ok(()) => eprintln!("models cache {}: {e:#}; moved to {}, starting with no models listed", path.display(), aside.display()),
                        Err(r) => eprintln!("models cache {}: {e:#}; moving it to {} failed too ({r})", path.display(), aside.display()),
                    }
                    ByKind::new_in(a)
                }
            },
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => ByKind::new_in(a),
            Err(e) => {
                eprintln!("models cache {}: reading it: {e}; starting with no models listed", path.display());
                ByKind::new_in(a)
            }
        };
        Self { path, by_kind: Arc::new(by_kind), a }
    }

    /// Every kind's list, as kept now.
    pub fn snapshot(&self) -> Arc<ByKind> {
        self.by_kind.clone()
    }

    /// Kind `kind` listed `models`: kept, and written through when it differs from what was kept. Whether it changed.
    ///
    /// # Errors
    /// The file's IO (the list is still kept in memory), naming the path.
    pub fn learn(&mut self, kind: &str, models: &[ModelChoice]) -> Result<bool> {
        if kind.is_empty() || models.is_empty() || self.by_kind.get(kind).is_some_and(|m| same(m.as_slice(), models)) {
            return Ok(false);
        }
        Arc::make_mut(&mut self.by_kind).insert(proto::text(kind, self.a), List::from_slice_in(models, self.a));
        write_atomic(&self.path, encode(&self.by_kind, self.a).as_slice())?;
        Ok(true)
    }
}

/// Whether two lists hold the same models, field by field (`H` is a handle with no `PartialEq`, so the derived one of
/// `ModelChoice<H>` cannot be used).
fn same(x: &[ModelChoice], y: &[ModelChoice]) -> bool {
    x.len() == y.len()
        && x.iter().zip(y).all(|(m, n)| {
            (&m.id, &m.model, &m.name, &m.about, &m.efforts, &m.effort) == (&n.id, &n.model, &n.name, &n.about, &n.efforts, &n.effort)
        })
}

/// The file's bytes for `m`, in `a`: one map, kind to its list (each model as `Reply::Sessions` sends it).
fn encode(m: &ByKind, a: H) -> proto::Bytes {
    let mut out = proto::Map::new_in(a);
    for (kind, list) in m.iter() {
        out.insert(kind.clone(), list.to_value(a));
    }
    proto::encode(&out, a)
}

/// The lists a file's bytes hold, in `a`.
///
/// # Errors
/// Bytes that are not deterministic CBOR, not a map, or a kind whose list is not a list of models (naming the kind).
fn decode(bytes: &[u8], a: H) -> Result<ByKind> {
    let v = harness_proto::cbor::read(bytes, a).map_err(|e| Error::msg(format!("not deterministic CBOR: {e}")))?;
    let Some(m) = v.as_map() else { return Err(Error::msg("not a map of agent kind to its models")) };
    let mut out = ByKind::new_in(a);
    for (kind, list) in m.iter() {
        let models = blaze_data::Cursor::root(list, a)
            .get::<List<ModelChoice>>()
            .map_err(|e| Error::msg(format!("{kind}'s models: {e}")))?;
        out.insert(proto::text(kind, a), models);
    }
    Ok(out)
}

/// `bytes` at `path`, whole or not at all: written beside, synced, renamed over, the directory synced.
fn write_atomic(path: &Path, bytes: &[u8]) -> Result<()> {
    let tmp = path.with_extension("cbor.tmp");
    let mut f = File::create(&tmp).with_context(|| format!("creating {}", tmp.display()))?;
    f.write_all(bytes).with_context(|| format!("writing {}", tmp.display()))?;
    f.sync_all().with_context(|| format!("fsync {}", tmp.display()))?;
    std::fs::rename(&tmp, path).with_context(|| format!("renaming {} over {}", tmp.display(), path.display()))?;
    if let Some(dir) = path.parent() {
        File::open(dir).and_then(|d| d.sync_all()).with_context(|| format!("fsync {}", dir.display()))?;
    }
    Ok(())
}

/// The daemon's cache, at `$HARNESS_HOME/models.cbor`, restored by [`restore`] as the daemon starts.
static CACHE: OnceLock<Mutex<Cache>> = OnceLock::new();

/// An access before daemon startup restores the same file once, using the process heap.
fn cache(a: Option<H>) -> &'static Mutex<Cache> {
    CACHE.get_or_init(|| {
        let a = a.unwrap_or_else(|| blaze_own::Heap::process().shared());
        Mutex::new(Cache::restore(crate::paths::home().join(FILE), a))
    })
}

/// Restore the daemon's cache now, its lists held in `a` (at start, so a corrupt file is reported then). A second call
/// keeps the first cache.
pub fn restore(a: H) {
    let c = cache(Some(a));
    let n = c.lock().snapshot().len();
    if n > 0 {
        eprintln!("models cache: {n} agent kind(s) listed before");
    }
}

/// Whether kind `kind` can start on `model` at `effort` (a spawn's): each named must be in the list it last gave (the
/// model by [`ModelChoice::is`], the effort among that model's). A kind that never listed (Cursor) passes its model to
/// the agent unchecked, which refuses it itself; an effort needs the model's entry to be known.
///
/// # Errors
/// Naming the model or effort and what the list has instead.
pub fn check(kind: &str, model: Option<&str>, effort: Option<&str>) -> Result<()> {
    let all = snapshot();
    let Some(list) = all.get(kind) else {
        if effort.is_some() {
            return Err(Error::msg(format!("{kind} has listed no models, so effort {effort:?} is not known to be one it takes")));
        }
        return Ok(());
    };
    let ids = || list.iter().map(|c| c.id.as_str()).collect::<Vec<_>>().join(", ");
    let entry = match model {
        Some(m) => Some(list.iter().find(|c| c.is(m)).ok_or_else(|| Error::msg(format!("{kind} does not offer model {m:?} (it lists {})", ids())))?),
        None => None,
    };
    if let Some(e) = effort {
        let Some(c) = entry else { return Err(Error::msg(format!("effort {e:?} for {kind} names no model, so it is not known to take it"))) };
        if !c.efforts.iter().any(|x| x == e) {
            return Err(Error::msg(format!("{kind}'s {} takes efforts {:?}, not {e:?}", c.id, c.efforts)));
        }
    }
    Ok(())
}

/// Every kind's list, as the daemon keeps it.
pub fn snapshot() -> Arc<ByKind> {
    cache(None).lock().snapshot()
}

/// Kind `kind`'s agent listed `models` (a `models` event it wrote): kept, and `list` clients told when it changed.
pub fn learned(kind: &str, models: &[ModelChoice]) {
    let learned = cache(None).lock().learn(kind, models);
    match learned {
        Ok(true) => crate::daemon::changed(),
        Ok(false) => {}
        Err(e) => eprintln!("models cache: keeping {kind}'s models: {e:#}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::DefaultIn;

    fn h() -> H {
        blaze_own::testing::heap().shared()
    }

    fn dir(name: &str) -> Result<PathBuf> {
        let d = std::env::temp_dir().join(format!("harness-models-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d)?;
        Ok(d)
    }

    fn choice(id: &str, model: &str, name: &str, efforts: &[&str], effort: Option<&str>) -> ModelChoice {
        let a = h();
        ModelChoice {
            id: proto::text(id, a),
            model: proto::text(model, a),
            name: proto::text(name, a),
            efforts: proto::texts(efforts, a),
            effort: proto::opt_text(effort, a),
            ..ModelChoice::default_in(a)
        }
    }

    fn opus() -> Vec<ModelChoice> {
        vec![choice("opus", "claude-opus-5-5", "Opus 5.5", &["low", "high"], None), choice("haiku", "claude-haiku-5", "Haiku 5", &[], None)]
    }

    /// persisted-state-round-trips: what a daemon learned, a fresh daemon restores equal, and its file is byte for byte
    /// the encoding a fresh cache of the same lists writes; learning the same list again writes nothing new.
    #[test]
    fn the_models_cache_round_trips() -> Result<()> {
        let d = dir("roundtrip")?;
        let path = d.join(FILE);
        let mut c = Cache::restore(path.clone(), h());
        assert!(c.snapshot().is_empty(), "no file: nothing listed");
        assert!(c.learn("claude", &opus())?);
        assert!(c.learn("codex", &[choice("gpt-5.6", "", "", &[], Some("medium"))])?);
        assert!(!c.learn("claude", &opus())?, "the same list again is no change");
        let back = Cache::restore(path.clone(), h());
        let (kept, restored) = (c.snapshot(), back.snapshot());
        assert_eq!(restored.len(), kept.len());
        assert!(kept.iter().all(|(k, l)| restored.get(k.as_str()).is_some_and(|r| same(r.as_slice(), l.as_slice()))), "restored equal");
        let bytes = std::fs::read(&path)?;
        assert_eq!(bytes, encode(&restored, h()).as_slice(), "the file is the restored lists' encoding");
        let fresh = d.join("fresh.cbor");
        let mut f = Cache::restore(fresh.clone(), h());
        f.learn("codex", restored.get("codex").ok_or_else(|| Error::msg("missing codex"))?.as_slice())?;
        f.learn("claude", restored.get("claude").ok_or_else(|| Error::msg("missing claude"))?.as_slice())?;
        assert_eq!(std::fs::read(&fresh)?, bytes, "a fresh cache of the same lists writes the same bytes");
        assert!(!d.join("models.cbor.tmp").exists(), "no temp file left");
        Ok(())
    }

    /// A file that does not decode is moved aside, never read as empty in its place: the next write does not lose it.
    #[test]
    fn a_corrupt_models_cache_is_moved_aside() -> Result<()> {
        let d = dir("corrupt")?;
        let path = d.join(FILE);
        std::fs::write(&path, b"\xff not cbor")?;
        let mut c = Cache::restore(path.clone(), h());
        assert!(c.snapshot().is_empty());
        assert!(!path.exists(), "moved aside");
        let aside: Vec<_> = std::fs::read_dir(&d)?
            .map(|entry| entry.map(|e| e.file_name().to_string_lossy().into_owned()))
            .collect::<Result<_, _>>()?;
        assert!(aside.iter().any(|n| n.starts_with("models.cbor.corrupt-")), "kept as {aside:?}");
        c.learn("claude", &opus())?;
        assert!(Cache::restore(path, h()).snapshot().get("claude").is_some_and(|l| same(l.as_slice(), &opus())));
        Ok(())
    }
}
