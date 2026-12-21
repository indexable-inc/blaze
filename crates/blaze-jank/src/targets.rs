//! Only the JSON adapters depend on a crate's codec.
use std::collections::{BTreeMap, BTreeSet};

// On 32/64-bit targets, all but the final base-65536 digit fit exactly
// in the mantissa. Large counts round only once, on the final addition.
pub(crate) fn count_score(count: usize) -> f64 {
    score_from_bytes(&count.to_be_bytes())
}

pub(crate) fn score_from_bytes(bytes: &[u8]) -> f64 {
    bytes.chunks_exact(2).fold(0.0, |score, pair| {
        score * 65536.0 + f64::from(u16::from_be_bytes([pair[0], pair[1]]))
    })
}

/// Shared ordering for source exports and the worker scheduler.
pub(crate) fn priority(
    (gain_a, cost_a, id_a): (f64, usize, &str),
    (gain_b, cost_b, id_b): (f64, usize, &str),
) -> std::cmp::Ordering {
    (gain_b / count_score(cost_b))
        .total_cmp(&(gain_a / count_score(cost_a)))
        .then_with(|| gain_b.total_cmp(&gain_a))
        .then_with(|| cost_a.cmp(&cost_b))
        .then_with(|| id_a.cmp(id_b))
}

#[derive(Clone, Debug, PartialEq)]
pub struct JankOriginCandidate {
    pub rank: usize,
    pub item_id: String,
    pub kind: &'static str,
    pub path: String,
    pub recommended_action: String,
    pub gain: f64,
    pub cost: usize,
}

pub(crate) trait AuditValue: Sized {
    fn field(&self, key: &str) -> Option<&Self>;
    fn rows(&self) -> Result<&[Self], String>;
    fn label(&self) -> Result<&str, String>;
    fn number(&self) -> Result<f64, String>;

    fn required(&self, key: &str) -> Result<&Self, String> {
        self.field(key)
            .ok_or_else(|| format!("missing audit field {key}"))
    }
}

fn candidate<V: AuditValue>(
    row: &V,
    kind: &'static str,
    action: &str,
    gain: f64,
) -> Result<JankOriginCandidate, String> {
    let id = row.required("id")?.label()?;
    let raw = row.required("path")?.label()?;
    let parts: Vec<_> = raw
        .split('/')
        .filter(|p| !p.is_empty() && *p != ".")
        .collect();
    if id.trim().is_empty()
        || raw.starts_with('/')
        || raw.contains('\0')
        || parts.is_empty()
        || parts.contains(&"..")
    {
        return Err(format!("invalid audit target {id:?} at {raw:?}"));
    }
    if !gain.is_finite() || gain < 0.0 {
        return Err(format!("invalid audit gain for {id:?}"));
    }
    Ok(JankOriginCandidate {
        rank: 0,
        item_id: id.into(),
        kind,
        path: parts.join("/"),
        recommended_action: action.into(),
        gain: gain.max(0.0),
        cost: 1,
    })
}

/// An audit identifies one representative file per intervention. Use the
/// origin's combined score or the number of symptoms covered by a chokepoint.
/// Keep the raw slice ID so feedback can be applied directly to the ledger.
pub(crate) fn rank<V: AuditValue>(
    origins: &V,
    points: &V,
) -> Result<Vec<JankOriginCandidate>, String> {
    let mut rows = Vec::new();
    for row in origins.rows()? {
        rows.push(candidate(
            row,
            "origin",
            "enforce the invariant at the origin",
            row.required("combined_score")?.number()?,
        )?);
    }
    for row in points.rows()? {
        let targets = row.required("targets")?.rows()?;
        if targets.is_empty() {
            return Err("empty chokepoint targets".into());
        }
        let action = row.required("recommendation")?.label()?;
        let symptoms = row.required("symptoms")?.rows()?;
        for symptom in symptoms {
            symptom.label()?;
        }
        for target in targets {
            rows.push(candidate(
                target,
                "chokepoint",
                action,
                count_score(symptoms.len()),
            )?);
        }
    }
    rows.sort_unstable_by(|a, b| {
        b.gain
            .total_cmp(&a.gain)
            .then_with(|| a.item_id.cmp(&b.item_id))
            .then_with(|| a.kind.cmp(b.kind))
            .then_with(|| a.recommended_action.cmp(&b.recommended_action))
    });
    let mut ids = BTreeMap::new();
    for (i, row) in rows.iter_mut().enumerate() {
        if let Some(old) = ids.insert(&row.item_id, &row.path) {
            if old != &row.path {
                return Err(format!("conflicting paths for {}", row.item_id));
            }
        }
        row.rank = i + 1;
    }
    Ok(rows)
}

pub(crate) fn disjoint(rows: Vec<JankOriginCandidate>) -> Vec<JankOriginCandidate> {
    let mut paths = BTreeSet::new();
    rows.into_iter()
        .filter(|row| paths.insert(row.path.clone()))
        .collect()
}
