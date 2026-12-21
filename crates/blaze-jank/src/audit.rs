use crate::{
    Audit, JankOriginCandidate,
    json::{self, Value, list, object, of, text},
    targets::{self, AuditValue},
};
use std::fmt::Write;

impl AuditValue for Value {
    fn field(&self, key: &str) -> Option<&Self> {
        self.get(key)
    }
    fn rows(&self) -> Result<&[Self], String> {
        self.as_list().ok_or_else(|| "expected audit array".into())
    }
    fn label(&self) -> Result<&str, String> {
        self.as_str().ok_or_else(|| "expected audit string".into())
    }
    fn number(&self) -> Result<f64, String> {
        self.as_f64().ok_or_else(|| "expected audit score".into())
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct AuditTelemetry {
    pub candidates: Vec<JankOriginCandidate>,
    pub fas_cycle_breakers: usize,
}

impl Audit {
    pub fn telemetry(&self) -> Result<AuditTelemetry, String> {
        Ok(AuditTelemetry {
            candidates: targets::rank(
                &json::parse(&self.origins)?,
                &json::parse(&self.chokepoints)?,
            )?,
            fas_cycle_breakers: json::parse(&self.fas_cycle_breakers)?.rows()?.len(),
        })
    }

    /// Select the highest-ranked source finding per file.
    pub fn to_refine_worklist_json(&self) -> Result<String, String> {
        let mut best = std::collections::BTreeMap::new();
        for finding in &self.findings {
            let current = best.entry(finding.path.as_str()).or_insert(finding);
            if targets::priority(
                (finding.gain, finding.cost, &finding.item_id),
                (current.gain, current.cost, &current.item_id),
            ).is_lt() {
                *current = finding;
            }
        }
        self.export(best.into_values())
    }

    /// Preserve every source span.
    pub fn to_all_findings_worklist_json(&self) -> Result<String, String> {
        self.export(self.findings.iter())
    }

    fn export<'a>(&self, findings: impl Iterator<Item = &'a crate::SourceFinding>) -> Result<String, String> {
        let mut paths = std::collections::BTreeSet::new();
        let mut items = Vec::new();
        for f in findings {
            paths.insert(f.path.as_str());
            items.push(f.row());
        }
        let rows = targets::disjoint(self.telemetry()?.candidates);
        let legacy = rows.into_iter().filter(|c| !paths.contains(c.path.as_str())).map(|c| {
            object([
                ("item_id", text(&c.item_id)),
                ("kind", text(c.kind)),
                ("paths", list([text(&c.path)])),
                ("recommended_action", text(&c.recommended_action)),
                ("gain", of(&c.gain)),
                ("cost", of(&c.cost)),
            ])
        });
        items.extend(legacy);
        Ok(json::to_string(&object([("items", list(items))])))
    }
}

impl AuditTelemetry {
    pub fn format_blaze_tab(&self) -> String {
        fn cell(s: &str) -> String {
            let mut out = String::with_capacity(s.len());
            for c in s.chars() {
                match c {
                    '\\' => out.push_str("\\\\"),
                    '\t' => out.push_str("\\t"),
                    '\n' => out.push_str("\\n"),
                    '\r' => out.push_str("\\r"),
                    c if c.is_control() => {
                        let _ = write!(out, "\\u{:04x}", u32::from(c));
                    }
                    c => out.push(c),
                }
            }
            out
        }
        let mut out = String::from("rank\titem_id\tkind\tpath\tgain\tcost\trecommended_action\n");
        for c in &self.candidates {
            let _ = writeln!(
                out,
                "{}\t{}\t{}\t{}\t{}\t{}\t{}",
                c.rank,
                cell(&c.item_id),
                cell(c.kind),
                cell(&c.path),
                c.gain,
                c.cost,
                cell(&c.recommended_action)
            );
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::{Audit, AuditTelemetry, AuditValue, JankOriginCandidate, json};

    #[test]
    fn blaze_tab_escapes_public_candidate_kind() {
        let telemetry = AuditTelemetry {
            candidates: vec![JankOriginCandidate {
                rank: 1,
                item_id: "a".into(),
                kind: "x\\y\t\n\r\u{8}",
                path: "a.rs".into(),
                gain: 2.0,
                cost: 1,
                recommended_action: "fix".into(),
            }],
            fas_cycle_breakers: 0,
        };
        assert_eq!(
            telemetry.format_blaze_tab().split_once('\n').map(|(_, rows)| rows),
            Some("1\ta\tx\\\\y\\t\\n\\r\\u0008\ta.rs\t2\t1\tfix\n")
        );
    }

    #[test]
    fn ranks_before_resolving_file_conflicts() -> Result<(), String> {
        let a = r#"{"id":"a","path":"./a.rs","combined_score":1}"#;
        let b = r#"{"id":"b","path":"b.rs","combined_score":1}"#;
        let mut audit = Audit {
            origins:format!("[{b},{a}]"),
            chokepoints:r#"[{"targets":[{"id":"c","path":"a.rs"}],"symptoms":["a","b"],"recommendation":"fix\there"}]"#.into(),
            fas_cycle_breakers:"[]".into(),
            findings: Vec::new(),
        };
        let tab = audit.telemetry()?.format_blaze_tab();
        assert!(tab.contains("1\tc\tchokepoint\ta.rs\t2\t1\tfix\\there\n2\ta\t"));
        let raw = audit.to_refine_worklist_json()?;
        let doc = json::parse(&raw)?;
        let items = doc.required("items")?.rows()?;
        assert_eq!(items.len(), 2);
        assert_eq!(items[1].required("item_id")?.label()?, "b");
        audit.origins = format!("[{a},{b}]");
        assert_eq!(audit.to_refine_worklist_json()?, raw);
        audit.origins = a.replace("1}", "1e999}");
        assert!(audit.telemetry().is_err());
        Ok(())
    }
}
