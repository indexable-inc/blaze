//! A CellRef: another cell of this chat, shown on a card (den's link.rs `cell_card` and `embedded`). The kernel resolves
//! the cell's `task` to its tool call (`call`); the card's head is the cell's name (its `title`, else "cell <task>") and a
//! badge while it runs or once it failed, and under it the view that cell draws, live (its events go to that cell, not
//! this one), else what it printed as code, [`CELL_LINES`] lines of it. Only this chat's cells are found (the cells are
//! its transcript's `details`, by call). A cell shown inside a cell shows only what that one made itself: a CellRef in an
//! embedded view is a note, so a cell that shows itself never recurses.
use super::*;

/// The most lines of a cell's printed output a card shows (den's CELL_LINES).
const CELL_LINES: usize = 30;

/// What a card shows under its head.
enum Body<'d> {
    /// The cell's view (its roots: one element, or a list of them), and the cell their events name.
    View(&'d Value, &'d str),
    /// Its printed output, as code.
    Printed(String),
    /// A quiet line saying why there is nothing more.
    Note(&'static str),
}

/// Draw CellRef `node` on `v` (an `hn.GenCellRef`): its `head` and `body` parts, both filled by [`children`].
pub(super) fn element(v: View<'_>, node: &Value, depth: usize, b: &mut Budget<'_, '_>) {
    let a = b.fx.shared();
    let task = match prop(node, "task") {
        Value::Text(s) => s.as_str().to_owned(),
        Value::Int(n) => n.to_string(),
        Value::Float(f) => format!("{f:?}"),
        Value::Null | Value::Bool(_) | Value::Bytes(_) | Value::List(_) | Value::Map(_) => String::new(),
    };
    let title = match words(node, "title") {
        t if !t.is_empty() => t,
        _ if !task.is_empty() => format!("cell {task}"),
        _ => "cell".to_owned(),
    };
    let cells = b.cells;
    let call = prop(node, "call").as_str().filter(|c| !c.is_empty());
    let found = call.and_then(|c| cells.and_then(|all| all.get(c)));
    let body = match (call, found) {
        _ if b.nested => Body::Note("a cell shown inside a cell shows only what that one made itself"),
        (None, _) => Body::Note("this cell is not one of this session\u{2019}s"),
        (Some(_), None) => Body::Note("this cell is not in the transcript yet"),
        (Some(_), Some(d)) => body_of(d),
    };
    let badge = match found.map(|d| d.status.as_str()) {
        Some("running") => Some(("running", "accent")),
        Some("error") => Some(("failed", "error")),
        Some(_) | None => None,
    };
    let mut head = vec![blaze_data::value!(in a; {"type": "Text", "props": {"text": title, "tone": "muted"}, "children": []})];
    if let Some((text, tone)) = badge {
        head.push(blaze_data::value!(in a; {"type": "Badge", "props": {"text": text, "tone": tone}, "children": []}));
    }
    view::for_each_of(v, [("head", "hn.GenCellRefHead"), ("body", "hn.GenCellRefBody")].map(|(k, p)| (k, p, k)), |part, k, _| {
        if k == "head" {
            children(part, &head.iter().collect::<Vec<_>>(), depth + 1, b);
            return;
        }
        match &body {
            Body::View(ui, cell) => {
                let roots: Vec<&Value> = match *ui {
                    Value::List(list) => list.iter().filter(|r| r.as_map().is_some()).collect(),
                    r => vec![r],
                };
                // The cell's own view, its controls sending to that cell, inside this card's caps.
                let mut inner = Budget {
                    left: b.left,
                    cut: false,
                    measure: &mut *b.measure,
                    fx: b.fx,
                    cell: *cell,
                    cells: b.cells,
                    nested: true,
                    live: b.live.as_deref_mut(),
                    within: Within::Flow,
                    next: Within::Flow,
                    pane: b.pane,
                    now: b.now,
                    playing: b.playing,
                    // Its ids are its own cell's: an '@id' in it names what that cell drew, resolved here.
                    ids: std::collections::BTreeMap::new(),
                    shaders: Vec::new(),
                };
                children(part, &roots, depth + 1, &mut inner);
                super::surface::resolve(&mut inner);
                let (left, cut) = (inner.left, inner.cut);
                b.left = left;
                b.cut |= cut;
            }
            Body::Printed(text) => {
                let code = blaze_data::value!(in a; {"type": "Code", "props": {"text": text}, "children": []});
                children(part, &[&code], depth + 1, b);
            }
            Body::Note(says) => {
                let note = blaze_data::value!(in a; {"type": "Text", "props": {"text": says, "tone": "muted"}, "children": []});
                children(part, &[&note], depth + 1, b);
            }
        }
    });
}

/// What cell `d` shows on a card: its view while it draws one, else what it printed (its logs, else its value's words),
/// else a note that it is still running or made nothing.
fn body_of(d: &wire::Detail) -> Body<'_> {
    let draws = match &*d.ui {
        Value::List(a) => a.iter().any(|r| r.as_map().is_some()),
        r => r.as_map().is_some(),
    };
    if draws {
        return Body::View(&d.ui, &d.cell);
    }
    let v = &d.value;
    let field = |k: &str| v.get(k).and_then(Value::as_str).unwrap_or("");
    let printed = if d.logs.trim().is_empty() {
        match field("t") {
            "text" => field("v").to_owned(),
            "scalar" => super::super::cell_text(v.get("v").unwrap_or(&Value::Null)),
            "error" => Some(field("stack")).filter(|s| !s.is_empty()).unwrap_or_else(|| field("message")).to_owned(),
            _ => String::new(),
        }
    } else {
        d.logs.as_str().to_owned()
    };
    if printed.trim().is_empty() {
        return Body::Note(if d.status == "running" { "running\u{2026}" } else { "no output" });
    }
    Body::Printed(super::super::head_lines(&printed, CELL_LINES))
}
