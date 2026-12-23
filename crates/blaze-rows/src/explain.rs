//! Render only on demand. Capture numbers stand for values owned by the closure.
use crate::code::{Code, Kind, NONE};

pub fn expression(code: &Code, id: usize) -> String {
    let mut out = String::new();
    show(code, id, false, &mut out);
    out
}

fn operator(tag: &str) -> Option<&'static str> {
    Some(match tag {
        "eq" | "core::cmp::PartialEq::eq" => " == ",
        "ne" | "core::cmp::PartialEq::ne" => " != ",
        "gt" | "core::cmp::PartialOrd::gt" => " > ",
        "lt" | "core::cmp::PartialOrd::lt" => " < ",
        "ge" | "core::cmp::PartialOrd::ge" => " >= ",
        "le" | "core::cmp::PartialOrd::le" => " <= ",
        "add" | "core::ops::arith::Add::add" => " + ",
        "sub" | "core::ops::arith::Sub::sub" => " - ",
        "mul" | "core::ops::arith::Mul::mul" => " * ",
        "div" | "core::ops::arith::Div::div" => " / ",
        "rem" | "core::ops::arith::Rem::rem" => " % ",
        "and" => " && ",
        "or" => " || ",
        "bitand" => " & ",
        "bitor" => " | ",
        "bitxor" => " ^ ",
        "shl" => " << ",
        "shr" => " >> ",
        _ => return None,
    })
}

fn show(code: &Code, id: usize, nested: bool, out: &mut String) {
    let n = code.node(id);
    let mut child = n.first;
    let tag = match n.kind {
        Kind::Arg(i) => {
            out.push_str("row");
            if i != 0 {
                out.push_str(&i.to_string());
            }
            return;
        }
        Kind::Field(name, _) => {
            if !matches!(code.node(child).kind, Kind::Arg(0)) {
                show(code, child, true, out);
                out.push('.');
            }
            out.push_str(name);
            return;
        }
        Kind::Deref => return show(code, child, nested, out),
        Kind::Call("core::ops::deref::Deref::deref") => return show(code, child, nested, out),
        Kind::Opaque(why) => {
            out.push_str("opaque(");
            out.push_str(why);
            out.push(')');
            return;
        }
        Kind::Word(index) => {
            out.push_str("word ");
            out.push_str(&index.to_string());
            ""
        }
        Kind::Call(path) => path,
        Kind::And | Kind::Neg | Kind::Other => n.tag,
    };
    let primitive = !matches!(n.kind, Kind::Call(_));
    if let Some(op) = operator(tag).filter(|_| primitive || tag.starts_with("core::")) {
        if nested {
            out.push('(');
        }
        show(code, child, true, out);
        out.push_str(op);
        show(code, code.node(child).next, true, out);
        if nested {
            out.push(')');
        }
        return;
    }
    if (primitive && matches!(tag, "neg" | "not"))
        || matches!(tag, "core::ops::arith::Neg::neg" | "core::ops::Neg::neg")
    {
        out.push(if tag == "not" { '!' } else { '-' });
        return show(code, child, true, out);
    }
    if matches!(n.kind, Kind::Other) && child == NONE {
        let body = &code.text[n.start + tag.len() + 2..n.end - 1];
        if tag == "capture" || tag == "char" {
            out.push_str(tag);
            out.push(' ');
        }
        if tag == "str" {
            out.push_str(body);
        } else if let Some(value) = body.split(' ').next() {
            out.push_str(value.trim_matches('"'));
        }
        return;
    }
    if tag.starts_with("core::str::<impl str>::") && child != NONE {
        show(code, child, true, out);
        out.push('.');
        child = code.node(child).next;
    }
    if let Some(name) = tag.rsplit("::").next() {
        out.push_str(name);
    }
    out.push('(');
    while child != NONE {
        show(code, child, false, out);
        child = code.node(child).next;
        if child != NONE {
            out.push_str(", ");
        }
    }
    out.push(')');
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::code::parse;

    #[test]
    fn calls_hide_indices_and_leave_escaped_text_on_one_line() {
        let code = parse(r#"(code 2 1 (and (call 0 "app::is_new" (io) (field (arg 0) "path" 1)) (call 1 "core::str::<impl str>::ends_with" () (deref (field (arg 0) "name" 0)) (str "a b\n"))))"#);
        assert_eq!(expression(&code, code.root), r#"is_new(path) && name.ends_with("a b\n")"#);
    }
}
