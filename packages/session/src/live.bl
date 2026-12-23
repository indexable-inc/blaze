//! Dependency-free root embedded in the live compiler. The host owns framing.
#![feature(specialization, type_info, blaze_comptime, sized_hierarchy, allocator_api)]
extern crate alloc;

macro_rules! wire_types {
    ($($item:item)*) => { $($item)* };
}
mod sample;
pub use sample::*;
mod describe;
pub use describe::sample_list;

use std::fmt::{Result, Write};

fn quote(mut out: impl Write, text: &str) -> Result {
    out.write_char('"')?;
    for c in text.chars() {
        match c {
            '"' => out.write_str("\\\"")?,
            '\\' => out.write_str("\\\\")?,
            '\0'..='\x1f' => write!(out, "\\u{:04x}", c as u32)?,
            _ => out.write_char(c)?,
        }
    }
    out.write_char('"')
}

impl Sample {
    pub fn report(self, mut out: impl Write) -> Result {
        match &self {
            Sample::Unit => out.write_str("\"Unit\""),
            Sample::InvalidStep => out.write_str("\"InvalidStep\""),
            Sample::Bool(b) => write!(out, "{{\"Bool\":{}}}", b),
            Sample::Number(n) => {
                out.write_str("{\"Number\":")?;
                quote(mut out, n)?;
                out.write_str("}")
            }
            Sample::Text { start, len } => {
                write!(out, "{{\"Text\":{{\"len\":{},\"start\":", len)?;
                quote(mut out, start)?;
                out.write_str("}}")
            }
            Sample::Bytes { start, len } => {
                write!(out, "{{\"Bytes\":{{\"len\":{},\"start\":[", len)?;
                for (i, byte) in start.iter().enumerate() {
                    if i != 0 { out.write_char(',')?; }
                    write!(out, "{}", byte)?;
                }
                out.write_str("]}}")
            }
            Sample::List { items, len } => {
                out.write_str("{\"List\":{\"items\":[")?;
                for (i, item) in items.iter().enumerate() {
                    if i != 0 { out.write_char(',')?; }
                    item.report(mut out)?;
                }
                out.write_str("],\"len\":")?;
                match len {
                    Some(n) => write!(out, "{}", n)?,
                    None => out.write_str("null")?,
                }
                out.write_str("}}")
            }
            Sample::Record { fields, name, private, variant } => {
                out.write_str("{\"Record\":{\"fields\":[")?;
                for (i, field) in fields.iter().enumerate() {
                    if i != 0 { out.write_char(',')?; }
                    out.write_str("{\"name\":")?;
                    quote(mut out, &field.name)?;
                    out.write_str(",\"value\":")?;
                    field.value.report(mut out)?;
                    out.write_char('}')?;
                }
                out.write_str("],\"name\":")?;
                quote(mut out, name)?;
                write!(out, ",\"private\":{},\"variant\":", private)?;
                match variant {
                    Some(v) => quote(mut out, v)?,
                    None => out.write_str("null")?,
                }
                out.write_str("}}")
            }
            Sample::Opaque { ty } => {
                out.write_str("{\"Opaque\":{\"ty\":")?;
                quote(mut out, ty)?;
                out.write_str("}}")
            }
            Sample::Deeper { ty } => {
                out.write_str("{\"Deeper\":{\"ty\":")?;
                quote(mut out, ty)?;
                out.write_str("}}")
            }
        }
    }
}
