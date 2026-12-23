//! Typed names (packages/runtime/std.md, "Names are typed, and authority is stored"): what a
//! capability's methods take in place of a string. Each is checked as it is made by one rule
//! ([`refused`]): 1 to [`NAME_MOST`] bytes, no control byte, no space at either end. A field's
//! type then says which capability the name is for.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(custom_inner_attributes, register_tool)]
#![register_tool(blaze)]

extern crate alloc;

use alloc::{borrow::ToOwned, string::String, sync::Arc};
use core::fmt;

/// The most bytes in a name.
pub const NAME_MOST: usize = 255;

/// Why a name was refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NameWhy {
    Empty,
    /// More than [`NAME_MOST`] bytes.
    TooLong,
    /// A control byte (below 0x20, or 0x7f).
    Control,
    /// A space at its start or its end.
    Padded,
}

impl NameWhy {
    const fn says(self) -> &'static str {
        match self {
            NameWhy::Empty => "is empty",
            NameWhy::TooLong => "is longer than 255 bytes",
            NameWhy::Control => "holds a control byte",
            NameWhy::Padded => "starts or ends with a space",
        }
    }
}

/// What a typed name's `new` refused: which kind of name, the text and why.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub struct NameError {
    /// The kind of name, as its type is called: `KeyName`, `DeviceName`, ...
    pub kind: &'static str,
    pub name: String,
    pub why: NameWhy,
}

impl fmt::Display for NameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} {:?} {}", self.kind, self.name, self.why.says())
    }
}

impl core::error::Error for NameError {}

/// Why `raw` is no name, if it is not: the one rule of every typed name here.
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
pub const fn refused(raw: &str) -> Option<NameWhy> {
    let bytes = raw.as_bytes();
    if bytes.is_empty() {
        return Some(NameWhy::Empty);
    }
    if bytes.len() > NAME_MOST {
        return Some(NameWhy::TooLong);
    }
    if bytes[0] == b' ' || bytes[bytes.len() - 1] == b' ' {
        return Some(NameWhy::Padded);
    }
    let mut at = 0;
    while at < bytes.len() {
        if bytes[at] < 0x20 || bytes[at] == 0x7f {
            return Some(NameWhy::Control);
        }
        at += 1;
    }
    None
}

/// Check before allocating the shared name. Only errors need a separate string.
fn checked_name(kind: &'static str, raw: &str) -> Result<Arc<str>, NameError> {
    if let Some(why) = refused(raw) {
        // alloc: an error's message.
        return Err(NameError { kind, name: raw.to_owned(), why });
    }
    // alloc: once per name, its text.
    Ok(Arc::from(raw))
}

/// A key in the OS keychain or in hardware: what `bstd::keys::Keys` takes.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct KeyName(Arc<str>);

impl KeyName {
    pub fn new(raw: &str) -> Result<Self, NameError> { checked_name("KeyName", raw).map(Self) }
    pub fn as_str(&self) -> &str { &self.0 }
}

impl fmt::Display for KeyName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(self.as_str()) }
}

impl fmt::Debug for KeyName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "KeyName({:?})", self.as_str()) }
}

impl TryFrom<&str> for KeyName {
    type Error = NameError;
    fn try_from(raw: &str) -> Result<Self, NameError> { Self::new(raw) }
}

/// A certificate authority: what `bstd::roots::Roots` is a set of.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Authority(Arc<str>);

impl Authority {
    pub fn new(raw: &str) -> Result<Self, NameError> { checked_name("Authority", raw).map(Self) }
    pub fn as_str(&self) -> &str { &self.0 }
}

impl fmt::Display for Authority {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(self.as_str()) }
}

impl fmt::Debug for Authority {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "Authority({:?})", self.as_str()) }
}

impl TryFrom<&str> for Authority {
    type Error = NameError;
    fn try_from(raw: &str) -> Result<Self, NameError> { Self::new(raw) }
}

/// A time zone, as the zone database names it (`Europe/Paris`).
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ZoneName(Arc<str>);

impl ZoneName {
    pub fn new(raw: &str) -> Result<Self, NameError> { checked_name("ZoneName", raw).map(Self) }
    pub fn as_str(&self) -> &str { &self.0 }
}

impl fmt::Display for ZoneName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(self.as_str()) }
}

impl fmt::Debug for ZoneName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "ZoneName({:?})", self.as_str()) }
}

impl TryFrom<&str> for ZoneName {
    type Error = NameError;
    fn try_from(raw: &str) -> Result<Self, NameError> { Self::new(raw) }
}

/// A language tag (`en-GB`).
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Language(Arc<str>);

impl Language {
    pub fn new(raw: &str) -> Result<Self, NameError> { checked_name("Language", raw).map(Self) }
    pub fn as_str(&self) -> &str { &self.0 }
}

impl fmt::Display for Language {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(self.as_str()) }
}

impl fmt::Debug for Language {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "Language({:?})", self.as_str()) }
}

impl TryFrom<&str> for Language {
    type Error = NameError;
    fn try_from(raw: &str) -> Result<Self, NameError> { Self::new(raw) }
}

/// A user's login name.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct UserName(Arc<str>);

impl UserName {
    pub fn new(raw: &str) -> Result<Self, NameError> { checked_name("UserName", raw).map(Self) }
    pub fn as_str(&self) -> &str { &self.0 }
}

impl fmt::Display for UserName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(self.as_str()) }
}

impl fmt::Debug for UserName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "UserName({:?})", self.as_str()) }
}

impl TryFrom<&str> for UserName {
    type Error = NameError;
    fn try_from(raw: &str) -> Result<Self, NameError> { Self::new(raw) }
}

/// A module of native code: what `bstd::code::Code` loads.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ModuleName(Arc<str>);

impl ModuleName {
    pub fn new(raw: &str) -> Result<Self, NameError> { checked_name("ModuleName", raw).map(Self) }
    pub fn as_str(&self) -> &str { &self.0 }
}

impl fmt::Display for ModuleName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(self.as_str()) }
}

impl fmt::Debug for ModuleName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "ModuleName({:?})", self.as_str()) }
}

impl TryFrom<&str> for ModuleName {
    type Error = NameError;
    fn try_from(raw: &str) -> Result<Self, NameError> { Self::new(raw) }
}

/// An application another one drives: what `bstd::automation::Automation` takes.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct AppName(Arc<str>);

impl AppName {
    pub fn new(raw: &str) -> Result<Self, NameError> { checked_name("AppName", raw).map(Self) }
    pub fn as_str(&self) -> &str { &self.0 }
}

impl fmt::Display for AppName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(self.as_str()) }
}

impl fmt::Debug for AppName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "AppName({:?})", self.as_str()) }
}

impl TryFrom<&str> for AppName {
    type Error = NameError;
    fn try_from(raw: &str) -> Result<Self, NameError> { Self::new(raw) }
}

/// A device: a sound card, a camera, a display, a serial port.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct DeviceName(Arc<str>);

impl DeviceName {
    pub fn new(raw: &str) -> Result<Self, NameError> { checked_name("DeviceName", raw).map(Self) }
    pub fn as_str(&self) -> &str { &self.0 }
}

impl fmt::Display for DeviceName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(self.as_str()) }
}

impl fmt::Debug for DeviceName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "DeviceName({:?})", self.as_str()) }
}

impl TryFrom<&str> for DeviceName {
    type Error = NameError;
    fn try_from(raw: &str) -> Result<Self, NameError> { Self::new(raw) }
}

/// A service a Bluetooth device offers.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ServiceName(Arc<str>);

impl ServiceName {
    pub fn new(raw: &str) -> Result<Self, NameError> { checked_name("ServiceName", raw).map(Self) }
    pub fn as_str(&self) -> &str { &self.0 }
}

impl fmt::Display for ServiceName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(self.as_str()) }
}

impl fmt::Debug for ServiceName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "ServiceName({:?})", self.as_str()) }
}

impl TryFrom<&str> for ServiceName {
    type Error = NameError;
    fn try_from(raw: &str) -> Result<Self, NameError> { Self::new(raw) }
}
