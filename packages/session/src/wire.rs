//! Compact JSON. Unit variants are strings. A payload is under its variant name.
//! A single unnamed field is bare. Bytes are unsigned integers, even for valid UTF-8.

use blaze_own::Alloc;
use blaze_data::Value;

pub(crate) type Json<'a> = Value<Alloc<'a>>;

#[derive(Debug)]
pub enum WireError {
    Syntax(blaze_json::Error),
    Write(String),
    Expected(&'static str),
    Missing(&'static str),
    UnknownVariant(String),
}

pub trait Wire: Sized {
    fn json<'a>(self, move alloc: Alloc<'a>) -> Json<'a>;
    fn parse(value: &Json<'_>) -> Result<Self, WireError>;
}

/// One line without the transport's newline.
pub fn encode<T: Wire>(value: T, move alloc: Alloc<'_>) -> Result<String, WireError> {
    let tree = value.json(alloc);
    let text = blaze_json::to_string_in(&tree, blaze_json::WriteOptions::COMPACT, alloc)
        .map_err(|e| WireError::Write(e.to_string()))?;
    Ok(text.as_str().to_string())
}

pub fn decode<T: Wire>(line: &[u8], move alloc: Alloc<'_>) -> Result<T, WireError> {
    let tree = blaze_json::read_in(line, blaze_json::Limits::SHIPPED, alloc).map_err(WireError::Syntax)?;
    T::parse(&tree)
}

impl Wire for String {
    fn json<'a>(self, move alloc: Alloc<'a>) -> Json<'a> {
        Value::Text(blaze_own::String::from_str_in(self.as_str(), alloc))
    }
    fn parse(value: &Json<'_>) -> Result<Self, WireError> {
        Ok(value.as_str().ok_or(WireError::Expected("text"))?.to_string())
    }
}

impl Wire for bool {
    fn json<'a>(self, move alloc: Alloc<'a>) -> Json<'a> { Value::Bool(self) }
    fn parse(value: &Json<'_>) -> Result<Self, WireError> {
        value.as_bool().ok_or(WireError::Expected("bool"))
    }
}

macro_rules! unsigned {
    ($($ty:ty),*) => {$(
        impl Wire for $ty {
            fn json<'a>(self, move alloc: Alloc<'a>) -> Json<'a> {
                Value::Int(blaze_data::Int::from_u64(self as u64))
            }
            fn parse(value: &Json<'_>) -> Result<Self, WireError> {
                value.as_u64().and_then(|n| Self::try_from(n).ok())
                    .ok_or(WireError::Expected(stringify!($ty)))
            }
        }
    )*};
}
unsigned!(u8, u32, u64);

impl<T: Wire> Wire for Option<T> {
    fn json<'a>(self, move alloc: Alloc<'a>) -> Json<'a> {
        match self {
            Some(v) => v.json(alloc),
            None => Value::Null,
        }
    }
    fn parse(value: &Json<'_>) -> Result<Self, WireError> {
        if matches!(value, Value::Null) { Ok(None) } else { Ok(Some(T::parse(value)?)) }
    }
}

impl<T: Wire> Wire for Vec<T> {
    fn json<'a>(self, move alloc: Alloc<'a>) -> Json<'a> {
        let mut items = blaze_own::Vec::new_in(alloc);
        for item in self.iter() { items.push(item.json(alloc)); }
        Value::List(items)
    }
    fn parse(value: &Json<'_>) -> Result<Self, WireError> {
        let mut items = Vec::new();
        for item in value.as_list().ok_or(WireError::Expected("array"))? {
            items.push(T::parse(item)?);
        }
        Ok(items)
    }
}

pub(crate) fn field<T: Wire>(value: &Json<'_>, name: &'static str) -> Result<T, WireError> {
    let item = value.get(name).ok_or(WireError::Missing(name))?;
    T::parse(item)
}

pub(crate) fn variant<'v, 'a>(value: &'v Json<'a>) -> Result<(&'v str, Option<&'v Json<'a>>), WireError> {
    if let Some(name) = value.as_str() { return Ok((name, None)); }
    if let Some(map) = value.as_map() {
        if map.len() == 1 {
            if let Some((name, body)) = map.iter().next() { return Ok((name, Some(body))); }
        }
    }
    Err(WireError::Expected("one variant"))
}

pub(crate) fn tagged<'a>(name: &str, move body: Json<'a>, move alloc: Alloc<'a>) -> Json<'a> {
    let mut map = blaze_data::Map::new_in(alloc);
    map.insert(blaze_own::String::from_str_in(name, alloc), move body);
    Value::Map(map)
}

// Reflection can project a payload but cannot initialize its discriminant.
// Expand the declaration once in each direction so every constructor stays typed.
macro_rules! object {
    ($alloc:ident, $($key:ident => $value:expr),*) => {{
        let mut map = blaze_data::Map::new_in($alloc);
        $(map.insert(blaze_own::String::from_str_in(stringify!($key), $alloc),
            crate::Wire::json($value, $alloc));)*
        blaze_data::Value::Map(map)
    }};
}

macro_rules! wire_types {
    ($( $(#[$attr:meta])* pub $kind:ident $name:ident $body:tt )*) => {$(
        $(#[$attr])* pub $kind $name $body
        wire_impl!($kind $name $body);
    )*};
}

macro_rules! wire_impl {
    (struct $name:ident { $($(#[$doc:meta])* pub $key:ident: $ty:ty),* $(,)? }) => {
        impl crate::Wire for $name {
            fn json<'a>(self, move alloc: blaze_own::Alloc<'a>) -> crate::wire::Json<'a> {
                object!(alloc, $($key => &self.$key),*)
            }
            fn parse(value: &crate::wire::Json<'_>) -> Result<Self, crate::WireError> {
                Ok(Self { $($key: crate::wire::field(value, stringify!($key))?),* })
            }
        }
    };
    (enum $name:ident { $($(#[$doc:meta])* $arm:ident $(($inner:ty))? $({$($key:ident: $ty:ty),* $(,)?})?),* $(,)? }) => {
        impl crate::Wire for $name {
            fn json<'a>(self, move alloc: blaze_own::Alloc<'a>) -> crate::wire::Json<'a> {
                match self {
                    $(arm_pattern!($arm $(($inner, payload))? $({$($key),*})?) =>
                        arm_json!(alloc, $arm $(($inner, payload))? $({$($key),*})?),)*
                }
            }
            fn parse(value: &crate::wire::Json<'_>) -> Result<Self, crate::WireError> {
                let (name, body) = crate::wire::variant(value)?;
                match name {
                    $(stringify!($arm) => arm_parse!(body, $arm $(($inner))? $({$($key),*})?),)*
                    _ => Err(crate::WireError::UnknownVariant(name.to_string())),
                }
            }
        }
    };
}

macro_rules! arm_pattern {
    ($arm:ident ($ty:ty, $v:ident)) => { Self::$arm($v) };
    ($arm:ident $({$($key:ident),*})?) => { Self::$arm $({$($key),*})? };
}
macro_rules! arm_json {
    ($a:ident, $arm:ident) => {
        blaze_data::Value::Text(blaze_own::String::from_str_in(stringify!($arm), $a))
    };
    ($a:ident, $arm:ident ($ty:ty, $v:ident)) => {
        crate::wire::tagged(stringify!($arm), crate::Wire::json($v, $a), $a)
    };
    ($a:ident, $arm:ident {$($key:ident),*}) => {
        crate::wire::tagged(stringify!($arm), object!($a, $($key => $key),*), $a)
    };
}
macro_rules! arm_parse {
    ($body:ident, $arm:ident) => {{
        if $body.is_some() { return Err(crate::WireError::Expected("unit variant")); }
        Ok(Self::$arm)
    }};
    ($body:ident, $arm:ident ($ty:ty)) => {
        {
            let item = $body.ok_or(crate::WireError::Expected("payload"))?;
            Ok(Self::$arm(<$ty as crate::Wire>::parse(item)?))
        }
    };
    ($body:ident, $arm:ident {$($key:ident),*}) => {{
        let value = $body.ok_or(crate::WireError::Expected("record"))?;
        Ok(Self::$arm { $($key: crate::wire::field(value, stringify!($key))?),* })
    }};
}
