//! `#[config_type]` on enums, as `rustfmt/config_proc_macro/src/item_enum.rs` at rust-lang/rust
//! 12433c307 (MIT or Apache-2.0) generates it, written as `macro_rules!` so no proc-macro crate is
//! needed. A variant takes `#[value = ".."]` (its config text), `#[doc_hint = ".."]` and
//! `#[unstable_variant]` among its doc comments; only unit variants are read from config text.
//! rustfmt's serde `Serialize`/`Deserialize` are not generated: blaze-fmt reads and writes
//! config through `ConfigType::from_toml`/`to_toml` (blaze-toml), and nothing serialized a
//! config enum otherwise.

macro_rules! config_type {
    (
        $(#[$enum_attr:meta])*
        $vis:vis enum $name:ident {
            $(
                $(#[$($vattr:tt)*])*
                $variant:ident $(($($field:ty),* $(,)?))?
            ),* $(,)?
        }
    ) => {
        $(#[$enum_attr])*
        #[derive(Debug, Copy, Clone, Eq, PartialEq)]
        $vis enum $name {
            $($variant $(($($field),*))?),*
        }

        impl $name {
            pub(crate) fn parse_variant(s: &str) -> Option<Self> {
                $(
                    $crate::config::config_type_macro::config_type_if_unit!(
                        [$($($field)*)?]
                        if $crate::config::config_type_macro::config_type_value!(
                            $variant; $([$($vattr)*])*
                        ).eq_ignore_ascii_case(s) {
                            return Some(Self::$variant);
                        }
                    );
                )*
                None
            }
        }

        impl ::core::fmt::Display for $name {
            fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                $(
                    if matches!(self, $name::$variant { .. }) {
                        return f.write_str($crate::config::config_type_macro::config_type_value!(
                            $variant; $([$($vattr)*])*
                        ));
                    }
                )*
                unreachable!()
            }
        }

        impl $crate::config::ConfigType for $name {
            fn doc_hint() -> String {
                let hints: &[String] = &[$({
                    let mut text = String::from(
                        $crate::config::config_type_macro::config_type_doc_hint!(
                            $variant; $([$($vattr)*])*
                        ),
                    );
                    if $crate::config::config_type_macro::config_type_unstable!($([$($vattr)*])*) {
                        text.push_str(" (unstable)");
                    }
                    text
                }),*];
                format!("[{}]", hints.join("|"))
            }

            fn stable_variant(&self) -> bool {
                $(
                    if matches!(self, $name::$variant { .. }) {
                        return !$crate::config::config_type_macro::config_type_unstable!(
                            $([$($vattr)*])*
                        );
                    }
                )*
                unreachable!()
            }

            fn from_toml(
                item: ::blaze_toml::Item<'_, '_, '_>,
            ) -> Result<Self, $crate::config::config_type::OptionRefusal> {
                use $crate::config::config_type::{OptionRefusal, Refusal};
                let Some(s) = item.as_str() else {
                    return Err(OptionRefusal {
                        at: item.span().start,
                        below: String::new(),
                        what: Refusal::Expected { expected: "a string", found: item.kind() },
                    });
                };
                if let Some(variant) = Self::parse_variant(s) {
                    return Ok(variant);
                }
                let mut allowed = Vec::new(); // alloc: the values, for the refusal
                $(
                    $crate::config::config_type_macro::config_type_if_unit!(
                        [$($($field)*)?]
                        allowed.push($crate::config::config_type_macro::config_type_value!(
                            $variant; $([$($vattr)*])*
                        ));
                    );
                )*
                Err(OptionRefusal {
                    at: item.span().start,
                    below: String::new(),
                    what: Refusal::UnknownVariant { found: s.to_owned(), allowed },
                })
            }

            fn to_toml<'a>(
                &self,
                alloc: ::blaze_own::Alloc<'a>,
            ) -> Result<
                ::blaze_data::Value<::blaze_own::Alloc<'a>>,
                $crate::config::config_type::NoTomlForm,
            > {
                Ok($crate::config::config_type::toml_text(&self.to_string(), alloc))
            }
        }

        impl ::core::str::FromStr for $name {
            type Err = &'static str;

            fn from_str(s: &str) -> Result<Self, Self::Err> {
                if let Some(variant) = Self::parse_variant(s) {
                    return Ok(variant);
                }
                let mut variants: Vec<&str> = Vec::new();
                $(
                    $crate::config::config_type_macro::config_type_if_unit!(
                        [$($($field)*)?]
                        variants.push(stringify!($variant));
                    );
                )*
                let message = format!(
                    "Bad variant, expected one of:{}",
                    variants.iter().map(|v| format!(" `{v}`")).collect::<String>()
                );
                Err(Box::leak(message.into_boxed_str()))
            }
        }
    };
}

/// Expands to the body only for a unit variant (no field types between the brackets).
macro_rules! config_type_if_unit {
    ([] $($body:tt)*) => { $($body)* };
    ([$($field:tt)+] $($body:tt)*) => {};
}

macro_rules! config_type_value {
    ($variant:ident;) => { stringify!($variant) };
    ($variant:ident; [value = $value:literal] $($rest:tt)*) => { $value };
    ($variant:ident; [$($other:tt)*] $($rest:tt)*) => {
        $crate::config::config_type_macro::config_type_value!($variant; $($rest)*)
    };
}

macro_rules! config_type_doc_hint {
    ($variant:ident;) => { stringify!($variant) };
    ($variant:ident; [doc_hint = $hint:literal] $($rest:tt)*) => { $hint };
    ($variant:ident; [$($other:tt)*] $($rest:tt)*) => {
        $crate::config::config_type_macro::config_type_doc_hint!($variant; $($rest)*)
    };
}

macro_rules! config_type_unstable {
    () => { false };
    ([unstable_variant] $($rest:tt)*) => { true };
    ([$($other:tt)*] $($rest:tt)*) => {
        $crate::config::config_type_macro::config_type_unstable!($($rest)*)
    };
}

pub(crate) use {
    config_type, config_type_doc_hint, config_type_if_unit, config_type_unstable, config_type_value,
};
