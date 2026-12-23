//! Shared representation of configuration enums. Only unit variants are
//! accepted as inputs. All variants can be displayed and described.

use core::fmt;

use blaze_data::Value;
use blaze_own::Alloc;
use blaze_toml::Item;

use super::config_type::{ConfigType, NoTomlForm, OptionRefusal, Refusal, toml_text};

pub(super) trait ConfigEnum: Copy + fmt::Display + 'static {
    const INPUTS: &'static [Self];
    const HINT: &'static str;

    fn spelling(self) -> &'static str;

    fn stable(self) -> bool {
        true
    }

    fn parse(text: &str) -> Option<Self> {
        Self::INPUTS.iter().copied().find(|value| value.spelling().eq_ignore_ascii_case(text))
    }
}

impl<T: ConfigEnum> ConfigType for T {
    fn doc_hint() -> String {
        T::HINT.to_owned()
    }

    fn stable_variant(&self) -> bool {
        self.stable()
    }

    fn from_toml(item: Item<'_, '_, '_>) -> Result<Self, OptionRefusal> {
        let Some(text) = item.as_str() else {
            return Err(OptionRefusal::expected(item, "a string"));
        };
        Self::parse(text).ok_or_else(|| OptionRefusal::new(item, Refusal::UnknownVariant {
            found: text.to_owned(),
            allowed: Self::INPUTS.iter().copied().map(Self::spelling).collect(),
        }))
    }

    fn to_toml<'a>(&self, alloc: Alloc<'a>) -> Result<Value<Alloc<'a>>, NoTomlForm> {
        Ok(toml_text(self.spelling(), alloc))
    }
}
