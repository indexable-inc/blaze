//! heck = "=0.5.0"
use heck::*;
fn main() {
    for s in ["", "camelCase", "XMLHttpRequest", "snake_case_9x", "--a--B__c", "Straße ΧΑΟΣ ΦΙΛΟΣ", "ABC123DEF", "éCole ñandú"] {
        println!("{:?} {:?} {:?} {:?}", s.to_snake_case(), s.to_upper_camel_case(), s.to_lower_camel_case(), s.to_kebab_case());
        println!("{:?} {:?} {:?} {}", s.to_shouty_snake_case(), s.to_title_case(), s.to_train_case(), AsShoutyKebabCase(s));
    }
}
