use crate::{Ask, Describe, Sample};
use crate::describe::entries;

impl<T: Describe + ?Sized, A: core::alloc::Allocator> Describe for blaze_own::Rc<T, A> {
    fn describe(self, ask: Ask) -> Sample { (*self).describe(ask) }
}

impl<T: Describe + ?Sized, A: core::alloc::Allocator> Describe for blaze_own::Box<T, A> {
    fn describe(self, ask: Ask) -> Sample { (*self).describe(ask) }
}

impl<T: Describe, A: core::alloc::Allocator> Describe for blaze_own::Vec<T, A> {
    fn describe(self, ask: Ask) -> Sample { self.as_slice().describe(ask) }
}

impl<A: core::alloc::Allocator> Describe for blaze_own::String<A> {
    fn describe(self, ask: Ask) -> Sample { self.as_str().describe(ask) }
}

impl<K: Describe, V: Describe, A: core::alloc::Allocator> Describe for blaze_own::BTreeMap<K, V, A> {
    fn describe(self, ask: Ask) -> Sample {
        entries(ask, core::any::type_name::<Self>(), self.len(), self.iter())
    }
}

impl<K: Describe, V: Describe, S, A: core::alloc::Allocator> Describe for blaze_hash::Map<K, V, S, A> {
    fn describe(self, ask: Ask) -> Sample {
        entries(ask, core::any::type_name::<Self>(), self.len(), self.iter())
    }
}

impl<T: Describe> Describe for blaze_own::cap::Rc<T> {
    fn describe(self, ask: Ask) -> Sample { (*self).describe(ask) }
}

impl<T: Describe> Describe for blaze_own::cap::Box<T> {
    fn describe(self, ask: Ask) -> Sample { (*self).describe(ask) }
}

impl<T: Describe> Describe for blaze_own::cap::Vec<T> {
    fn describe(self, ask: Ask) -> Sample { self.as_slice().describe(ask) }
}

impl Describe for blaze_own::cap::String {
    fn describe(self, ask: Ask) -> Sample { self.as_str().describe(ask) }
}

impl<K: Describe, V: Describe> Describe for blaze_own::cap::BTreeMap<K, V> {
    fn describe(self, ask: Ask) -> Sample {
        entries(ask, core::any::type_name::<Self>(), self.len(), self.iter())
    }
}

impl<K: Describe, V: Describe, S> Describe for blaze_hash::cap::Map<K, V, S> {
    fn describe(self, ask: Ask) -> Sample {
        entries(ask, core::any::type_name::<Self>(), self.len(), self.iter())
    }
}
