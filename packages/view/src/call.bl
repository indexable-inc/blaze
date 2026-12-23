// The generated start embeds this module. Resolve both methods at the concrete
// call site so even an error with a private payload gets its failure status.
pub struct Call<T>(pub T);

pub trait Status {
    fn call_status(self) -> u8;
}

impl<T, E> Status for &&Call<Result<T, E>> {
    fn call_status(self) -> u8 {
        match &self.0 {
            Ok(_) => 0,
            Err(_) => 1,
        }
    }
}

impl<T> Status for &Call<T> {
    fn call_status(self) -> u8 { 0 }
}

pub trait Render {
    fn render_call(self);
}

impl<T: core::fmt::Debug> Render for &&Call<T> {
    fn render_call(self) {
        println!("{:?}", self.0);
    }
}

impl<T> Render for &Call<T> {
    fn render_call(self) {
        println!("<{}>", core::any::type_name::<T>());
    }
}

#[macro_export]
macro_rules! show_call {
    ($value:expr) => {{
        use $crate::view::{Render, Status};
        let answer = $crate::view::Call($value);
        (&&answer).render_call();
        (&&answer).call_status()
    }};
}
