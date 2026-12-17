//! Consolidated closures, async/futures, coroutines, `dyn`, and fn-pointer integration tests.

#[path = "../support/assertions.rs"]
mod assertions;
use assertions::{must_err, must_ok, must_some};

mod front2_async_callables;
mod front2_await_output;
mod front2_await_unrelated;
mod front2_boxed_futures;
mod front2_cast_dyn;
mod front2_closure_dyn;
mod front2_closure_fn_ptr;
mod front2_closure_fn_ptr_sites;
mod front2_closure_holds_future;
mod front2_closure_linear;
mod front2_closure_object_let;
mod front2_closure_sigs;
mod front2_closure_supertrait_sig;
mod front2_ctor_fn;
mod front2_dyn;
mod front2_dyn_fn_words;
mod front2_eb2_async_test_body;
mod front2_eb6_auto_closures;
mod front2_fn_ptr_param_names;
mod front2_foreign_closure;
mod front2_futures_transitive;
mod front2_l5_closures;
mod front2_project_foreign_closure;
mod front2_variadic_fn_ptr;
mod front2_vtable_slots;
mod front2_w2_impl_future_signature;
mod front2_w4_calls;
mod front2_w5_async;
mod front2_w6_hidden_types;
mod front2_w7_capture_witnesses;
mod front2_w7_coroutine_records;
