//! Isolated per-tenant in-memory environment variables for `target_os = "exo"`.

pub use super::common::Env;
use crate::collections::BTreeMap;
use crate::ffi::{OsStr, OsString};
use crate::io;
use crate::sync::{Mutex, PoisonError};

static TENANT_ENV: Mutex<BTreeMap<OsString, OsString>> = Mutex::new(BTreeMap::new());

pub fn env() -> Env {
    let map = TENANT_ENV.lock().unwrap_or_else(PoisonError::into_inner);
    let entries = map.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
    Env::new(entries)
}

pub fn getenv(k: &OsStr) -> Option<OsString> {
    let map = TENANT_ENV.lock().unwrap_or_else(PoisonError::into_inner);
    map.get(k).cloned()
}

pub unsafe fn setenv(k: &OsStr, v: &OsStr) -> io::Result<()> {
    let mut map = TENANT_ENV.lock().unwrap_or_else(PoisonError::into_inner);
    map.insert(k.to_os_string(), v.to_os_string());
    Ok(())
}

pub unsafe fn unsetenv(k: &OsStr) -> io::Result<()> {
    let mut map = TENANT_ENV.lock().unwrap_or_else(PoisonError::into_inner);
    map.remove(k);
    Ok(())
}
