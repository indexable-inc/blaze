//! Bind host sysroot identity to the CLI graph's target.

#[expect(unused_imports, reason = "expose the complete SDK API through the CLI's target-bound module")]
pub(crate) use blaze_cli_source::sdk::{
    ANSWERS, Answers, Ask, AsyncSdk, COMMAND_LINE_TOOLS, Host, Kept, LinuxHostFs, LinuxHostSysroot,
    LinuxSysrootEnv, LinuxSysrootError, MAGIC, Machine, Read, RecordError, ResolvedLinuxHost, SELECT_LINK,
    SHIPPED, SdkFrom, SdkHow, SdkPlant, Stat, Unseen, XCODE_DEFAULT, XcrunEnv, darwin_tree_digest,
    record_name, resolve_darwin_sdk_for_target, resolve_darwin_sdk_on, resolve_linux_host_sysroot,
    resolve_linux_host_sysroot_on, resolve_on, resolve_on_in_home,
};
use bstd::mem::Frame;

pub(crate) fn linux_host_with_id<'f>(
    resolved: Result<Option<LinuxHostSysroot<'f>>, LinuxSysrootError<'f>>,
    alloc: blaze_own::Alloc<'_>,
    frame: &'f Frame,
) -> Result<Option<ResolvedLinuxHost<'f>>, &'f str> {
    blaze_cli_source::sdk::linux_host_with_id(crate::graph::TRIPLE, resolved, alloc, frame)
}

#[cfg(test)]
use blaze_apple_sdk::{Sdk, SdkRefused, XcrunFailed};

/// A command's SDK in a test that runs no native script.
#[cfg(test)]
pub(crate) const NONE_IN_TESTS: Result<Sdk<'static>, SdkRefused<'static>> =
    Err(SdkRefused::Neither { xcrun: XcrunFailed::Failed { why: "a test gives no macOS SDK" } });
