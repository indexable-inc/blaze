//! What an error of planning says about another try.
const std = @import("std");
const Io = std.Io;
const http = std.http;

/// Whether other versions than those at hand can have an answer.
pub fn conflict(err: anyerror) bool {
    return switch (err) {
        error.UnknownFeature, error.VersionConflict, error.LinksConflict, error.ResolutionBudget => true,
        else => false,
    };
}

/// Whether what is not fetched yet is all that stands in the way.
pub fn unfetched(err: anyerror) bool {
    return err == error.MissingIndex or err == error.MissingRegistrySource;
}

/// Whether another try can end without `err`: something is not fetched yet, or the registry or this machine failed.
/// Every other error is about what the project and its crates say, and stays until they change.
pub fn mayPass(err: anyerror) bool {
    return switch (err) {
        // Of a machine as well, but here the files of a crate are like that.
        error.BadPathName,
        error.FileNotFound,
        error.FileTooBig,
        error.IsDir,
        error.NameTooLong,
        error.NotDir,
        error.StreamTooLong,
        error.SymLinkLoop,
        => false,
        error.CrateInstallFailed,
        error.EmptyIndexResponse,
        error.MissingGitHome,
        error.MissingIndex,
        error.MissingRegistrySource,
        error.NotFetched,
        error.RegistryBusy,
        error.RegistryEncoding,
        error.RegistryForbidden,
        error.RegistryHttpStatus,
        error.RegistryResponseTooLarge,
        error.RegistryUnauthorized,
        error.UnexpectedNotModified,
        => true,
        else => inline for (comptime std.meta.fieldNames(Outside)) |name| {
            if (err == @field(anyerror, name)) break true;
        } else false,
    };
}

/// What files, processes and the network raise.
const Outside = Io.Dir.ReadFileAllocError || Io.Dir.WriteFileError || Io.Dir.CreateDirPathError || Io.Dir.RenameError ||
    std.process.RunError || http.Client.RequestError || http.Client.Request.ReceiveHeadError;

test "rust.package an error passes if it is of the machine or the registry, and stays if it is of the crates" {
    const t = std.testing;
    for ([_]anyerror{
        error.OutOfMemory,        error.Canceled,          error.AccessDenied,
        error.NetworkUnreachable, error.UnknownHostName,   error.RegistryBusy,
        error.CrateInstallFailed, error.SystemResources,   error.NoSpaceLeft,
        error.ReadFailed,         error.Unexpected,        error.NotFetched,
        error.Timeout,            error.RegistryForbidden,
    }) |err| try t.expect(mayPass(err));
    for ([_]anyerror{
        error.RegistryNameMissing,    error.InvalidVersion,      error.InvalidRemoteSpec,
        error.PackageCycle,           error.PathVersionMismatch, error.ResolutionBudget,
        error.WeakRequiredDependency, error.GitVersionMismatch,  error.InvalidCharacter,
    }) |err| try t.expect(!mayPass(err));
}
