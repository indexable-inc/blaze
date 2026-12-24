#!/bin/sh
# Installs blaze:
#
#   curl -fsSL https://blaze-releases.ix.dev/install.sh | sh
#   curl -fsSL https://blaze-releases.ix.dev/install.sh | sh -s -- --version 0.20261222.2
#
#   --version V    this release and not the latest (or BLAZE_VERSION)
#   --minimal      leave PATH alone (or BLAZE_MINIMAL=1)
#   BLAZE_VERIFY=1 verifies the release manifest with GitHub CLI.
#   Offline: set BLAZE_VERSION, BLAZE_ARCHIVE, BLAZE_SHA256SUMS, BLAZE_BUNDLE
#   and BLAZE_TRUSTED_ROOT. All four files must be local. Verification is mandatory.
#
# It needs curl and tar, resumes interrupted downloads and checks the complete archive before
# unpacking. Everything goes in ~/.blaze. To uninstall, delete that folder.
#
# BLAZE_HOME names another folder. BLAZE_RELEASES names another https:// place laid out like blaze's.

set -eu

# The latest version, then its archives' checksums. compiler/tools/ci/stamp-install.sh fills this in for each release.
pinned=''

say() { printf '%s\n' "$*"; }
fail() {
    printf 'error: %s\n' "$1" >&2
    shift
    for line in "$@"; do printf '  %s\n' "$line" >&2; done
    exit 1
}

# Everything is in a function, so that a script cut short by the network runs nothing.
main() {
    releases=${BLAZE_RELEASES:-https://blaze-releases.ix.dev}
    releases=${releases%/}
    version=${BLAZE_VERSION:-}
    minimal=${BLAZE_MINIMAL:-}
    while [ $# -gt 0 ]; do
        case "$1" in
            --version=*) option=${1%%=*}; value=${1#*=}; shift; set -- "$option" "$value" "$@" ;;
            --version) version=${2:?--version needs a version}; shift 2 ;;
            --minimal) minimal=1; shift ;;
            --help | -h) say "Options: --version V, --minimal"; exit 0 ;;
            --channel | --channel=*) fail "blaze has no channels any more: leave out $1, and this installs the latest release." ;;
            *) fail "unknown option $1" "Options: --version V, --minimal" ;;
        esac
    done
    verify=${BLAZE_VERIFY-0}
    case "$verify" in 0|1) ;; *) fail "BLAZE_VERIFY must be 0 or 1" ;; esac
    offline=${BLAZE_ARCHIVE+x}${BLAZE_SHA256SUMS+x}${BLAZE_BUNDLE+x}${BLAZE_TRUSTED_ROOT+x}
    if [ -n "$offline" ]; then
        [ -n "$version" ] && [ -n "${BLAZE_ARCHIVE:-}" ] && [ -n "${BLAZE_SHA256SUMS:-}" ] ||
            fail "offline installation needs BLAZE_VERSION, BLAZE_ARCHIVE and BLAZE_SHA256SUMS"
        [ -f "${BLAZE_BUNDLE:-}" ] && [ -f "${BLAZE_TRUSTED_ROOT:-}" ] ||
            fail "offline verification needs local BLAZE_BUNDLE and BLAZE_TRUSTED_ROOT files"
        verify=1
    else
        case "$releases" in https://*) ;; *) fail "BLAZE_RELEASES must start with https://" ;; esac
        command -v curl >/dev/null 2>&1 || fail "installing blaze needs curl"
    fi
    command -v tar >/dev/null 2>&1 || fail "installing blaze needs tar"

    pick_target
    home=${BLAZE_HOME:-${HOME:?HOME is not set}/.blaze}
    case "$home" in /*) ;; *) home=$PWD/$home ;; esac
    bin=$home/bin
    mkdir -p "$bin"
    # Beside its destination, so installing is a rename and not a copy.
    tmp=$(mktemp -d "$home/.install.XXXXXXXX")
    trap cleanup EXIT
    trap 'exit 130' HUP INT TERM

    if [ -z "$version" ]; then version=${pinned%%[!0-9.]*}; fi
    if [ -z "$version" ]; then
        version=$(get "$releases/channels/stable") || fail "could not reach $releases" "Is the network up?"
    fi
    version=${version#v}
    case "$version" in
        *[!0-9.]* | "" | .* | *. | *..*) fail "not a blaze version: $version" ;;
    esac

    download
    install_files
    [ -n "$minimal" ] || add_to_path
    rmdir "$tmp/active"
    for old in "$bin"/blaze-[0-9]*; do
        [ "$old" = "$bin/blaze-$version" ] || rm -f "$old" || say "Could not remove $old"
    done
    say "Installed blaze $version in $bin"
    next_steps
}

pick_target() {
    os=$(uname -s)
    arch=$(uname -m)
    # A shell under Rosetta says x86_64 on an Apple silicon Mac.
    if [ "$os" = Darwin ] && [ "$(sysctl -n hw.optional.arm64 2>/dev/null || :)" = 1 ]; then arch=arm64; fi
    case "$os $arch" in
        "Darwin arm64") target=aarch64-apple-darwin ;;
        "Linux aarch64" | "Linux arm64") target=aarch64-unknown-linux-gnu ;;
        "Linux x86_64" | "Linux amd64") target=x86_64-unknown-linux-gnu ;;
        *) fail "blaze has no build for $os on $arch." "It runs on Apple silicon Macs and on Linux." ;;
    esac
    if [ "$os" = Linux ]; then
        glibc=$(getconf GNU_LIBC_VERSION 2>/dev/null) || fail "blaze needs glibc, and this system has none (Alpine?)."
        minor=${glibc##*2.}
        [ "${minor%%.*}" -ge 34 ] || fail "blaze needs glibc 2.34 or newer, and this system has $glibc."
    fi
}

curl_() {
    curl -q --proto '=https' --proto-redir '=https' --tlsv1.2 -fsSL \
        --connect-timeout 10 --speed-limit 1000 --speed-time 15 "$@"
}
get() { curl_ --retry 3 "$1"; }

# Append only the remaining bytes after each interrupted transfer.
fetch_archive() {
    : > "$2" || return 1
    for try in 1 2 3 4 5 6; do
        have=$(($(wc -c < "$2")))
        if curl_ -C "$have" "$1" >> "$2" 2>"$tmp/error"; then return 0; fi
        sleep "$try"
    done
    return 1
}

sha256() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d ' ' -f 1
}

checksum() {
    awk -v name="$asset" '
        $2 == name {
            if (++count != 1 || NF != 2 || length($1) != 64 || $1 !~ /^[0-9a-f]+$/) exit 1
            print $1
        }
    ' "$1"
}

verify_manifest() {
    command -v gh >/dev/null 2>&1 || fail "release verification needs GitHub CLI (gh)"
    if [ -n "$offline" ]; then
        set -- --bundle "$BLAZE_BUNDLE" --custom-trusted-root "$BLAZE_TRUSTED_ROOT"
    fi
    GH_HOST=github.com GH_NO_UPDATE_NOTIFIER=1 GH_NO_EXTENSION_UPDATE_NOTIFIER=1 GH_PROMPT_DISABLED=1 \
        gh attestation verify "$tmp/sums" -R indexable-inc/blaze \
        --signer-workflow indexable-inc/blaze/.github/workflows/release.yaml \
        --source-ref refs/heads/main --deny-self-hosted-runners --hostname github.com "$@" ||
        fail "could not verify the release attestation for $version"
}

download() {
    folder=blaze-v$version-$target
    asset=$folder.tar.gz
    base=$releases/v$version
    if [ -n "$offline" ]; then
        [ -f "$BLAZE_SHA256SUMS" ] || fail "missing offline checksums: $BLAZE_SHA256SUMS"
        [ -f "$BLAZE_ARCHIVE" ] || fail "missing offline archive: $BLAZE_ARCHIVE"
        cat < "$BLAZE_SHA256SUMS" > "$tmp/sums"
    elif [ "$verify" = 0 ] && [ "$version" = "${pinned%%[!0-9.]*}" ]; then
        printf '%s\n' "$pinned" > "$tmp/sums"
    else
        get "$base/SHA256SUMS" > "$tmp/sums" 2>"$tmp/error" ||
            fail "there is no blaze release $version, or the network failed." "$(cat "$tmp/error")"
    fi
    [ "$verify" = 0 ] || verify_manifest
    want=$(checksum "$tmp/sums") || fail "invalid or duplicate checksum for $asset"
    [ -n "$want" ] || fail "blaze $version has no build for $target." "https://github.com/indexable-inc/blaze/releases"
    if [ "$verify" = 1 ] && [ "$version" = "${pinned%%[!0-9.]*}" ]; then
        printf '%s\n' "$pinned" > "$tmp/pinned"
        pin=$(checksum "$tmp/pinned") || fail "invalid pin for $asset"
        [ "$want" = "$pin" ] || fail "signed checksum differs from the installer pin for $asset"
    fi
    if [ -n "$offline" ]; then
        # Verify and unpack the same private copy.
        cat < "$BLAZE_ARCHIVE" > "$tmp/archive"
    else
        say "Downloading blaze $version for $target"
        fetch_archive "$base/$asset" "$tmp/archive" ||
            fail "the download stopped. Run this again to retry." "$(cat "$tmp/error")"
    fi
    got=$(sha256 "$tmp/archive")
    [ "$got" = "$want" ] || fail "the download does not match the release's checksum, so nothing was installed." \
        "$asset is $got" "SHA256SUMS says $want"
    tar -tzf "$tmp/archive" > "$tmp/list" || fail "could not list $asset"
    awk -v root="$folder" '
        $0 != root && index($0, root "/") != 1 { exit 1 }
        END { if (!NR) exit 1 }
    ' "$tmp/list" || fail "expected archive root $folder"
    mkdir "$tmp/files"
    # -o: as root, do not give the files the archive's owner.
    tar -x -o -z -f "$tmp/archive" -C "$tmp/files" 2>"$tmp/tar" ||
        fail "could not unpack $asset" "$(cat "$tmp/tar")"
}

cleanup() {
    trap '' HUP INT TERM
    if [ -d "$tmp/active" ]; then
        for file in "$tmp/new"/*; do
            [ -f "$file" ] || continue
            rm -f "$bin/${file##*/}" || fail "could not roll back installation; backups remain in $tmp"
        done
        for file in "$tmp/old"/*; do
            [ -f "$file" ] || [ -L "$file" ] || continue
            mv -f "$file" "$bin/${file##*/}" || fail "could not restore $file; backups remain in $tmp"
        done
    fi
    rm -rf "$tmp"
}

# Keep the old pathname live until its replacement is ready.
replace() {
    dest=$bin/$2
    [ ! -d "$dest" ] || fail "cannot replace directory $dest"
    if [ -e "$dest" ] || [ -L "$dest" ]; then
        cp -RPp "$dest" "$tmp/saved"
        mv "$tmp/saved" "$tmp/old/$2"
    else
        : > "$tmp/new/$2"
    fi
    mv -f "$1" "$dest"
}

install_files() {
    from=$tmp/files/$folder
    [ -d "$from" ] && [ ! -L "$from" ] && [ -f "$from/blaze" ] && [ -x "$from/blaze" ] ||
        fail "$asset has no blaze in it."
    # The program's file carries its version, so Activity Monitor, ps and crash reports show it.
    # A running blaze keeps its old file open until it exits.
    # Early releases already used the versioned name inside the archive.
    program=$from/blaze
    if [ -L "$program" ]; then
        [ "$(readlink "$program")" = "blaze-$version" ] || fail "$asset has an unexpected executable link"
        program=$from/blaze-$version
        [ -x "$program" ] && [ ! -L "$program" ] || fail "$asset has no versioned program."
    fi
    reported=$("$program" --version 2>"$tmp/error") ||
        fail "$asset does not run on this machine." "$(cat "$tmp/error")"
    case "$reported" in
        "blaze $version" | "blaze $version "*) ;;
        *) fail "expected blaze $version in $asset, got $reported" ;;
    esac
    ln -s "blaze-$version" "$tmp/link"
    mkdir "$tmp/old" "$tmp/new" "$tmp/active"
    # Historical content-addressed data is additive. Only bin entries are replaced.
    for entry in "$from"/*; do
        [ "$entry" != "$program" ] && [ "$entry" != "$from/blaze" ] || continue
        case "${entry##*/}" in blaze-[0-9]*) fail "unexpected versioned program in $asset" ;; esac
        [ ! -L "$entry" ] || fail "unexpected link in $asset"
        if [ -f "$entry" ]; then
            replace "$entry" "${entry##*/}"
        elif [ "$entry" = "$from/toolchain" ] && [ -d "$entry" ]; then
            into=$home/toolchain
            mkdir -p "$into"
            for file in "$entry"/*; do
                [ -e "$into/${file##*/}" ] || mv "$file" "$into/"
            done
        else
            fail "unexpected entry in $asset: ${entry##*/}"
        fi
    done
    replace "$program" "blaze-$version"
    replace "$tmp/link" blaze
}

# One line in the login shell's own startup file, added once.
add_to_path() {
    case ":${PATH:-}:" in *":$bin:"*) return 0 ;; esac
    shown=$bin
    case "$bin" in "$HOME"/*) shown="\$HOME/${bin#"$HOME"/}" ;; esac
    case "$bin" in *[!a-zA-Z0-9_./+@-]*) return 0 ;; esac
    line="export PATH=\"$shown:\$PATH\""
    config=${XDG_CONFIG_HOME:-$HOME/.config}
    case "${SHELL##*/}" in
        zsh) file=${ZDOTDIR:-$HOME}/.zshrc ;;
        bash) if [ "$os" = Darwin ]; then file=$HOME/.bash_profile; else file=$HOME/.bashrc; fi ;;
        fish) file=$config/fish/conf.d/blaze.fish; line="fish_add_path \"$shown\"" ;;
        nu)
            if [ "$os" = Darwin ] && [ -z "${XDG_CONFIG_HOME:-}" ]; then config="$HOME/Library/Application Support"; fi
            file=$config/nushell/autoload/blaze.nu
            line="\$env.PATH = (\$env.PATH | prepend \"$bin\")"
            ;;
        *) return 0 ;;
    esac
    mkdir -p "${file%/*}"
    if ! grep -qsF "$line" "$file"; then printf '\n# blaze\n%s\n' "$line" >> "$file"; fi
    say "Added blaze to your PATH in $file"
}

next_steps() {
    if [ "$os" = Darwin ]; then
        xcode-select -p >/dev/null 2>&1 || say "blaze links with Apple's command line tools. Install them: xcode-select --install"
    elif ! command -v cc >/dev/null 2>&1; then
        say "blaze links with your C compiler, and there is none. Install gcc (Debian, Ubuntu: gcc libc6-dev)."
    fi
    case ":${PATH:-}:" in
        *":$bin:"*) say "In a Rust project: blaze run" ;;
        *) say "In a Rust project: $bin/blaze run  (in a new terminal: blaze run)" ;;
    esac
}

main "$@"
