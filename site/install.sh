#!/bin/sh
# Installs blaze:
#
#   curl -fsSL https://ix.dev/blaze | sh
#   curl -fsSL https://ix.dev/blaze | sh -s -- --channel canary
#
#   --version V    this release, such as 0.20261202.0 (or BLAZE_VERSION)
#   --channel C    stable (the default) or canary, the newest release (or BLAZE_CHANNEL)
#   --minimal      only the programs: no PATH line, completions or manual (or BLAZE_MINIMAL=1)
#
# It needs curl and tar, asks nothing, and replaces an older blaze. The archive is unpacked while
# it downloads, a stalled download resumes where it stopped, and nothing is installed until the
# bytes match the release's checksum. Everything goes in ~/.blaze; to uninstall, delete that folder.
#
# BLAZE_HOME names another folder. BLAZE_RELEASES names another https:// place laid out like blaze's.

set -eu

# The stable version, then its archives' checksums. ci/stamp-install.sh fills this in when stable moves.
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
    channel=${BLAZE_CHANNEL:-stable}
    minimal=${BLAZE_MINIMAL:-}
    while [ $# -gt 0 ]; do
        case "$1" in
            --version=* | --channel=*) option=${1%%=*}; value=${1#*=}; shift; set -- "$option" "$value" "$@" ;;
            --version) version=${2:?--version needs a version}; shift 2 ;;
            --channel) channel=${2:?--channel needs stable or canary}; shift 2 ;;
            --minimal) minimal=1; shift ;;
            --help | -h) say "Options: --version V, --channel stable|canary, --minimal"; exit 0 ;;
            *) fail "unknown option $1" "Options: --version V, --channel stable|canary, --minimal" ;;
        esac
    done
    case "$version" in stable | canary) channel=$version; version= ;; esac
    case "$channel" in stable | canary) ;; *) fail "unknown channel $channel" "The channels are stable and canary." ;; esac
    case "$releases" in https://*) ;; *) fail "BLAZE_RELEASES must start with https://" ;; esac
    for tool in curl tar; do
        command -v "$tool" >/dev/null 2>&1 || fail "installing blaze needs $tool"
    done

    pick_target
    home=${BLAZE_HOME:-${HOME:?HOME is not set}/.blaze}
    case "$home" in /*) ;; *) home=$PWD/$home ;; esac
    bin=$home/bin
    mkdir -p "$bin"
    # Beside its destination, so installing is a rename and not a copy.
    tmp=$(mktemp -d "$home/.install.XXXXXXXX")
    trap 'rm -rf "$tmp"' EXIT
    trap 'exit 130' HUP INT TERM

    if [ -z "$version" ] && [ "$channel" = stable ]; then version=${pinned%%[!0-9.]*}; fi
    if [ -z "$version" ]; then
        version=$(get "$releases/channels/$channel") || fail "could not reach $releases" "Is the network up?"
    fi
    version=${version#v}
    case "$version" in
        *[!0-9.]* | "" | .* | *.) fail "not a blaze version: $version" ;;
    esac

    download
    install_files
    say "Installed blaze $version in $bin"
    [ -n "$minimal" ] || finish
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

# Writes a file to stdout as it arrives, and keeps it, going on from the last byte after a failure.
stream() {
    : > "$2"
    for try in 1 2 3 4 5 6; do
        rm -f "$tmp/whole"
        have=$(($(wc -c < "$2")))
        { curl_ -C "$have" "$1" 2>"$tmp/error" && : > "$tmp/whole"; } | tee -a "$2"
        if [ -f "$tmp/whole" ]; then return 0; fi
        sleep "$try"
    done
    return 1
}

sha256() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d ' ' -f 1
}

download() {
    # macOS's tar reads xz itself; elsewhere tar runs the xz program.
    if [ "$os" = Darwin ] || command -v xz >/dev/null 2>&1; then kind=xz flag=-J; else kind=gz flag=-z; fi
    asset=blaze-v$version-$target.tar.$kind
    base=$releases/v$version
    say "Downloading blaze $version for $target"
    if [ "$version" = "${pinned%%[!0-9.]*}" ]; then
        printf '%s\n' "$pinned" > "$tmp/sums"
    else
        get "$base/SHA256SUMS" > "$tmp/sums" 2>"$tmp/error" ||
            fail "there is no blaze release $version, or the network failed." "$(cat "$tmp/error")"
    fi
    want=$(awk -v name="$asset" '$2 == name { print $1 }' "$tmp/sums")
    [ -n "$want" ] || fail "blaze $version has no build for $target." "https://github.com/indexable-inc/blaze/releases"

    mkdir "$tmp/files"
    # -o: as root, do not give the files the archive's owner.
    # cat: tar stops reading at the archive's end marker, and the rest still belongs to the checksum.
    stream "$base/$asset" "$tmp/archive" | {
        if tar -x -o $flag -f - -C "$tmp/files" 2>"$tmp/tar"; then : > "$tmp/unpacked"; fi
        cat > /dev/null
    }
    [ -f "$tmp/whole" ] || fail "the download stopped. Run this again to retry." "$(cat "$tmp/error")"
    got=$(sha256 "$tmp/archive")
    [ "$got" = "$want" ] || fail "the download does not match the release's checksum, so nothing was installed." \
        "$asset is $got" "SHA256SUMS says $want"
    [ -f "$tmp/unpacked" ] || fail "could not unpack $asset" "$(cat "$tmp/tar")"
}

install_files() {
    set -- "$tmp/files"/*/
    from=${1%/}
    [ -x "$from/blaze" ] || fail "$asset has no blaze in it."
    # The program's file carries its version, so Activity Monitor, ps and crash reports show it.
    # A running blaze keeps its old file open until it exits.
    mv -f "$from/blaze" "$bin/blaze-$version"
    ln -s "blaze-$version" "$tmp/link"
    mv -f "$tmp/link" "$bin/blaze"
    for old in "$bin"/blaze-[0-9]*; do
        [ "$old" = "$bin/blaze-$version" ] || rm -f "$old"
    done
    # Compiler inputs, named by their contents, so one that is there already is the same.
    if [ -d "$from/toolchain" ]; then
        mkdir -p "$home/toolchain"
        for file in "$from/toolchain"/*; do
            [ -e "$home/toolchain/${file##*/}" ] || mv "$file" "$home/toolchain/"
        done
    fi
    for file in "$from"/*; do
        [ ! -f "$file" ] || mv -f "$file" "$bin/"
    done
    "$bin/blaze" --version > "$tmp/version" 2>"$tmp/error" ||
        fail "blaze is installed, but does not run on this machine." "$(cat "$tmp/error")"
    if [ "$channel" = canary ] && ! grep -qs '^\[update\]' "$home/config.toml"; then
        printf '\n[update]\nchannel = "canary"\n' >> "$home/config.toml"
    fi
}

finish() {
    "$bin/blaze" completions --install >/dev/null 2>&1 || say "note: shell completions were not installed"
    "$bin/blaze" man --install >/dev/null 2>&1 || say "note: manual pages were not installed"
    case ":${PATH:-}:" in *":$bin:"*) ;; *) add_to_path ;; esac
}

# One line in the login shell's own startup file, added once.
add_to_path() {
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
