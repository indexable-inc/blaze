#!/bin/sh
# Installs blaze, so that `blaze build`, `blaze test` and `blaze run` work, on a machine with or
# without Rust:
#
#   curl -fsSL https://ix.dev/blaze | sh
#   curl -fsSL https://ix.dev/blaze | sh -s -- --channel canary
#   curl -fsSL https://ix.dev/blaze | sh -s -- --version 0.2
#
# It streams the single-file gzipped release binary built for this machine (macOS on Apple silicon,
# Linux on x86-64 or ARM64) from https://blaze-releases.ix.dev directly through `gzip -dc`, checks
# SHA-256 against the release's SHA256SUMS, installs `blaze` atomically into ${BLAZE_HOME:-~/.blaze}/bin,
# and invokes `blaze sysroot fetch` to stream the pre-indexed BZSB01/BZWC01 std/bstd sysroot bundle
# straight into ${BLAZE_HOME:-~/.blaze}/store (using HTTP Range partial-segment pulls when a store
# already exists, zero Zstd/tar/xz, zero loose .rs untar storms). It never asks anything. Running it
# again installs the newest release of the channel over the one there.
#
#   --channel C        stable (the default: releases that passed the heavy tests) or canary (the
#                      newest release, a prerelease until it is promoted); or BLAZE_CHANNEL=C.
#                      docs/release.md says what each is.
#   --version V        install release V (or BLAZE_VERSION=V), whatever the channel
#   --no-toolchain     skip streaming the BZSB01 sysroot bundle during install (BLAZE_NO_TOOLCHAIN=1)
#   --no-completions   do not install shell completions (BLAZE_NO_COMPLETIONS=1)
#   --no-man           do not install manual pages (BLAZE_NO_MAN=1)
#   --verbose          say each step
#   --yes, -y          accepted; nothing is asked anyway
#
# BLAZE_RELEASES=https://... installs from another place laid out as blaze's (what blaze reads
# too: <it>/v<version>/<asset>, <it>/channels/<channel>, <it>/sysroot/<pin>/sysroot-<target>.bzsb01).
# BLAZE_ARCHIVE=file installs that local single-file `.gz` stream or executable `blaze` binary
# instead of downloading one.

set -eu

say() { printf '%s\n' "$*"; }
step() { if [ -n "${VERBOSE:-}" ]; then printf '  %s\n' "$*"; fi; }
# What went wrong in plain words, then the details for whoever wants them.
fail() {
    printf 'error: %s\n' "$1" >&2
    if [ $# -gt 1 ] && [ -n "$2" ]; then printf '%s\n' "$2" | sed 's/^/  /' >&2; fi
    exit 1
}

REPO=indexable-inc/blaze
RELEASES="${BLAZE_RELEASES:-https://blaze-releases.ix.dev}"
RELEASES="${RELEASES%/}"
case "$RELEASES" in
    https://*) ;;
    *) fail "BLAZE_RELEASES is $RELEASES, which is not an https:// address." "A release and its checksums come from there together, so they are fetched over HTTPS only." ;;
esac
VERSION="${BLAZE_VERSION:-}"
CHANNEL="${BLAZE_CHANNEL:-}"
NO_TOOLCHAIN="${BLAZE_NO_TOOLCHAIN:-}"
NO_COMPLETIONS="${BLAZE_NO_COMPLETIONS:-}"
NO_MAN="${BLAZE_NO_MAN:-}"
ARCHIVE="${BLAZE_ARCHIVE:-}"
VERBOSE=""

while [ $# -gt 0 ]; do
    case "$1" in
        --version)
            [ $# -gt 1 ] || fail "--version needs a version, such as --version 0.2"
            VERSION="$2"
            shift 2
            ;;
        --version=*) VERSION="${1#--version=}"; shift ;;
        --channel)
            [ $# -gt 1 ] || fail "--channel needs a channel: stable or canary"
            CHANNEL="$2"
            shift 2
            ;;
        --channel=*) CHANNEL="${1#--channel=}"; shift ;;
        --no-toolchain) NO_TOOLCHAIN=1; shift ;;
        --no-completions) NO_COMPLETIONS=1; shift ;;
        --no-man) NO_MAN=1; shift ;;
        --verbose | -v) VERBOSE=1; shift ;;
        --yes | -y) shift ;;
        --help | -h)
            sed -n '2,/^$/s/^# \{0,1\}//p' "$0" 2>/dev/null || say "See https://ix.dev/blaze"
            exit 0
            ;;
        *) fail "this installer has no option $1" "It takes --channel C, --version V, --no-toolchain, --no-completions, --no-man, --verbose and --yes." ;;
    esac
done

# A workspace pins blaze with a version or a channel's name, and so does --version.
case "$VERSION" in stable | canary) CHANNEL="$VERSION"; VERSION="" ;; esac
case "$CHANNEL" in
    "" | stable) CHANNEL=stable ;;
    canary) ;;
    *) fail "blaze has no channel $CHANNEL." "The channels are stable (the default) and canary." ;;
esac

# ---------------------------------------------------------------------------------------------
# Which build this machine takes

os=$(uname -s)
arch=$(uname -m)
case "$os" in
    Darwin)
        # A shell under Rosetta says x86_64 on an Apple silicon Mac.
        if [ "$arch" = x86_64 ] && [ "$(sysctl -n sysctl.proc_translated 2>/dev/null || true)" = 1 ]; then
            arch=arm64
        fi
        case "$arch" in
            arm64 | aarch64) target=aarch64-apple-darwin; machine="macOS on Apple silicon" ;;
            *) fail "blaze has no build for Intel Macs yet." "It runs on macOS with Apple silicon and on Linux (x86-64, ARM64)." ;;
        esac
        ;;
    Linux)
        case "$arch" in
            x86_64 | amd64) target=x86_64-unknown-linux-gnu; machine="Linux on x86-64" ;;
            aarch64 | arm64) target=aarch64-unknown-linux-gnu; machine="Linux on ARM64" ;;
            *) fail "blaze has no build for Linux on $arch yet." "It runs on Linux on x86-64 and ARM64, and on macOS with Apple silicon." ;;
        esac
        if ldd --version 2>&1 | grep -qi musl; then
            fail "blaze's Linux builds need glibc, and this system uses musl (Alpine?)." \
                "A glibc-based distribution (Debian, Ubuntu, Fedora, ...) or a container of one works."
        fi
        # The newest glibc blaze's Linux builds ask for.
        glibc_floor=34
        glibc=$(getconf GNU_LIBC_VERSION 2>/dev/null | sed -n 's/^glibc //p')
        glibc_major=${glibc%%.*}
        glibc_minor=${glibc#*.}
        glibc_minor=${glibc_minor%%.*}
        case "$glibc_major.$glibc_minor" in
            *[!0-9.]* | .* | *.) ;;
            *)
                if [ "$glibc_major" -lt 2 ] || { [ "$glibc_major" -eq 2 ] && [ "$glibc_minor" -lt "$glibc_floor" ]; }; then
                    fail "blaze's Linux builds need glibc 2.$glibc_floor or newer, and this system has glibc $glibc." \
                        "RHEL 9, Debian 12, Ubuntu 22.04 and newer have it, as does a container of one."
                fi
                ;;
        esac
        ;;
    MINGW* | MSYS* | CYGWIN* | Windows_NT)
        fail "use PowerShell to install blaze on Windows:" \
            "irm https://ix.dev/blaze/install.ps1 | iex
(Windows x86-64 and ARM64 tracking: https://github.com/$REPO/issues/1389 or https://discord.gg/KWnzdyJpZ3)"
        ;;
    *) fail "blaze has no build for $os yet." "It runs on macOS (Apple silicon), Linux (x86-64, ARM64), and Windows (x86-64, ARM64 via install.ps1)." ;;
esac

# ---------------------------------------------------------------------------------------------
# Downloading

if command -v curl >/dev/null 2>&1; then
    fetch() { curl --proto '=https' --tlsv1.2 -fsSL --retry 3 -o "$2" "$1"; }
    stream_url() { curl --proto '=https' --tlsv1.2 -fsSL --retry 3 "$1"; }
elif command -v wget >/dev/null 2>&1; then
    fetch() { wget -q -O "$2" "$1"; }
    stream_url() { wget -q -O - "$1"; }
else
    fail "downloading blaze needs curl or wget, and neither is installed."
fi

if ! command -v gzip >/dev/null 2>&1; then
    fail "streaming blaze binaries needs gzip, and it is not installed."
fi

if command -v sha256sum >/dev/null 2>&1; then
    sha256() { sha256sum "$1" | cut -d ' ' -f 1; }
elif command -v shasum >/dev/null 2>&1; then
    sha256() { shasum -a 256 "$1" | cut -d ' ' -f 1; }
elif command -v openssl >/dev/null 2>&1; then
    sha256() { openssl dgst -sha256 -r "$1" | cut -d ' ' -f 1; }
else
    fail "checking the download needs sha256sum, shasum or openssl, and none is installed."
fi

tmp=$(mktemp -d 2>/dev/null || mktemp -d -t blaze)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 130' INT TERM

staged="$tmp/staged"
mkdir -p "$staged"

sha256sums_lookup() {
    awk -v n="$1" '$2 == n || $2 == "*" n { print $1; exit }' "$tmp/SHA256SUMS"
}

is_sha256_hex() {
    case "$1" in
        *[!0-9a-f]*) return 1 ;;
    esac
    [ "${#1}" -eq 64 ]
}

stream_gz_binary() {
    _url="$1"
    _label="$2"
    _want_sha="$3"
    _dst="$4"
    is_sha256_hex "$_want_sha" ||
        fail "invalid SHA-256 entry in SHA256SUMS for $_label." "$_want_sha"
    step "streaming $_label"
    if ! stream_url "$_url" 2>"$tmp/error" | gzip -dc > "$_dst" 2>>"$tmp/error" || [ ! -s "$_dst" ]; then
        fail "streaming $_label stopped before it finished; running this again retries it." \
            "$(cat "$tmp/error")
$_url"
    fi
    _got_sha=$(sha256 "$_dst")
    [ "$_got_sha" = "$_want_sha" ] ||
        fail "the streamed binary did not match the release checksum, so it was not installed. Running this again downloads it again." \
            "$_label: sha256 $_got_sha, the release's SHA256SUMS says $_want_sha"
    chmod 755 "$_dst"
}

unpack_archive() {
    _arc_path="$1"
    _arc_name="$2"
    mkdir -p "$tmp/unpacked"
    # -o: as root, tar gives files the archive's owner, which a container's user namespace may not have.
    # tar tells .tar.xz from .tar.gz itself.
    tar -xof "$_arc_path" -C "$tmp/unpacked" 2>"$tmp/error" ||
        fail "the downloaded archive could not be unpacked." "$(cat "$tmp/error")"
    set -- "$tmp/unpacked"/*/
    if [ $# -ne 1 ] || [ ! -d "$1" ]; then
        fail "$_arc_name is not a blaze release's archive: it does not hold one folder of programs." \
            "Download blaze-<version>-$target.tar.xz from https://github.com/$REPO/releases and name it in BLAZE_ARCHIVE."
    fi
    staged="${1%/}"
    [ -x "$staged/blaze" ] ||
        fail "$_arc_name is not a blaze release's archive: it has no blaze in $(basename "$staged")." \
            "Download blaze-<version>-$target.tar.xz from https://github.com/$REPO/releases and name it in BLAZE_ARCHIVE."
}

install_mode=stream
want_sysroot_sha=""
sysroot_asset=""

if [ -n "$ARCHIVE" ]; then
    [ -f "$ARCHIVE" ] || fail "there is no file $ARCHIVE to install blaze from." "BLAZE_ARCHIVE names a single-file blaze-<ver>-$target.gz stream, release .tar.xz/.tar.gz archive, or executable blaze binary."
    asset=$(basename "$ARCHIVE")
    tag=""
    say "Installing blaze from $asset for $machine..."
    case "$ARCHIVE" in
        *.tar.xz | *.tar.gz)
            install_mode=archive
            unpack_archive "$ARCHIVE" "$asset"
            ;;
        *.gz)
            gzip -dc "$ARCHIVE" > "$staged/blaze" 2>"$tmp/error" ||
                fail "could not decompress $ARCHIVE with gzip." "$(cat "$tmp/error")"
            chmod 755 "$staged/blaze"
            ;;
        *)
            cp "$ARCHIVE" "$staged/blaze"
            chmod 755 "$staged/blaze"
            ;;
    esac
else
    releases="$RELEASES"

    # The release: the one asked for, else the one the channel's pointer names
    # (<releases>/channels/<channel>: its version and a newline, which release.yaml keeps
    # at the channel's newest release).
    if [ -n "$VERSION" ]; then
        tag="v${VERSION#v}"
    else
        fetch "$releases/channels/$CHANNEL" "$tmp/channel" 2>"$tmp/error" ||
            fail "which release is blaze's $CHANNEL could not be read; is the network up?" \
                "$(cat "$tmp/error")
$releases/channels/$CHANNEL"
        named=$(tr -d ' \r\n' < "$tmp/channel")
        case "$named" in
            *[!0-9.]* | .* | *. | *..* | *.*.*.*) fail "blaze's $CHANNEL channel names $named, which is not a version." "$releases/channels/$CHANNEL" ;;
            [0-9]*.[0-9]*) tag="v$named" ;;
            *) fail "blaze's $CHANNEL channel names $named, which is not a version." "$releases/channels/$CHANNEL" ;;
        esac
    fi
    step "release $tag from $releases ($CHANNEL)"

    if ! fetch "$releases/$tag/SHA256SUMS" "$tmp/SHA256SUMS" 2>"$tmp/error"; then
        if [ -n "$VERSION" ]; then
            fail "there is no blaze release $VERSION." "Releases: https://github.com/$REPO/releases"
        fi
        fail "the list of blaze's releases could not be read; is the network up?" \
            "$(cat "$tmp/error")
$releases/$tag/SHA256SUMS"
    fi

    bin_base="blaze-$tag-$target"
    gz_asset="${bin_base}.gz"
    want_bin_sha=$(sha256sums_lookup "$bin_base")
    has_gz=$(sha256sums_lookup "$gz_asset")

    shown="blaze ${tag#v}"
    if [ -z "$VERSION" ] && [ "$CHANNEL" = canary ]; then shown="$shown (canary)"; fi

    if [ -n "$has_gz" ] && [ -n "$want_bin_sha" ]; then
        install_mode=stream
        say "Installing $shown for $machine..."

        stream_gz_binary "$releases/$tag/$gz_asset" "$gz_asset" "$want_bin_sha" "$staged/blaze"

        for comp in blaze-launcher blaze-fact-shim; do
            comp_base="${comp}-${tag}-${target}"
            comp_gz="${comp_base}.gz"
            comp_sha=$(sha256sums_lookup "$comp_base")
            comp_has_gz=$(sha256sums_lookup "$comp_gz")
            if [ -n "$comp_sha" ] && [ -n "$comp_has_gz" ]; then
                stream_gz_binary "$releases/$tag/$comp_gz" "$comp_gz" "$comp_sha" "$staged/$comp"
            fi
        done

        sysroot_asset="sysroot-$tag-$target.bzsb01"
        want_sysroot_sha=$(sha256sums_lookup "$sysroot_asset")
    else
        # Pre-streaming releases (e.g., v0.20261203.1 / v0.20261205.0 / v0.20261208.0) publish
        # .tar.xz (or .tar.gz) archives containing binaries + bundled toolchain shelf.
        xz_asset="${bin_base}.tar.xz"
        tgz_asset="${bin_base}.tar.gz"
        want_xz=$(sha256sums_lookup "$xz_asset")
        want_tgz=$(sha256sums_lookup "$tgz_asset")
        if [ -n "$want_xz" ]; then
            if command -v xz >/dev/null 2>&1 || tar --version 2>/dev/null | grep -q bsdtar; then
                asset="$xz_asset"
                want_arc_sha="$want_xz"
            elif [ -n "$want_tgz" ]; then
                step "no xz here: downloading the larger .tar.gz"
                asset="$tgz_asset"
                want_arc_sha="$want_tgz"
            else
                fail "unpacking $xz_asset needs xz (or bsdtar), and neither is installed." \
                    "Install xz-utils (Debian/Ubuntu) or xz (Fedora/Alpine) and run this again."
            fi
        elif [ -n "$want_tgz" ]; then
            asset="$tgz_asset"
            want_arc_sha="$want_tgz"
        else
            fail "blaze release $tag has no build ($gz_asset or $xz_asset) for $machine." \
                "Its files: https://github.com/$REPO/releases/tag/$tag"
        fi
        is_sha256_hex "$want_arc_sha" ||
            fail "invalid SHA-256 entry in SHA256SUMS for $asset." "$want_arc_sha"

        install_mode=archive
        say "Installing $shown for $machine..."
        step "downloading $asset"
        fetch "$releases/$tag/$asset" "$tmp/$asset" 2>"$tmp/error" ||
            fail "the download of blaze stopped before it finished; running this again retries it." \
                "$(cat "$tmp/error")
$releases/$tag/$asset"
        got_arc_sha=$(sha256 "$tmp/$asset")
        [ "$got_arc_sha" = "$want_arc_sha" ] ||
            fail "the download is not the file the release published, so it was not installed. Running this again downloads it again." \
                "$asset: sha256 $got_arc_sha, the release's SHA256SUMS says $want_arc_sha"
        unpack_archive "$tmp/$asset" "$asset"
    fi
fi

[ -x "$staged/blaze" ] ||
    fail "staged blaze binary is missing or not executable."

# ---------------------------------------------------------------------------------------------
# Installing

blaze_home="${BLAZE_HOME:-$HOME/.blaze}"
bin="$blaze_home/bin"
mkdir -p "$bin" 2>"$tmp/error" || fail "blaze's folder could not be made." "$(cat "$tmp/error")"

# Each program is copied beside its place and renamed into it, so that a process running the
# one before goes on running it, and is replaced atomically for the next command.
put() {
    cp "$1" "$bin/.$2.blaze-new"
    chmod 755 "$bin/.$2.blaze-new"
    mv -f "$bin/.$2.blaze-new" "$bin/$2"
}
blaze_ver=""
if [ -n "$tag" ]; then
    blaze_ver="${tag#v}"
elif [ -x "$staged/blaze" ]; then
    blaze_ver=$("$staged/blaze" --version 2>/dev/null | awk '{print $2; exit}' || true)
fi
promoted=0
if "$staged/blaze" self --help >/dev/null 2>&1; then
    step "promoting blaze to a binary generation"
    set -- self promote "$staged/blaze" --verified
    if [ -n "$blaze_ver" ]; then set -- "$@" --version "$blaze_ver"; fi
    if [ -f "$staged/blaze-launcher" ]; then set -- "$@" --launcher "$staged/blaze-launcher"; fi
    if [ -f "$staged/blaze-fact-shim" ]; then set -- "$@" --fact-shim "$staged/blaze-fact-shim"; fi
    BLAZE_HOME="$blaze_home" "$staged/blaze" "$@" >"$tmp/promote" 2>"$tmp/error" ||
        fail "blaze's binary generation could not be installed." "$(cat "$tmp/error")"
    promoted=1
else
    case "$blaze_ver" in
        [0-9]*)
            step "installing blaze-$blaze_ver (linked from blaze)"
            put "$staged/blaze" "blaze-$blaze_ver"
            rm -f "$bin/.blaze.blaze-new"
            ln -s "blaze-$blaze_ver" "$bin/.blaze.blaze-new"
            mv -f "$bin/.blaze.blaze-new" "$bin/blaze"
            for stale in "$bin"/blaze-[0-9]*; do
                if [ -f "$stale" ] && [ "$(basename "$stale")" != "blaze-$blaze_ver" ]; then
                    rm -f "$stale"
                fi
            done
            ;;
        *)
            step "installing blaze"
            put "$staged/blaze" "blaze"
            ;;
    esac
fi
if [ "$promoted" -eq 0 ]; then
    for comp in blaze-launcher blaze-fact-shim; do
        if [ -f "$staged/$comp" ] && [ -x "$staged/$comp" ]; then
            step "installing $comp"
            put "$staged/$comp" "$comp"
        fi
    done
fi
if [ "$install_mode" = archive ]; then
    for program in "$staged"/*; do
        base=$(basename "$program")
        case "$base" in
            blaze | blaze-[0-9]* | blaze-launcher | blaze-fact-shim) continue ;;
        esac
        if [ -f "$program" ] && [ -x "$program" ]; then
            step "installing $base"
            put "$program" "$base"
        fi
    done
    if [ -f "$staged/explore-core.wasm" ]; then
        step "installing explore-core.wasm"
        cp "$staged/explore-core.wasm" "$bin/.explore-core.wasm.blaze-new"
        chmod 644 "$bin/.explore-core.wasm.blaze-new"
        mv -f "$bin/.explore-core.wasm.blaze-new" "$bin/explore-core.wasm"
    fi
    if [ -d "$staged/toolchain" ]; then
        shelf="$blaze_home/toolchain"
        mkdir -p "$shelf" 2>"$tmp/error" || fail "blaze's toolchain shelf could not be made." "$(cat "$tmp/error")"
        shelf_new=0
        shelf_kept=0
        for entry in "$staged/toolchain"/*; do
            [ -f "$entry" ] || continue
            name=$(basename "$entry")
            if [ -f "$shelf/$name" ]; then
                shelf_kept=$((shelf_kept + 1))
                continue
            fi
            cp "$entry" "$shelf/.$name.blaze-new"
            chmod 644 "$shelf/.$name.blaze-new"
            mv -f "$shelf/.$name.blaze-new" "$shelf/$name"
            shelf_new=$((shelf_new + 1))
        done
        step "installed toolchain shelf in $shelf ($shelf_new new, $shelf_kept already there)"
    fi
fi

rm -f "$blaze_home/default"
# config.toml read as TOML enough for this: a table header (comments after it allowed), and the key
# `channel` in the table [update] (or `update.channel` before any table); a commented line is no key.
# (Bracket expressions, not \[ and \]: awk -v takes the escapes out of what it is given.)
update_header='^[ 	]*[[][ 	]*update[ 	]*[]][ 	]*(#.*)?$'
names_channel() {
    awk -v h="$update_header" '
        /^[ \t]*\[/ { here = ($0 ~ h); top = 0; next }
        BEGIN { top = 1 }
        here && /^[ \t]*channel[ \t]*=/ { found = 1 }
        top && /^[ \t]*update[ \t]*\.[ \t]*channel[ \t]*=/ { found = 1 }
        END { exit !found }' "$1"
}
if [ "$CHANNEL" = canary ] && [ -z "$VERSION" ] && ! { [ -f "$blaze_home/config.toml" ] && names_channel "$blaze_home/config.toml"; }; then
    mkdir -p "$blaze_home"
    if [ -f "$blaze_home/config.toml" ] && awk -v h="$update_header" '$0 ~ h { found = 1 } END { exit !found }' "$blaze_home/config.toml"; then
        awk -v h="$update_header" '{ print } !done && $0 ~ h { print "channel = \"canary\""; done = 1 }' "$blaze_home/config.toml" > "$blaze_home/.config.toml.new" &&
            mv -f "$blaze_home/.config.toml.new" "$blaze_home/config.toml"
    else
        printf '\n[update]\nchannel = "canary"\n' >> "$blaze_home/config.toml"
    fi
    step "\`blaze update\` follows canary: [update] channel in $blaze_home/config.toml"
fi

# ---------------------------------------------------------------------------------------------
# Streaming BZSB01 std/bstd sysroot into ~/.blaze/store (zero tar, zero xz, zero loose .rs files)

if [ "$install_mode" = archive ]; then
    if [ -n "$NO_TOOLCHAIN" ]; then
        step "Rust (the nightly blaze pins) is downloaded at the first build"
    elif BLAZE_HOME="$blaze_home" "$bin/blaze" toolchain >"$tmp/toolchain"; then
        step "$(cat "$tmp/toolchain")"
    else
        fail "blaze is installed, but the Rust it builds with could not be downloaded; the first build tries again."
    fi
elif [ -n "$NO_TOOLCHAIN" ]; then
    step "BZSB01 sysroot stream skipped (--no-toolchain); run \`blaze sysroot fetch\` anytime"
else
    say "Streaming pre-indexed std/bstd sysroot into $blaze_home/store..."
    if [ -n "${tag:-}" ] && [ -n "${want_sysroot_sha:-}" ]; then
        is_sha256_hex "$want_sysroot_sha" ||
            fail "invalid SHA-256 entry in SHA256SUMS for $sysroot_asset." "$want_sysroot_sha"
        if [ -d "$blaze_home/store" ] && [ -n "$(ls -A "$blaze_home/store" 2>/dev/null)" ]; then
            # Warm non-empty store: probe BZSB01 prefix via HTTP Range and pull ONLY missing BZWC01
            # segments (each verified against its canonical BLPS BLAKE3 digest; falls back to full GET on 200 OK).
            if BLAZE_HOME="$blaze_home" BLAZE_RELEASES="$RELEASES" "$bin/blaze" sysroot fetch \
                --url "$releases/$tag/$sysroot_asset" >"$tmp/sysroot"; then
                step "$(cat "$tmp/sysroot")"
            else
                fail "blaze is installed, but streaming the verified BZSB01 sysroot bundle failed; run \`blaze sysroot fetch\` to retry."
            fi
        elif BLAZE_HOME="$blaze_home" BLAZE_RELEASES="$RELEASES" "$bin/blaze" sysroot fetch \
            --url "$releases/$tag/$sysroot_asset" --sha256 "$want_sysroot_sha" >"$tmp/sysroot"; then
            step "$(cat "$tmp/sysroot")"
        else
            fail "blaze is installed, but streaming the verified BZSB01 sysroot bundle failed; run \`blaze sysroot fetch\` to retry."
        fi
    elif BLAZE_HOME="$blaze_home" BLAZE_RELEASES="$RELEASES" "$bin/blaze" sysroot fetch >"$tmp/sysroot"; then
        step "$(cat "$tmp/sysroot")"
    else
        fail "blaze is installed, but streaming the BZSB01 sysroot bundle failed; run \`blaze sysroot fetch\` to retry."
    fi
fi

# ---------------------------------------------------------------------------------------------
# Checking that the installed blaze can build something

# The steps above only prove the files arrived. A release whose binary pins a toolchain the
# release does not ship installs cleanly and then fails every build (#3536), so check a
# hello-world crate the way a first `blaze run` would (without linking, so no C compiler is
# needed). --no-toolchain asked for no downloads, and this check may download, so it is skipped.
# Findings are reported after the rest of the install (man pages, completions, PATH) is done:
# blaze is on disk either way. Only a failure that points at the release exits non-zero; a
# network failure or a check that runs past its limit is a warning, since the first build retries.
check_note=""
check_warn=""
check_limit=600
if [ -z "$NO_TOOLCHAIN" ]; then
    say "Checking that blaze can build a hello-world crate (the first run may download Rust)..."
    mkdir -p "$tmp/hello/src"
    printf '[package]\nname = "hello"\nversion = "0.1.0"\nedition = "2024"\n\n[workspace]\n' > "$tmp/hello/Cargo.toml"
    printf 'fn main() { println!("hello"); }\n' > "$tmp/hello/src/main.rs"
    # In the background with a watchdog, since macOS has no timeout(1). A non-interactive shell
    # starts background jobs ignoring SIGINT, so an interrupt has to stop the check itself, along
    # with the `blaze sysroot fetch` it may have started (pkill is missing from slim containers).
    # stdin is /dev/null so nothing can read the rest of a script piped in from curl.
    (cd "$tmp/hello" && exec env BLAZE_HOME="$blaze_home" "$bin/blaze" check --color never) </dev/null >"$tmp/check" 2>&1 &
    check_pid=$!
    stop_check() {
        if command -v pkill >/dev/null 2>&1; then pkill -TERM -P "$check_pid" 2>/dev/null || true; fi
        kill "$check_pid" 2>/dev/null || true
    }
    trap 'stop_check; exit 130' INT TERM
    waited=0
    while kill -0 "$check_pid" 2>/dev/null && [ "$waited" -lt "$check_limit" ]; do
        sleep 1
        waited=$((waited + 1))
    done
    check_timed_out=""
    if kill -0 "$check_pid" 2>/dev/null; then
        stop_check
        check_timed_out=1
    fi
    if wait "$check_pid"; then check_status=0; else check_status=$?; fi
    trap 'exit 130' INT TERM
    # The last lines of the check's output, as an indented block after a blank line, if any.
    check_tail=$(tail -n 20 "$tmp/check" | sed 's/^/    /')
    if [ -n "$check_tail" ]; then check_tail="

$check_tail"; fi
    if [ -n "$check_timed_out" ]; then
        check_warn="blaze ${tag:+${tag#v} }is installed, but checking a hello-world crate took over ${check_limit}s and was stopped.$check_tail

Run \`blaze check\` in any Rust project to finish setting it up."
    elif [ "$check_status" -ne 0 ]; then
        # blaze reports any trouble fetching the pinned toolchain the same way, so look at what the
        # fetch said. A 404 or 410, a checksum or bundle it refused, or a fetch that ran but left no
        # toolchain mean the release itself is wrong. No answer, a proxy's 403 or 407, a 408, 429 or
        # 5xx, a time limit, or another process holding the shelf lock are the network or the
        # server, and the first build retries them. Anything else is blaze itself.
        check_download_failed=""
        if grep -Eq 'HTTP (404|410)|SHA-256 mismatch|BZSB01 bundle:|shelf blob [0-9a-f]* invalid|the .fetch. feature|succeeded without installing' "$tmp/check"; then
            :
        elif grep -Eq 'streaming sysroot from [^ ]*: (HTTP (403|407|408|429|5[0-9][0-9])|[^H])|sysroot fetch --target [^ ]*. timed out after|timed out waiting for|waiting for toolchain shelf lock' "$tmp/check"; then
            check_download_failed=1
        fi
        if [ -n "$check_download_failed" ]; then
            check_warn="blaze ${tag:+${tag#v} }is installed, but Rust could not be downloaded to check a hello-world crate.$check_tail

Run \`blaze check\` in any Rust project once you are online; it retries."
        else
            check_note="blaze ${tag:+${tag#v} }is installed but could not check a hello-world crate.$check_tail

This release may be broken: please report it at https://github.com/$REPO/issues, and try
another with --version V or --channel canary."
        fi
    fi
fi
if [ -z "$NO_MAN" ]; then
    if "$bin/blaze" man --install >/dev/null 2>&1; then
        step "installed man pages in ${XDG_DATA_HOME:-$HOME/.local/share}/man/man1"
    fi
fi
if [ -z "$NO_COMPLETIONS" ]; then
    if "$bin/blaze" completions --install >/dev/null 2>&1; then
        step "installed shell completions (fish, nushell, bash, zsh)"
    fi
fi

# Rust links a program with the system's C compiler, which blaze does not bring.
linker_note=""
if [ "$os" = Darwin ]; then
    xcode-select -p >/dev/null 2>&1 ||
        linker_note="blaze links programs with Apple's command line tools, which are not installed. Install them with:

    xcode-select --install"
elif ! command -v cc >/dev/null 2>&1; then
    linker_note="blaze links programs with the system's C compiler (cc), and none is installed. Install one:

    sudo apt install gcc libc6-dev     (Debian, Ubuntu)
    sudo dnf install gcc               (Fedora)"
fi

# ---------------------------------------------------------------------------------------------
# What to do next

run="blaze run"
case ":${PATH}:" in
    *":$bin:"*) path_note="" ;;
    *)
        # Under $HOME show $HOME/... for POSIX/fish and `$env.HOME | path join` for nushell.
        case "$bin" in
            "$HOME"/*)
                rel_bin="${bin#"$HOME"/}"
                shown_bin="\$HOME/$rel_bin"
                fish_bin="\$HOME/$rel_bin"
                nu_bin="(\$env.HOME | path join '$rel_bin')"
                ;;
            *)
                shown_bin="$bin"
                fish_bin="$bin"
                nu_bin="'$bin'"
                ;;
        esac
        path_note="Your shell finds blaze once your PATH has $shown_bin, which it does not yet. Add it to your shell:

    zsh / bash (~/.zshrc, ~/.bashrc):
        export PATH=\"$shown_bin:\$PATH\"

    fish (~/.config/fish/config.fish):
        fish_add_path $fish_bin

    nushell (~/.config/nushell/env.nu):
        \$env.PATH = (\$env.PATH | prepend $nu_bin)"
        ;;
esac

say ""
case "$tag" in
    "") say "blaze is installed." ;;
    *) say "$shown is installed." ;;
esac
if [ -n "$linker_note" ]; then say ""; say "$linker_note"; fi
if [ -n "$path_note" ]; then say ""; say "$path_note"; fi
say ""
say "In a Rust project, run:"
say ""
say "    $run"
say ""
say "Tip: enable smart <Tab> completions: blaze completions --install  (zsh, bash, fish, nushell)"
if [ -n "$check_warn" ]; then
    printf '\nwarning: %s\n' "$check_warn" >&2
fi
if [ -n "$check_note" ]; then
    printf '\nerror: %s\n' "$check_note" >&2
    exit 1
fi
