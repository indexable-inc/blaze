#!/bin/sh
# Prints packages/site-web/install.sh with a release's version and checksums written into it, so that installing
# the latest takes one request after the script. Usage: sh compiler/tools/ci/stamp-install.sh VERSION SHA256SUMS
set -eu
awk -v version="$1" '
    NR == FNR { if ($2 ~ /^blaze-.*\.tar\.gz$/ && $1 ~ /^[0-9a-f]+$/ && length($1) == 64) sums = sums "\n" $1 " " $2; next }
    /^pinned=/ { if (sums == "") exit 1; print "pinned=\047" version sums "\047"; done = 1; next }
    { print }
    END { if (!done) { print "stamp-install: no checksums, or no pinned= line" > "/dev/stderr"; exit 1 } }
' "$2" packages/site-web/install.sh
