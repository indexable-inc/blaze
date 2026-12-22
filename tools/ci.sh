#!/usr/bin/env bash
# CI state and readable logs. Usage: tools/ci.sh [--wait] [BRANCH | RUN_ID | JOB_ID] [REGEX]
# No regex: every job's state, each failed test once with the jobs it failed in, then what each
# printed before its error, once. A failed job without failed tests: its build errors, or its last 25 lines.
# --wait: first wait until every job has ended (50 minutes at most).
# Regex: matching log lines from every finished job; '^SKIP' lists the tests that each job skipped. BRANCH defaults to the current one and
# means the newest run of each workflow at its newest commit. Exit: 0 passed, 1 failed or cancelled, 2 no run,
# 3 still running, whatever has failed so far.
set -euo pipefail
if [ "${1:-}" = --wait ]; then
    shift
    for _ in $(seq 100); do
        code=0; "$0" "${1:-}" '^$' > /dev/null 2>&1 || code=$?
        [ $code = 2 ] || [ $code = 3 ] || break
        sleep 30
    done
fi
what=${1:-$(git branch --show-current)} regex=${2:-}
repo=$(gh repo view --json nameWithOwner --jq .nameWithOwner)
api() { gh api --allow-escape-sequences "repos/$repo/$1" "${@:2}"; }
row='[.id, .status, (.conclusion // "-"), .name] | @tsv'
if [[ $what =~ ^[0-9]+$ ]]; then
    if ! jobs=$(api "actions/runs/$what/jobs?per_page=100" --paginate --jq ".jobs[] | $row" 2>/dev/null); then
        jobs=$(api "actions/jobs/$what" --jq "$row")
    fi
else
    ref=$(jq -rn --arg b "$what" '$b|@uri')
    runs=$(api "actions/runs?branch=$ref&per_page=30" \
        --jq '.workflow_runs | (.[0].head_sha // "") as $s | map(select(.head_sha == $s)) | unique_by(.workflow_id) | .[].id')
    [ -n "$runs" ] || { echo "ci: no runs for branch $what (GitHub lists a new push after a few seconds)" >&2; exit 2; }
    jobs=$(for r in $runs; do api "actions/runs/$r/jobs?per_page=100" --paginate --jq ".jobs[] | $row"; done)
fi
# A run that has just begun lists none, which once read as passed.
[ -n "$jobs" ] || { echo "ci: the run of $what has no jobs yet" >&2; exit 3; }
# Drop timestamps, colour, each step's echoed script and everything after the first error.
log() {
    gh api --allow-escape-sequences "repos/$1/actions/jobs/$2/logs" | cut -c30- | perl -ne '
        s/\e\[[0-9;?]*[A-Za-z]//g; s/\r//g;
        if (/^##\[group\]/) { $in = 1 } elsif (/^##\[endgroup\]/) { $in = 0; next }
        next if $in || /^\s*$/ || /^##\[debug/; print; exit if /^##\[error\]/'
}
export -f log
dir=$(mktemp -d); trap 'rm -rf "$dir"' EXIT
want=failure; [ -z "$regex" ] || want=completed
printf '%s\n' "$jobs" | awk -F'\t' -v w="$want" '$2 == w || $3 == w {print $1}' |
    xargs -P 12 -I{} bash -c 'log "$1" "$2" > "$3/$2" 2>&1' _ "$repo" {} "$dir"
[ -n "$regex" ] || printf '%s\n' "$jobs"
if [ -z "$regex" ]; then
    # FAIL lines name a test; the line `NAME: Error` in the log closes what that test printed.
    while IFS=$'\t' read -r id _ _ name; do
        [ ! -f "$dir/$id" ] || printf '%s\t%s\n' "$name" "$dir/$id"
    done <<< "$jobs" | perl -e '
        my (%where, %said, @order, %jobs, @texts);
        while (<STDIN>) {
            chomp; my ($job, $path) = split /\t/; my (@held, %text, @failed);
            open my $f, "<", $path or die "$path: $!"; my @lines = <$f>; chomp @lines;
            for (@lines) {
                if (/^FAIL (.*?)(: failed)?$/) { push @failed, $1; next }
                next if /^SKIP |empty stack trace/;
                if (/^(\S+\.test\..*): ([A-Z]\w+)$/) { $text{$1} = [@held, "error: $2"]; @held = (); next }
                push @held, substr($_, 0, 700); shift @held if @held > 8;
            }
            for (@failed) { push @order, $_ unless $where{$_}; push @{$where{$_}}, $job; $said{$_} //= $text{$_} }
            next if @failed;
            # Compile and link errors with the two lines after each; else the end of the log.
            my @at = grep { $lines[$_] =~ /(^|: )error: / && $lines[$_] !~ /compilation errors$/ } 0 .. $#lines;
            my %near = map { $_ => 1 } map { $_ .. $_ + 2 } @at;
            my @show = grep { $_ <= $#lines && $lines[$_] !~ /^failed command/ } sort { $a <=> $b } keys %near;
            @show = (@lines > 25 ? $#lines - 24 : 0) .. $#lines unless @show;
            my $text = join "", map { substr($lines[$_], 0, 400) . "\n" } @show;
            push @texts, $text unless $jobs{$text}; push @{$jobs{$text}}, $job;
        }
        print "\n== no failed test [@{$jobs{$_}}]\n$_" for @texts;
        print "\n" if @order;
        print "FAIL $_ [@{$where{$_}}]\n" for @order;
        for (@order) { print "\n-- $_\n", map { "$_\n" } @{$said{$_} // ["(printed nothing)"]} }'
else
    while IFS=$'\t' read -r id _ _ name; do
        [ ! -f "$dir/$id" ] || { rg -- "$regex" "$dir/$id" || true; } | cut -c1-400 | sed "s|^|$name: |"
    done <<< "$jobs"
fi
case $jobs in *$'\tqueued\t'* | *$'\tin_progress\t'*) exit 3 ;; *$'\tfailure\t'* | *$'\ttimed_out\t'* | *$'\tcancelled\t'*) exit 1 ;; esac
