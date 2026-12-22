#!/bin/sh
# Static local Zig imports. Pass root files relative to compiler/src to narrow the walk.
set -eu
cd "$(dirname "$0")/../compiler/src"
if [ "$#" -eq 0 ]; then set -- main.zig ladder_main.zig all_tests.zig bench_tests.zig; fi
fd --type f --extension zig --print0 | perl -MCwd=abs_path -0 -e '
my %files = map { chomp; abs_path($_) => $_ } <STDIN>;
my @todo = map { abs_path($_) } @ARGV;
my %seen;
while (@todo) {
    my $f = pop @todo;
    next if $seen{$f}++;
    open my $in, "<", $f or die "$f: $!";
    my $source = <$in>;
    my $dir = $f =~ s|/[^/]+$||r;
    while ($source =~ /\@import\("([^"]+\.zig)"\)/g) {
        my $path = abs_path("$dir/$1");
        die "$f: missing $1\n" unless defined $path && -f $path;
        push @todo, $path;
    }
}
print "$_\n" for sort map { $files{$_} } grep_unused(keys %files);
sub grep_unused { return map { $seen{$_} ? () : ($_) } @_ }
' "$@"
