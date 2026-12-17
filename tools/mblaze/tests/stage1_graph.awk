# Compare packages, edges and active features independent of ordering.
# Track feature-only changes even when no optional package is added.
BEGIN {
    expected["blaze-format/default"] = 1
    expected["blaze-format/std"] = 1
    expected["blaze-format-core/alloc"] = 1
    expected["blaze-own/std"] = 1
}
FILENAME == ARGV[1] {
    if (!NF || ($1 in expected)) {
        print "Empty or duplicate Stage-1 fixture row: " $0
        failed = 1
    }
    expected[$1] = 1
    for (i = 2; i <= NF; ++i) {
        edge = $1 " -> " $i
        if (edge in expected) {
            print "Duplicate Stage-1 fixture edge: " edge
            failed = 1
        }
        expected[edge] = 1
    }
    next
}
function consume(key) {
    if (!(key in expected)) {
        print "Unexpected or duplicate Stage-1 entry: " key
        failed = 1
    }
    delete expected[key]
}
{
    if (split($0, fields, "\t") != 4 || $1 != (FNR - 1) ":") {
        print "Invalid Stage-1 graph row: " $0
        failed = 1
        next
    }
    package_dir = fields[3]
    sub(/^.*\//, "", package_dir)
    consume(package_dir)
    count = fields[2] == "" ? 0 : split(fields[2], deps, ",")
    for (i = 1; i <= count; ++i) consume(package_dir " -> " packages[deps[i]])
    count = fields[4] == "" ? 0 : split(fields[4], features, ",")
    for (i = 1; i <= count; ++i) consume(package_dir "/" features[i])
    packages[FNR - 1] = package_dir
}
END {
    if (!NR) {
        print "Empty Stage-1 fixture and graph"
        failed = 1
    }
    for (key in expected) {
        print "Missing Stage-1 entry: " key
        failed = 1
    }
    exit failed
}
