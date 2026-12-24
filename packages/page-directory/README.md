# Package directory

The website links to the package folders discovered by `project.packages()`.
The search also uses subjects from [the shared concepts index](/compiler/tools/dev/homes.txt).
It matches every word in any order, ignoring ASCII case. A package with no listed
subject is still searchable by name and folder.

From the checkout root, regenerate the snapshot before building the page. The first
REPL cell returns the project query. The second reads its full result and emits the
source paths with their subjects. The filter keeps only those lines.

```sh
set -o pipefail
directory=packages/page-directory
snapshot=$(mktemp)
blaze repl < "$directory/index.repl" | sed -n '/^packages\//p' > "$snapshot" &&
  test -s "$snapshot" && cp "$snapshot" "$directory/src/index.txt" &&
  blaze test "$directory"
```

The browser reads the embedded snapshot. It needs no file access or network requests to search.
