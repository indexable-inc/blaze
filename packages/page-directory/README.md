# Package directory

The shelf shows the groups in [shelf.txt](/packages/page-directory/src/shelf.txt).
Each row gives a package folder name, group and description, separated by tabs.
The index joins these rows to `project.packages()` and [shared concepts](/compiler/tools/dev/homes.txt).
Every package is searchable by name, including packages outside the shelf.
Search gives priority to package names, then descriptions, subjects and groups.
It ignores ASCII case and accepts a typo or a swap of adjacent letters in longer words.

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
blaze eval - < "$directory/links.repl"
```

The [link check](/packages/page-directory/links.repl) uses the same search
and explanations as the browser. Each exact package name must return its own
source first. Each dotted word must link to a path in this checkout. Run this
from the repository root so the REPL can check paths without network access.

Then refresh the [example query counts](/packages/page-lessons/README.md).
The browser reads the embedded snapshot. It needs no file access or network requests to search.
Control 181 draws the shelf or results. Hovering or focusing a shelf link supplies
its `data-about` text to control 183. Controls 180 and 182 expand and collapse
the feature list. In [features.txt](/packages/page-directory/src/features.txt),
section headings alternate with tab-separated examples, descriptions, caveats
and source paths. Each source link points to the revision in `features.bl`.
