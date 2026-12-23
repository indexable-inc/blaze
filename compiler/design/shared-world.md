# Values, names and owners

Many agents work at once, each in a session of its own. They share code, results and running things. Three words are enough
for all of it, and none of them is a file.

| | What it is | How it is shared | Examples |
|---|---|---|---|
| **Value** | does not change, known by its digest | freely, it is never copied | a tree of files, a commit, a definition, a table, a compiled program |
| **Name** | a place that points to a value and can point to another | read it, or land a change on what was read | a branch here or on GitHub, a setting, a list of tasks |
| **Owner** | one actor that holds what cannot be copied | a handle to ask it | a server, a window, a GPU, a terminal, a connection |

## A tree is a value, a folder is a place

GitHub is no file system: it has no open files and no partial writes, and reading it twice at one commit gives the same bytes.
Making it look like `Fs` would throw that away. What a folder, a commit and our code store have in common is less, and better:

```
trait Source { fn tree(self) -> Tree ! _ }                         // now, as a value
trait Name: Source { fn land(mut self, from: Tree, to: Tree) ! _ }   // only if it is still `from`

let here  = code.branch("main")
let disk  = fs.dir("../other")
let their = github("owner/repo", at: "v1.4")
```

- `Tree` is one type: paths to files, and for Blaze files also their definitions. What it does not hold yet is fetched when it is
  read. `diff`, `find`, `import`, `compile` and the search take a `Tree` and never ask where it came from.
- A folder gives a tree by looking, and `land` on it is the least safe of the three: it says so in its type, since a program
  beside us may write there. A branch here lands at once. A branch on GitHub lands by a push that names what it replaces, or as a
  pull request.
- The other way round there is one adapter: a tree as a folder that can only be read, for programs that want paths.

## Source in a session

```
let json = import(their)                    // a package as a value: json.parse(text)
let old  = import(code.branch("main"), at: yesterday)
old.sort(xs) == sort(xs)                    // two versions side by side
```

- An import has a digest. `at: "v1.4"` is looked up once and the session keeps what it found. Entering it in the project writes the digest.
- **Code from outside starts with no capability.** It can compute, and reach nothing that is not handed to it.
- Two versions of a type are two types, and the error says which version each is.

## Sharing between sessions

A session has its own names and its own branch. Nothing of it is seen by others until it gives it.

- `world.share("index", table)` puts a value under a name. Another session reads the same memory, read only. Nothing is copied or
  written out, since memory and disk have one form.
- The same question asked twice is computed once. A call without effects is known by the digest of its code and its arguments, so the
  second session waits for the first, or finds the answer.
- A running thing has one owner. `world.share("server", server)` gives others a handle that sends messages. A handle is a
  capability: it can be narrower than the thing, lent for a time, and taken back. When the owner ends, the next use of the handle
  is an error that says so.
- There is no memory that two sessions write. Two that must change one thing use a name, and the one that comes second carries
  its change over, as with code.

**The machine is shared too.** On 23 December 2026 hundreds of processes slept on two lock files, so that builds of many agents do
not run at once. A lock knows nothing. One service for each machine takes questions, joins those that are the same, runs what
others wait for first, and gives each session a fair part of processors and memory. A session asks for an answer and never for a lock.

## What this needs from the language

Nothing new. Sealed types, effects with capabilities, values known by digest, and actors. `Source`, `Name` and `world` are a library.
