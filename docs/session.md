---
status: current
summary: "Ask one Blaze process about packages over stdin and stdout."
---
# Ask Blaze about packages

Start `blaze session` in the directory where you would run the commands.
Send requests on stdin. Blaze answers in order on stdout. Close stdin after
the last request and wait for exit status 0.

Prefix each request with its byte length as a four-byte unsigned little-endian
integer. The next bytes are one UTF-8 JSON object, at most 1 MiB.

```json
{"id":1,"question":"world","args":[".","--both"]}
```

Choose an unsigned 64-bit `id`. Use `world`, `check` or `test` and pass the
native command's remaining words as strings in `args` (default `[]`).
For example, use `["--fresh","."]` for a fresh check. Test programs see EOF
on stdin. They run in the same sandbox and use the same records of passed
tests as `blaze test`.

Read one JSON header with the same length prefix. For example, a clean
check can return

```json
{"id":1,"status":0,"parts":[{"kind":"stdout","length":0},{"kind":"stderr","length":0}]}
```

Read exactly `length` bytes per part in order, without prefixes or separators.
The parts hold the command's output and diagnostics. The status is its exit
code. Drain the process's own stderr separately for crashes and optional
`BLAZE_TIMES` traces.

An unknown question returns status 1. Invalid JSON or a malformed request
returns status 1 with a null id. A short or oversized frame ends the session
with a diagnostic. A failed compiler safety check also ends the process.
Discard any incomplete reply and treat unanswered requests as unfinished.
