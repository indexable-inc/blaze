---
status: current
summary: "Run cells, follow events or ask about packages over stdin and stdout."
---
# Blaze sessions

## Run cells

On Apple silicon Macs, `blaze session` reads one JSON request per line on stdin
and writes one event per line on stdout. A newline completes a message. Discard
a partial last line after a crash. Close stdin to drain outstanding requests.

```json
{"Cell":{"by":"alice","source":"1 + 1"}}
```

See the [requests](../packages/session/samples/requests.jsonl) and
[events](../packages/session/samples/events.jsonl). To share the stream, start
`blaze session --session demo`. While it runs, `blaze session --session demo --attach`
reads the same events from the beginning and follows new ones. The reader cannot
send cells. The writer stores events under `~/.blaze/session` until normal exit.

Each `Cell` starts with `Started`. Join `Output.bytes` by byte offset within each
stream before decoding text. An output chunk may split a character. The session
reports standard library operations when the guest returns. A crash can lose
those records. `Ended` closes the request.

To read the second item of a saved list from cell 1, send

```json
{"Sample":{"cell":1,"ask":{"path":[{"Item":1}],"skip":0,"items":10,"text":64,"depth":3}}}
```

A wrong step gives `InvalidStep`. A missing result gives a problem. `Undo`
takes the number of the most recent committed cell. `Stop` targets the running
cell and has no separate reply.

## Ask Blaze about packages

The length-prefixed protocol moved to `--project`.
Start `blaze session --project` in the directory where you would run the commands.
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
