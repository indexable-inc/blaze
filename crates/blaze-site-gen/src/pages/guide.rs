//! Project setup, diagnostics and worktree reuse on the homepage.

use blaze_own::{Alloc, String as OwnString};

use crate::html::write_href;
use crate::schema::Served;

pub(super) fn write_why<'a>(out: &mut OwnString<Alloc<'a>>, served: Served) {
    out.push_str(r#"<div class="guide">
<section id="why" class="guide-step guide-why" aria-labelledby="guide-rust">
  <div class="guide-copy">
    <h2 id="guide-rust">Why Rust for AI agents?</h2>
    <p>Rust compiles to fast native code. When an agent changes an API, the compiler flags calls that no longer match. Blaze shortens the wait between edits.</p>
  </div>
  <table class="toolchains" aria-labelledby="guide-rust">
    <caption>On Helix, Blaze rebuilt a one-function edit <strong>83× faster</strong> than Cargo, comparing median warm rebuild times. <a href=""#);
    write_href(out, served, "#proof");
    out.push_str(r#"">See all six benchmarks <span aria-hidden="true">→</span></a></caption>
    <thead>
      <tr><th scope="col">Toolchain</th><th scope="col">After an edit</th><th scope="col">Before you run</th><th scope="col">At runtime</th></tr>
    </thead>
    <tbody>
      <tr>
        <th scope="row">Python</th>
        <td><span aria-hidden="true">After an edit</span><div>Run directly</div></td>
        <td><span aria-hidden="true">Before you run</span><div>Optional type checker</div></td>
        <td><span aria-hidden="true">At runtime</span><div>Interpreter by default</div></td>
      </tr>
      <tr>
        <th scope="row">TypeScript</th>
        <td><span aria-hidden="true">After an edit</span><div>Transpile or strip types</div></td>
        <td><span aria-hidden="true">Before you run</span><div>TypeScript checker</div></td>
        <td><span aria-hidden="true">At runtime</span><div>JavaScript engine</div></td>
      </tr>
      <tr>
        <th scope="row">Go</th>
        <td><span aria-hidden="true">After an edit</span><div>Rebuild changed packages and dependents</div></td>
        <td><span aria-hidden="true">Before you run</span><div>Static types</div></td>
        <td><span aria-hidden="true">At runtime</span><div>Native code with GC</div></td>
      </tr>
      <tr>
        <th scope="row">Rust + Cargo</th>
        <td><span aria-hidden="true">After an edit</span><div><strong>6.84 s</strong> on Helix</div></td>
        <td><span aria-hidden="true">Before you run</span><div>Types, ownership and borrowing</div></td>
        <td><span aria-hidden="true">At runtime</span><div>Native code without GC</div></td>
      </tr>
      <tr class="toolchain-blaze">
        <th scope="row">Rust + Blaze <svg aria-hidden="true" width="24" height="24" shape-rendering="crispEdges"><use href=""#);
    write_href(out, served, "#px-flame");
    out.push_str(r#""/></svg></th>
        <td><span aria-hidden="true">After an edit</span><div><strong>82 ms</strong> on Helix</div></td>
        <td><span aria-hidden="true">Before you run</span><div>Types, ownership and borrowing</div></td>
        <td><span aria-hidden="true">At runtime</span><div>Native code without GC</div></td>
      </tr>
    </tbody>
  </table>
  <div class="guide-copy rust-or-go">
    <p><strong>When would you choose Rust over Go?</strong></p>
    <div>
      <p>Go and Rust both compile to native code. When a service creates lots of short-lived objects, Go’s garbage collector (GC) can use CPU time that would otherwise go toward serving requests. Rust gives you control over when memory is released without a garbage collector.</p>
      <p>Safe Rust also rules out data races at compile time. Go’s race detector can catch them on code paths you run.</p>
    </div>
  </div>
</section>
</div>
"#);
}

pub(super) fn write_guide<'a>(out: &mut OwnString<Alloc<'a>>, served: Served) {
    out.push_str(r#"<div class="guide">
<section id="disk" class="guide-step" aria-labelledby="guide-cache">
  <div class="guide-copy">
    <h2 id="guide-cache">Run agents in parallel without duplicating builds.</h2>
    <p>One agent adds search. Another builds a CSV export. Each works on its own branch in a separate Git worktree, but both need the same function to read a row of data.</p>
    <p>Blaze shares compiled code through <code>~/.blaze/store</code>. When the inputs match, a new worktree can reuse the compiled <code>read_row()</code> function. That saves startup time and disk space compared with rebuilding it in each worktree’s <code>target/</code> directory.</p>
    <details class="fix-config">
      <summary>How Blaze builds your project</summary>
      <p>Blaze reads <code>Cargo.toml</code> to map dependencies, checks types and borrows, and runs your tests. Its own optimizer and native code generator turn Rust into machine code without LLVM.</p>
      <p>Local builds use just-in-time compilation by default. Blaze compiles functions as they’re called and saves the results for later runs.</p>
      <p>Run <code>blaze gc --dry-run</code> to see how much disk space cleanup could reclaim. This command deletes nothing.</p>
    </details>
    <a class="guide-link" href=""#);
    write_href(out, served, "/paper.pdf");
    out.push_str(r#"">Our philosophy (one-page PDF)</a>
  </div>
  <figure class="store-map">
    <figcaption>What the branches share <span>Schematic</span></figcaption>
    <div class="store-grid" aria-hidden="true">
      <div class="store-folder"><svg viewBox="0 0 16 12" width="32" height="24"><path fill="currentColor" d="M1 0H6V1H7V2H15V3H16V11H15V12H1V11H0V1H1Z"/><path fill="sienna" d="M1 3H15V6H1Z"/><path fill="wheat" d="M2 4H14V7H2Z"/><path fill="currentColor" d="M1 6H15V10H1Z"/><path fill="peru" d="M1 10H15V11H1Z"/></svg>search</div>
      <div class="store-folder"><svg viewBox="0 0 16 12" width="32" height="24"><path fill="currentColor" d="M1 0H6V1H7V2H15V3H16V11H15V12H1V11H0V1H1Z"/><path fill="sienna" d="M1 3H15V6H1Z"/><path fill="wheat" d="M2 4H14V7H2Z"/><path fill="currentColor" d="M1 6H15V10H1Z"/><path fill="peru" d="M1 10H15V11H1Z"/></svg>export</div>
      <span class="store-tile">find()</span>
      <span class="store-tile store-new">to_csv()</span>
      <svg class="store-lines" viewBox="0 0 300 110" preserveAspectRatio="none" fill="none">
        <path d="M15 0V84H50V110"/>
        <path class="store-new" d="M285 0V84H250V110"/>
        <path class="store-same" d="M84 38V74H216V38M150 74V110"/>
        <path class="store-same" d="M146 70H154V78H146Z" fill="currentColor" stroke="none"/>
      </svg>
      <span class="store-tile store-same">read_row()</span>
      <span class="store-tile store-same">read_row()</span>
      <div class="store-vault">
        <span>Search<br>find</span>
        <span class="store-same">Shared<br>read_row</span>
        <span class="store-new">Export<br>to_csv</span>
        <code><svg viewBox="0 0 16 14" width="32" height="28"><path fill="currentColor" d="M1 0H15V1H16V6H15V8H16V13H15V14H1V13H0V8H1V6H0V1H1Z"/><path fill="darkslategray" d="M1 2H15V6H1ZM1 9H15V13H1Z"/><path fill="wheat" d="M2 3H4V5H2ZM2 10H4V12H2Z"/><path fill="currentColor" d="M6 3H14V4H6ZM6 10H14V11H6Z"/></svg>~/.blaze/store</code>
      </div>
    </div>
  </figure>
</section>
<section id="diagnostics" class="guide-step guide-agent" aria-labelledby="guide-diagnostics">
  <div class="guide-copy">
    <h2 id="guide-diagnostics">Replay the failure.</h2>
    <p>A test fails once in CI, then passes on every retry. How does your agent know whether its fix worked?</p>
    <p>With deterministic simulation testing (DST), Blaze can inject delays, I/O errors and power cuts into tests. Each seed picks a sequence of events.</p>
    <p>Blaze reruns the first failing seed and checks that the result and event trace match. After the fix, run the same test with <code>BLAZE_SIM_SEED</code> set to that seed.</p>
    <details class="fix-config">
      <summary>What can Blaze check before a test runs?</summary>
      <p>Give a report generator read-only access to a directory. The compiler rejects writes through that handle.</p>
      <p>For a countdown, <code>requires</code> says the elapsed time can’t exceed the time left. Under that assumption, <code>blaze prove</code> can verify that the timer never increases (<code>ensures</code>).</p>
    </details>
  </div>
  <div class="guide-replay">
    <h3>A power cut during a save</h3>
    <ol class="guide-rules">
      <li>
        <strong>Write the new value.</strong>
        <p>A counter goes from 7 to 8. The program writes 8, then marks it as saved in a second file. The first write is still buffered.</p>
      </li>
      <li>
        <strong>Lose power.</strong>
        <p>The commit marker reaches disk first. After a restart, the marker says 8 but the counter still reads 7.</p>
      </li>
      <li>
        <strong>Replay after the fix.</strong>
        <p>Sync the counter to disk before writing the marker. Rerun the failing seed and check that the counter never falls behind the marker.</p>
      </li>
    </ol>
  </div>
</section>
</div>
"#);
}

pub(super) fn write_setup<'a>(out: &mut OwnString<Alloc<'a>>, served: Served) {
    out.push_str(r#"<div class="guide">
<section id="drop-in" class="guide-step" aria-labelledby="guide-project">
  <div class="guide-copy" id="views">
    <h2 id="guide-project">Try Blaze in your project.</h2>
    <p>After installing Blaze, open a terminal in the directory containing your Rust project’s <code>Cargo.toml</code>.</p>
    <p>Blaze can reuse passing results when test inputs haven’t changed. To rerun every selected test, use <code>blaze test -- --run-all</code>.</p>
    <a href=""#);
    write_href(out, served, "/install");
    out.push_str(r#"" class="guide-link">Install guide and platforms</a>
  </div>
  <ol class="guide-commands" aria-label="First three commands">
    <li>Check the project for type errors.<code>blaze check</code></li>
    <li>Run the tests before you edit.<code>blaze test</code></li>
    <li>Change one function, then test again.<code>blaze test</code></li>
  </ol>
</section>
</div>
"#);
}
