//! Compare the work needed for one common function across agent worktrees.

use blaze_own::{Alloc, String as OwnString};

pub(super) fn write<'a>(out: &mut OwnString<Alloc<'a>>) {
    out.push_str(r##"<section class="throughput" id="instant" aria-labelledby="throughput-heading">
  <div class="tp-copy">
    <span class="tp-why">Why Blaze?</span>
    <h2 id="throughput-heading">Can your builds keep up?</h2>
    <p class="tp-lead">A hundred agents can write code in parallel. Every change still needs to be compiled, checked, and tested.</p>
    <p>Blaze shares compiled functions across worktrees and tracks which checks and tests depend on each change. That leaves more of your machine free to verify the next batch of changes.</p>
    <a class="tp-try" href="#disk">See how agents share code</a>
  </div>
  <fieldset class="tp-board">
    <legend>Agents working in parallel</legend>
    <input type="radio" name="agents" id="tp-one" aria-describedby="tp-single">
    <input type="radio" name="agents" id="tp-ten" aria-describedby="tp-team">
    <input type="radio" name="agents" id="tp-hundred" aria-describedby="tp-fleet" checked>
    <div class="tp-controls">
      <label for="tp-one">1 agent</label>
      <label for="tp-ten">10 agents</label>
      <label for="tp-hundred">100 agents</label>
    </div>
    <p class="tp-example">Example · All caches start empty. One agent finishes compiling <code>read_row()</code> before the others need it with identical inputs.</p>
    <div class="tp-grids" aria-hidden="true">
      <div>Separate caches</div><div>Blaze shared store</div>"##);
    for class in ["tp-private", "tp-shared"] {
        out.push_str("<div class=\"");
        out.push_str(class);
        out.push_str("\">");
        for _ in 0..100 {
            out.push_str("<i></i>");
        }
        out.push_str("</div>");
    }
    out.push_str(r#"</div>
    <div class="tp-key" aria-hidden="true"><span>Compile</span><span>Reuse</span></div>
    <div class="tp-results" aria-live="polite" aria-atomic="true">
      <p id="tp-single">1 compile either way<span>The first agent compiles the function and saves it for the next agent.</span></p>
      <p id="tp-team">10 compiles → 1 compile<span>With separate caches, all 10 agents compile the function. With Blaze, 9 can reuse the first result.</span></p>
      <p id="tp-fleet">100 compiles → 1 compile<span>With separate caches, all 100 agents compile the function. With Blaze, 99 can reuse the first result.</span></p>
    </div>
  </fieldset>
</section>"#);
}
