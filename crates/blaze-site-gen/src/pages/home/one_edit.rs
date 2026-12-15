//! Interactive test dependencies for one edit.

use blaze_own::{Alloc, String as OwnString};

pub(super) fn write<'a>(out: &mut OwnString<Alloc<'a>>) {
    out.push_str(r##"<section class="one-edit" id="instant" aria-labelledby="edit-heading">
  <div class="oe-copy">
    <span class="oe-why">Why Blaze?</span>
    <h2 id="edit-heading">Make every change cheap.</h2>
    <p class="oe-lead">An agent may try several fixes before one passes. Waiting for the same tests on every attempt adds up.</p>
    <p>Blaze tracks which checks and tests depend on each function. When a function changes, Blaze reruns the affected tests and reuses results that are still valid.</p>
    <a class="oe-try" href="#disk">See what two agents can share</a>
  </div>
  <fieldset class="oe-board">
    <legend>Choose an edit in <code>game.rs</code></legend>
    <input type="radio" name="furnace-edit" id="oe-wood" aria-describedby="oe-wood-result">
    <input type="radio" name="furnace-edit" id="oe-burn" aria-describedby="oe-burn-result" checked>
    <input type="radio" name="furnace-edit" id="oe-fmt" aria-describedby="oe-fmt-result">
    <div class="oe-cols" aria-hidden="true"><span>Edit</span><span>Callers</span><span>Tests</span></div>
    <div class="oe-track">
      <svg viewBox="0 0 300 180" preserveAspectRatio="none" aria-hidden="true">
        <path class="oe-wood" d="M50 30H260M100 30H113V60H156V90"/>
        <path class="oe-burn" d="M50 90H156"/>
        <path class="oe-wood oe-burn" d="M156 90H260M156 90V150"/>
        <path class="oe-fmt" d="M50 150H156"/>
        <path class="oe-wood oe-burn oe-fmt" d="M156 150H260"/>
      </svg>
      <label for="oe-wood">wood_kind</label>
      <span class="oe-wood">regrow</span><span class="oe-wood">regrow_ok</span>
      <label for="oe-burn">burn_time</label>
      <span class="oe-wood oe-burn">furnace</span><span class="oe-wood oe-burn">flame_ok</span>
      <label for="oe-fmt">clock_fmt</label>
      <span class="oe-wood oe-burn oe-fmt">hud_time</span><span class="oe-wood oe-burn oe-fmt">timer_ok</span>
    </div>
    <div class="oe-results" aria-live="polite" aria-atomic="true">
      <p id="oe-wood-result">3 tests rerun · 0 cached<span>The type of wood affects both tree regrowth and the time a log burns.</span></p>
      <p id="oe-burn-result">2 tests rerun · 1 cached<span>The timer counts down until the fire goes out. The trees grow back as before.</span></p>
      <p id="oe-fmt-result">1 test reruns · 2 cached<span>Only the timer display changes. The log still burns for the same duration.</span></p>
    </div>
  </fieldset>
</section>"##);
}
