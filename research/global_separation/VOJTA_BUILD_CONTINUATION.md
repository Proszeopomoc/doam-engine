# Solver continuation checkpoint, 2026-12-14

Same Vojta prescribed-cut route; original Q(i) toric payload
unchanged (epsilon=1/2, C=-1). No extra prime search, no new
mathematical assumptions and no change of the intended route.

Rational coordinates: strict CI 49394387873 job 152026910385
on 06a2e1ca37bea4b563a956eeb08466843632da2f, 9/9 PASS.
All reports only standard axioms; no sorryAx/native_decide.
This completes the exact arithmetic module, not full Encoded.

Toric Vojta CI 49389365892 job 152009030371:
the concrete payload type-check passed and the partial
dependency cache effective-vojta-linux-v4341-0a7d702-d13f23b-toric-problem-v1
was saved. Build of Main advanced to the reported 4631/4653
build jobs (dynamic denominator, not a percent-complete estimate).
Runner shutdown exit 143 at 21:16:28 UTC; no cut evaluated,
no output from the bounded probe, no successful Main build.

The revised same workflow restores prior checkpoints and builds
Main in up to three six-minute slices, saving an immutable cache
after each completed or controlled-timeout slice. If all slices
end without completion, exit 75 and label CHECKPOINT_ONLY. A
non-timeout build error is not suppressed. No probe runs unless
Main builds successfully. The exact upstream pin, Mathlib and Lean
versions, payload and decoder remain unchanged. The full cache
is saved only after successful compilation. The shorter slices
are a resource-management change, not a workaround for theorem
errors; the first prior runner shutdown had lost the later build
progress because there was no intervening cache save.

Added explicit #print axioms of algorithms_correct and
prescribed_correct, plus strict audit of these and config_checked.
The audit requires exactly the three named reports, permits only
propext, Classical.choice, Quot.sound, rejects missing/duplicate
reports and extra axioms. Synthetic self-tests passed; no
upstream theorem audit result is claimed yet. Candidate cut
must still pass decoder and mandatory-point checks; even that
does not replace full geometric Problem.Encoded or correctness.
No cut or global nonvanishing proof obtained.

Hashes:
- ToricRationalCore.lean: c2c0a5533d2a4bb823391667378e9fcfea357762f48dd6ecd2a65dc15a88b08c
- ToricVojtaProbe.lean: 0eb78d9e5f96c059f5a88c00ed15377a54986434adc2208bf023e8e65d629517
- audit_vojta_probe.py: c3fb6531bd7d4eea2fa165680adc23e4fb357665ad735654b8adb72fd620dd9f
- .github/workflows/toric-vojta.yml: 70bd2016f95de446508019bc6a0309dadfefb5a11f6bedf1617a14a91f8b860c

## Stale concurrency recovery

Run 49389365892 retained in_progress after runner shutdown.
Normal and force cancellation accepted by GitHub but status
remained unchanged. Pending replacement 49395630989 cancellation
requested to avoid duplicate builds. Changed only concurrency
namespace to recovery-v2. Saved problem cache verified via gh.
Same pinned solver, concrete input, sliced build and audit.
No mathematical result or actual cut claimed.

## 2026-12-15 cache selection correction

Attempt 2 of 49397330919 restored the exact old problem-v1
fallback instead of the newest slice, despite the order of
restore keys. Counts 188/287/377 (previous 180/275/370).
Exit 75 checkpoint-only; no solver probe. Cache 12132766151
(slice-49397330919-2-3, 97.66 MiB) confirmed present. Removed
the obsolete exact problem-v1 restore fallback, retaining
latest slice prefix and explicit 377-module checkpoint key.
Added fail-closed recovered module count >=377 before build.
No mathematical source changed. No solver result claimed.

## 2026-12-15 second continuation checkpoint

CI 49481422224 job 152325593312 restored exactly 377 OAI
modules, compiled five more, including Geo.Log.Space (165s),
and saved 382 modules in cache 12149443949,
slice-49481422224-1-1 (98.95 MiB). Second slice interrupted
by runner shutdown exit 143; no probe. Removed old exact
slice fallback, keeping newest slice prefix and full-build
cache. Require at least 382 restored modules. First slice
now 540s to allow longer individual module elaboration;
other slices unchanged. This may improve progress but is
not a guarantee against runner termination. Build job counts
are dynamic, not a percent-complete estimate. No new math.
