# Pinned EffectiveABC integration — 2026-12-13

Research status: adapter written; full kernel verification NOT yet complete.

- Pinned OpenAI source commit: 0a7d702ba75db81ba09de7600adeefcd637588c1.
- Lean: 4.34.1; Mathlib: d13f23b723b8a846827a245b89c10fc7d3f11612.
- Source: https://math.mit.edu/~drew/abc/ (independent verification).
- The actual solution Main.lean and Statement.lean were read from the pinned
  Git object store. The target log_radical_bound signature matches the
  checked statement on the MIT report.
- prepare_abc.py extracted 569 modules, with SHA256 manifest, into
  D:\DOAM_ABC_BUILD from the Git objects in D:\DOAM_ABC_PINNED.
  Only Lean and Mathlib imports are external. Extraction exited 0.
  A full worktree checkout was intentionally interrupted after download
  (223487 files total); extraction reads pinned blobs, not that incomplete
  checkout. The source manifest records the exact 569 files.
- EffectiveABCAdapter.lean contains the proposed adapter, instantiating
  RadicalLaws from Mathlib, converting log_radical_bound into the integer
  inequality, and composing with hard_upper_from_abc. Its final theorem
  has no explicit ABC or radical-law hypotheses. It is UNVERIFIED until
  it compiles and its axiom dependencies are checked.
- The separate GitHub Actions workflow effective-abc.yml builds the pinned
  dependency closure and the bridge. It does not modify stable main.
- HardCRTCore.lean is a work-in-progress proof of the recurrence period
  and modulo-48 gate. Local attempts did not complete successfully:
  the original HardABCBridge exported successfully but importing the
  core Lean server .olean.private file failed; a combined-file invocation
  also crashed (Windows exit -1073740791). Neither establishes a proof
  failure in the mathematics, but neither establishes PASS. This draft
  is not part of the checked chain.

No further numerical scans. No new bound claimed. Existing verified
HardABCBridge.lean is unmodified. Full CRT reflection remains open.
