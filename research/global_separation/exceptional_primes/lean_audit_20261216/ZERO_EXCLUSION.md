# Zero to least-divisor exclusion
Lean 4.34.1, from this directory with LEAN_PATH including the current directory:
    lean -o ZeroPhase.olean ZeroPhase.lean
    lean -o PhaseAudit.olean PhaseAudit.lean
    lean -o PhaseBridge.olean PhaseBridge.lean
    lean ZeroExclusion.lean

PhaseBridge reuses the generated list and width from PhaseAudit. It recomputes
the scan using the same signed Gaussian arithmetic as ZeroPhase. It checks both
orbit returns and filters by gcd(d,749) with d the phase width.
exclude_audited applies whenever this test passes. zero_excludes_list starts
only from hard n = 0 and rules out every list member as the least divisor >1
of w where n=4+240*w. Native checks trust the Lean compiler. No JSON input.
This does not prove a global nonzero theorem, certify the million archive,
or establish completeness of the sieve against a separate prime predicate.

## Orbit67
After the preceding build, run lean -o ZeroExclusion.olean ZeroExclusion.lean
then lean Orbit67.lean with the same LEAN_PATH.
phase_escape.py from global_separation discovers the first surviving unit phase
in the split-prime search after 1002569. The archive is used for diagnostics only.
For 1002857, width 125357 is coprime to 749. Index 117237 gives n mod 67 = 33.
Orbit67.old_fails checks failure of the previous audit. Orbit67.forced derives
n mod 67 = 19 via 11 and 17. Orbit67.excluded checks every phase and proves
that 1002857 cannot divide w at a zero, even without minimality. No global claim.
