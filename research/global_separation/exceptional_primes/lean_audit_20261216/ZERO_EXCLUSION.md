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
