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
## Direct phase formula
Build ZeroPhase.olean as above, then lean OrbitFormula.lean. No other project imports.
The fastG routine is adapted from FastModCore.lean. merge proves compatibility via lcm.
predict derives n mod p from n mod L when both bases return to 1 after L steps
modulo p. It does not require L to be the minimal period.
For a zero, n mod 3500640 = 3271924 gives n mod 1871 = 1758 and n mod 67 = 19
(using period 4488 for 67). Together with n mod 8 = 4 this gives n mod 1002856
= 978420. Evaluating the two powers at this single index gives n mod 1002857
= 80108. Thus 1002857 cannot divide w. No enumeration of the 125357 phases,
no archive input and no minimality hypothesis. Native computations trust Lean's compiler.
The formula does not imply a nonhit for every prime.

## Batch exclusion
Run orbit_batch.py from global_separation with SymPy to reproduce BatchNumbers.lean.
With ZeroPhase and OrbitFormula built and LEAN_PATH including the audit directory,
run lean -o BatchNumbers.olean BatchNumbers.lean then lean Batch.lean.
Lean checks 276 distinct factors, 159 above one million, the product M, both
periods, the predicted residue and the gcd certificate. SymPy supplies primality
classification only. The proof does not require primality. The batch is sparse.

## Second batch
Run next_orbit.py in global_separation with SymPy. In the audit directory with
LEAN_PATH including the current directory and previous dependencies built, run
lean -o Batch.olean Batch.lean
lean -o NextNumbers.olean NextNumbers.lean
lean NextOrbit.lean

L has exactly five factors of 2 counted with multiplicity. For every odd k,
(8+i)^(L*k) is -1 modulo 193. The previous period cannot be extended by odd
multipliers alone to cover this prime. Reuse 7 from Batch and lift 32 to 64.
The new common period 14L yields a second product with 409 additional factors.
Lean checks disjointness, counts, both returns and gcd exclusion. SymPy selects
primes. No claim of global coverage or nonhit for arbitrary future products.

## Growth schedule
Build NextOrbit.olean and run lean Growth.lean with the same LEAN_PATH.
L(k) = 6161168510199743040 * k!. both proves divisibility by p-1 and
(p-1)(p+1) by stage p-1 for odd p >= 5. test transfers a known phase
when both return identities are certified. The schedule alone does not
supply residues or prove those returns. update reduces gcd propagation
to a single new factor. least identifies the first failing factor under
the zero assumption. No universal exclusion follows.

## Local test limitation
Build Growth.olean then run lean Reach.lean. reach.py is discovery only.
For the explicit w, P is its least divisor >1. The seed residue, mod 749
and both previous gcd exclusions hold. hard n is divisible by P but nonzero.
The forced smaller residue modulo 250837 fails. A separate derivation via
31,373,1493,20903,250837 proves P cannot divide w at any actual zero.
This refutes sufficiency of the listed local checks, not the full recursive test.

## Binary orbit criterion
With ZeroPhase.olean and OrbitFormula.olean built, run lean BinaryOrbit.lean.
D(k)=4*2^k. digit is the full least nonnegative representative, starting at 0.
The two fourth powers equal 1 modulo 8. Squaring lifts the congruence, so
a zero n forces digit(k)=n mod D(k). Conversely eventual constancy at n
forces hard n divisible by a modulus larger than its absolute value.
global_iff and unique use only propext, Classical.choice and Quot.sound.
The independent pause example uses native_decide. A finite plateau is insufficient.
Unboundedly late changes remain unproved. No global exclusion is claimed.
