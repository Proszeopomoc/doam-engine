# Decision: return to the original orbital upper-bound route

2026-12-14. Scope: ONLY SKOLEM Tool "New Hard order-6 (non-simple)".
Initial terms: 76,499,4134,37393,228720,1799543.
This is not the earlier solved Former Hard instance.

## Preserved baseline
- Galois/Mahler bridge: commit 47d254dad584cb37f804249bf16e82c5c91ce92a,
  CI 49266074202, 121/121 standard-axiom audit PASS.
  Exactly one 7-adic zero exists; its irrationality is equivalent to global
  nonvanishing. Irrationality is not proved.
- Independent arithmetic lower cutoff L=r+256M, 11370 digits,
  floor(log2 L)=37767. ConcreteArchiveNative uses compiler-trusted
  native_decide checks; not a standard-axiom-only certificate.
- Integer EffectiveABC upper bound: the documented tower upper cutoff
  2^(2^(3*2^27960000)), still far above L.
- Gaussian ABC and Vojta closing criteria remain conditional on a numerical
  constant or a certified exceptional polynomial. Do not equate existence
  of such a constant with a numerical bound.
- The all-moduli obstruction is recorded in UPPER_ROUTES.md and in the
  separate LocalGlobalObstruction candidate. It is not a new task here.
  No further CRT scans or generalization to other recurrences.

The standard approaches have reduced the problem to a difficult final
estimate, not solved the global nonvanishing claim. Retain all artifacts.
Return to the user's original orbital construction rather than expanding
the standard-method formalization.

## Exact orbital target
Write n=2k (all zeros are even), a=(2-i)^n, b=(3+2i)^n,
D=34a+(4-i)conj(a), W=Db, x=Re(W).
The existing Lean theorem hard_even gives u(2k)=2k+2x.
Put X=a/conj(a), Y=b/conj(b). The polynomial
P(X,Y)=34XY+(4+i)X+(4-i)Y+34
satisfies P(X,Y)*conj(a)*conj(b)=W+conj(W)=2x.
Thus |P(X,Y)|=2|x|/65^k exactly.

A zero requires x=-k, and hence |P|=2k/65^k.
The elementary fixed-target chord separation and integer x != 0
do not establish separation from this moving target.

## Minimal new Lean experiment
Do not require a polynomial lower bound or a full irrationality theorem.
It suffices to establish the much weaker exponential estimate
  |P(X_(2k),Y_(2k))| >= 8^(-2k),
equivalently 2*64^k*|x| >= 65^k, on the surviving tail.
Since 2*k*64^k < 65^k for k>=1024, it excludes every zero on that
tail. This is a sufficient criterion, not a claimed inequality for the
actual orbit. The exact integer version avoids logarithms, analytic
approximations, or expanding huge indices.
The new OrbitalUpperProbe.lean tests only the closing implication and
the required arithmetic margin. The open task is to prove the orbital
estimate using the actual joint rotation and moving-center operator.
If it holds from a cutoff at most L/2 in the half-index, the archived
lower cutoff closes the remaining interval (subject to its recorded
verification caveat).

No other sequence, global Skolem conjecture, or new engine is in scope.
Do not declare the upper bound proved unless the separation estimate
itself is proved without additional assumptions.


## Direct inverse-operator checkpoint (2026-12-14)

OrbitalUpperProbe.lean: CI 49276347850, ORBITAL AXIOM AUDIT 4/4 PASS.
The base-8 separation criterion is conditional; OrbitalGap is not proved.

Recovered the earlier exact inverse construction in
Proszeopomoc/skolem-new-hard-order6, audits/20261213_lean4_hard6_inverse_coordinate,
inverse_phase_selector, boolean_reduction and shifted_inverse_operator.
In the last path these suffixes have the same audits/20261213_lean4_hard6_
prefix. Their archived Lean results already establish the inverse readout,
its norm/phase selector and the rigidity of universal affine reflections.
Do not re-formalize these statements.

The previous solved sequence uses a common 23-adic axis on n=12 mod24.
For the present n=4 mod48, A^528=B^528=1 mod23. Checking the 11 states
n=4+48j, 0<=j<11, gives Re(B^n)=0 in 11/11 cases and Re(A^n)=0 in 0/11.
The full correction modulo23 is respectively
4,18,12,8,13,1,16,3,2,9,6. All are nonzero.
Thus the old common-axis separator is unavailable; a putative zero must
have n not divisible by23. This is a finite exact arithmetic observation,
not a new lower cutoff or a new all-index nonvanishing theorem.

Independent exact inverse-coordinate diagnostic: all 105 indices
n=4+48j, 0<=j<=104 (n<=4996). For each, construct p+iq=conj(V)^n,
M=13^n, x=-n/2, centered y=x*q*p^(-1) mod M, C=(x+iy)/(p+iq),
T(C)=34 conj(C)-(4-i)C, and coordinatewise quotient z=floor(T(C)/1139).
Check integrality of C, the exact residual relation
Im(T(C))=38 Re(T(C)) mod1139, and the archived selector versus the
original recurrence. All checks passed. The norm N(z) was >5^n at
104 indices, <5^n at one, equal at none. All 105 also pass the base-8
gap. This is finite diagnostic evidence only and does not address the
surviving astronomical tail. No new numerical cutoff follows.

Conclusion: the exact inverse operator reconstructs a unique candidate
at a given n; the remaining issue is to exclude the inverse norm equality
on the surviving tail, or directly prove OrbitalGap. The verified affine
rigidity result rules out obtaining an independent constraint just by
adding further universal linear reflections. It does not rule out a
new nonlinear orbit-specific argument. Preserve scope; no new Lean
modules added in this checkpoint and no claim of an unconditional upper
bound.


## Return to the cyclotomic–orbital bridge (2026-12-14)

The owner's screenshots of the earlier 42-theorem phase refer to the
same New Hard order-six instance. The authoritative later version is
research/global_separation/GaloisTraceCandidate.lean, 2854 lines at
commit 47d254dad584cb37f804249bf16e82c5c91ce92a, blob
f723bbb3f6b5f9ddc0fa82310e06c17d96e93581. CI 49266074202,
job 151572024492, independently re-read: 121/121 PASS, one axiom-free
theorem, no sorryAx and only standard Lean axioms for the others.
Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.

The strongest relevant checked statements are:
- hard_mahler_power and hard_mahler_no_nonintegral_zero;
- hard_mahler_positive_integer_zero and hard_mahler_integer_mod48;
- hard_mahler_rational_index_reduction and hard_mahler_rational_zero_iff;
- hard_mahler_exists_unique_zero and hard_C7_concrete_reduction.

All intermediate obligations visible in the screenshots have therefore
been discharged. Continue from these statements, not from the old
42-theorem version or the unintegrated publication snapshot.

Reason for the return: the 7-adic reduction eliminates every spurious
rational candidate and isolates a single possible natural index on
n = 100 mod 336. The inverse-orbital construction supplies exact
geometric constraints at that index. We should use the two together,
rather than restart the standard methods, CRT scans, or affine inverse
reconstruction.

Important limit: when the root is rational the surviving index has
n=4+48k. The interpolated terms are then exactly lambda_j^n; the
cyclotomic twists are 1. Thus the original nonintegral Galois-trace
contradiction is unavailable in this positive integer branch. The
remaining issue is a genuine nonlinear orbital separation, not another
field embedding, convergence proof, or nontrivial twist elimination.

Next minimal Lean bridge: from a rational root derive the individual
untwisted exponentials and the exact joint orbital target
Re(den(U^n)*V^n) = -n/2. This only connects already-verified results;
it does not assert nonvanishing or an upper cutoff. The actual
separation estimate must still be established, without new axioms.
The earlier 4/4 OrbitalUpperProbe criterion is retained unmodified.

Literature cross-check: Bacik et al., On the p-adic Skolem Problem,
STACS 2026, section 4.1 and introduction, explicitly distinguish
isolating a p-adic zero from deciding rationality. Bilu's four-distinct-
root result (arXiv:2501.16290v2, Theorems 1.4 and 1.6) does not directly
apply: our recurrence has five distinct roots (including 1 with
multiplicity two), four archimedean dominant roots and three dominant
roots at each place above 5 or 13. The remaining polynomial term n
cannot be dropped from the local dominant sum.
No external theorem is imported as an assumption.


## Verified cyclotomic–orbital bridge and doubling test

Commit 97d2500d3370b06bd22ebb5909543eedde58149f; CI 49280578610,
job 151622028280: EXPLICIT AXIOM AUDIT 122/122 PASS.
hard_rational_root_orbital_target uses only propext, Classical.choice,
Quot.sound. Companion CI 49280578733: Python and Lean both PASS.

Attempt: exploit n=100 mod336, hence n=4l, and halve the exponent
before the nonlinear orbital update. Set m=n/2, R=65^m,
x+iy=(8+i)^m, s+it=(-4+7i)^m. Then
x^2+y^2=s^2+t^2=R and exact complex squaring gives
u(n)=4*(l+34*x^2+4*s^2-s*t-19*R).
At a zero this is an inhomogeneous quadratic constraint, not a
zero at m. Since m=50 mod168, m cannot satisfy the ordinary
mod48 zero gate. No implication u(n)=0 => u(m)=0 is established.

Exact integer diagnostic (binary Gaussian powering):
100 indices n=100+336*j, j=0..99, n<=33364.
All norm and quadratic identities verified. Sign pairs
(sign u(m), sign u(n)): (++):25, (--):24, (-+):25, (+-):26.
Witness indices respectively 100,436,1780,4468.
All 100 satisfy |u(n)-n|*64^m >=65^m, the base-8 gap.
This finite test does not prove that inequality on the infinite tail;
all tested n are already below the archived lower cutoff.
No sign-preservation rule, no unconditional upper bound, and no
new Lean theorem is claimed from the doubling test.
Keep the 122-theorem checkpoint unchanged. Any further proof
must supply a genuinely independent quantitative restriction on the
actual powers, beyond equal radii, squaring, and untwisted Galois
conjugation. Do not recast another equivalent zero equation as progress.
