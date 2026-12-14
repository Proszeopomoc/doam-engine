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
