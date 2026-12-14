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
