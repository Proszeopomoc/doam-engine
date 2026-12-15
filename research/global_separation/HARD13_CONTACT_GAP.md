# Exponential separation for New Hard order 6 (2026-12-15)

Scope: the original sequence only. No engine changes, no new CRT
prime or digit tables, no finite search for zeros.

u(n)=n+68 Re((8+i)^n)+2 Re((4+i)*(-4+7i)^n).
The existing gate is n(j)=4+48j; zeroAt(j) is the established
equivalent orbital scalar equation x+z=-(2+24j).

## Exact result
For any j<l with zeroAt(j) and zeroAt(l),
  13^(4+48j) | l-j.
In particular, for two actual zero indices n1<n2,
  n2-n1 >= 48*13^n1.

Proof: choose I^2=-1 mod 13^n1 with I=5 mod13, by explicit
Hensel lifting. Set A=(2+I)(3-2I), B=(2-I)(3-2I).
For either zero index n>=n1, evaluating the original four
Gaussian terms at I annihilates the two containing 3+2I,
and gives
  F_I(n)=n+34*A^n+(4+I)*B^n = 0 mod 13^n1.
Here A=3 and B=8 mod13, hence A^48=B^48=1 mod13.
If 13^e divides l-j, lifting powers shows both unit terms
have equal values at n(j),n(l) modulo 13^(e+1).
Subtract the two scalar equations: 13^(e+1) divides
48*(l-j). Since gcd(13,48)=1, it divides l-j.
Induct from e=0 through e=n1. No p-adic analytic function,
approximation estimate, or conjectural hypothesis is needed.

## Consequence of archived bounds
The earlier lower-bound certificate gives n>=2^37767 for any
zero. See BILANS_BADAN_20261215.md and the archived
ConcreteArchiveNative.lean (compiler-trusted native_decide;
independently replayed in Python/FLINT).
The archived EffectiveABC upper bound in UPPER_TIGHT.md is
Htight=2^(2^(3*2^27960000)), from hard_tight_upper.
The prior audit records successful CI 49153795939 and standard
axioms for that upper bound. These prior certificates were not
recompiled in this step.

Let m=27960000. Then n1>=2^37767>m+2. Four increasing zero
indices would imply
 n2>2^n1>3*2^m,
 n3>2^n2>2^(3*2^m),
 n4>2^n3>Htight,
 contradicting the archived upper bound.
Thus at most three distinct natural zero indices can exist,
when combined with the earlier gate and lower/upper certificates.
This is a bound on the number of actual zeros, NOT an enumeration
of at most three candidate indices. No actual zero has been found;
the final exclusion of even one zero remains open.

Lean file Hard13ContactGap.lean: 10/10 theorem reports, Lean
4.34.1 exit 0, standard axioms only. No sorryAx or native_decide
in the new module. The final no_four_zeros theorem uses symbolic
m and the two explicit bound premises; the numerical substitution
above avoids evaluating an astronomically large power.
Initial compile errors in Hensel rewriting and cast normalization
were corrected. An attempt to use the huge numerical tower
directly triggered Nat.pow panic; replaced with symbolic m.
No change to the original recurrence, previous certificates or
existing untracked research files. No GitHub Actions run.
