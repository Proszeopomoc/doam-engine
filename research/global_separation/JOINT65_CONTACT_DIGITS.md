# Route 2: synchronized 5/13 contact in base 65
2026-12-16. Baseline e216f2e. First result under THREE_OPEN_CLOSURE_ROUTES.md.
No new prime scans, no search for new zero indices. Original recurrence unchanged.

## Ring and local data
Let U=2-i, V=3+2i. On n=4+48j, write u(n)=G_p(n)+E_p(n) in each
selected split embedding (i=2 mod5, i=5 mod13), as in PROOF_STATUS.md.
G_p is the established unit-part interpolation, with unique zero gamma_p.
The prior analytic isometry and actual zero gate imply at a zero
v5(n-gamma5)=n+1 and v13(n-gamma13)=n. The two roots are not identified:
define Gamma=(gamma5,gamma13) in Z5 x Z13, the inverse limit of Z/65^h.
The additional necessary gates yield n=4 mod20 and n=136 mod156
(in particular n=6 mod13).

## Extra local digits
5: use i=7 mod25, U/5=-1 mod5. The discarded bracket
34*V^n+(4+i)*conj(V)^n=15 mod25, by n=4 mod20.
Thus E5/5^(n+1)=3 mod5. The unit derivative in index coordinates
is 1 mod5, giving gamma5=n+3*5^(n+1) mod5^(n+2) at a zero.

13: use i=239 mod2197 (i=70 mod169), V/13=37 mod169.
The discarded bracket C13=34*U^n+(4-i)*conj(U)^n satisfies
E13/13^n=110 mod169 by n=136 mod156. The unit part is
G13(n)=n+34*A^n+(4+i)*B^n, A=conj(U)*conj(V), B=U*conj(V).
A,B are units and A^48,B^48=1 mod13. In the index coordinate,
D13=1+(34*A^n*(A^48-1)+(4+i)*B^n*(B^48-1))/48=66 mod169.
The division is by a unit. This is the derivative modulo169 since
log(1+13t)=13t mod169. For delta divisible by 13^n (n>=2),
G13(n+delta)-G13(n)=D13*delta mod13^(n+2):
expand the principal-unit exponentials, with all second and higher
terms divisible by 13^(n+2). The same first-order argument modulo
5^(n+2) uses delta divisible by 5^(n+1), derivative 1 mod5.
At a hypothetical zero G13(n)=-E13. By the isometry delta=gamma13-n
has valuation n, so gamma13=n+58*13^n mod13^(n+2), since
110/66=58 mod169. This also reproduces the older leading digit 6 mod13.

## Joint digit pair
Gamma=n mod65^n. Normalize the difference modulo65^(n+2) by 65^n:
q in [0,4225), Gamma=n+q*65^n mod65^(n+2).
The local conditions give 13^n*q=15 mod25, 5^n*q=58 mod169.
Since 13^n=11 mod25 and 5^n=92 mod169, equivalently
q=15 mod25, q=19 mod169. Their unique CRT solution is q=1540.
Therefore the actual hypothetical zero must satisfy
  Gamma = n + 45*65^n + 23*65^(n+1) mod65^(n+2).
Both digits are fixed (least-significant first: 45,23).
Since n<65^n for positive n, these are digits at positions n,n+1,
following a long zero block between the digits of n and position n.
This is a necessary synchronized condition, not an actual zero
or an independent impossibility theorem.

## Joint contact gap (mathematical consequence)
Let n=2k>=4 on the gate, and H=min(v5(n-gamma5),v13(n-gamma13)),
allowing infinite individual valuations. If H>=k+2, then h=k+2<=n.
The unit isometries imply both 5^h|G5(n) and 13^h|G13(n).
Both discarded terms vanish modulo the corresponding p^h (h<=n).
Hence 65^h divides the SAME integer u(n).
The complex triangle inequality gives |u(n)|<=n+
(68+2*sqrt17)*65^k<80*65^k<65^(k+2), using 2k<65^k.
Thus u(n)=0. Conversely a zero has H=n by the exact contact depths.
In particular a nonzero has H<=k+1. This is a joint gap, sharper
than merely quoting the single-prime norm-contact gap, but the
saturation H=n remains unexcluded. It is an equivalent criterion
on the necessary gate, not independent closure.

## Tests and scope
joint65_contact_digits.py reads no candidate list. Three fixed
controls n=142564,513844,885124: independently reconstruct the
Gaussian recurrence modulo p^h, check split projection and slope
at h=2,3,5 for both primes. All pass after correcting swapped
conjugate factors in the initial p=5 projection. These are
controls, not zero candidates. The low-order arithmetic constants
and normalized CRT uniqueness are checked separately in Lean;
the full analytic lift of gamma5 and the second 13-adic digit,
and the joint gap, are mathematical derivations, not new integrated
Lean theorems about hard(n)=0. No new index exclusion.
Next: find an independent restriction on the occurrence of
the specific synchronized 65-adic digit block, or a mixed
archimedean/p-adic height inequality; not a longer finite digit scan.

## Completed local Lean audit
Joint65ContactDigits.lean: 9/9 public declarations printed, all PASS,
Lean 4.34.1 exit 0, 4.76 s. Only propext and Quot.sound, no sorryAx,
no native_decide. Earlier attempts failed on modular rewriting and
heartbeat limits; explicit modular inverses and isolated linear CRT
arithmetic repaired the proof. Full analytic/contact bridge and joint
gap still not integrated in this module. See joint65-contact-digits.check.log.
