# Gaussian upper bound: exact Lean bridge (2026-12-13)

Scope: only upper bounds. No new candidate scans. No solution of
the hard sequence is claimed.

## Confirmed existing upper bound

GitHub Actions runs 49153795933 and 49153795939 both SUCCESS.
The latter log confirms DOAMOptimizedABC.hard_tight_upper uses only
propext, Classical.choice, Quot.sound. Thus the already derived
Htight=2^(2^(3*2^27960000)) is now fully kernel-checked (the
explicit expression is the arithmetic expansion of heightThreshold
at eta=80/699). The prior lower bound is unchanged.

## New Gaussian arithmetic margin

Let n=2k, D=den((2-i)^(2k)), W=D*(3+2i)^(2k), Z=2k.
N is the squared complex modulus (Gaussian norm).
A hypothetical zero gives W+conj(W)+Z=0.
For all k, N(W)>=65^(2k) and N(D)<=1521*5^(2k).

For a Gaussian radical norm function radN, the elementary
radical laws imply
 R=radN(W*conj(W)*Z) <= (19773*(2k)*5^(2k))^2.
Here 19773=13*1521. In particular the norm of the common
Gaussian gcd of the triple is at most N(Z)=(2k)^2.
The code uses this latter upper bound directly, rather than
constructing the gcd and primitive triple.

For k>=1024, the kernel checks:
  19773^12*(2k)^22 < 2^k;
  2^(3k)*(19773^12*(2k)^22)*(5^(2k))^12 < (65^(2k))^5.
Consequently, for A>=65^(2k), G<=(2k)^2,
R<=(19773*(2k)*5^(2k))^2:
  2^(3k)*G^5*R^6 < A^5.
If a Gaussian ABC multiplier satisfies A^5<=K*G^5*R^6,
then 2^(3k)<K.

With the usual normalized logarithmic height h and logarithmic
radical r on Q(i), the ordinary Gaussian inequality
h <= (6/5)*r + C_G implies the unnormalized inequality GaussABC
with K=ceil(exp(10*C_G)). Indeed the norm of the common gcd
is bounded by the norm of Z, and the primitive radical is
bounded by the unnormalized radical. This mathematical
interpretation has not yet been connected to the Lean library
of number fields and ideals. The code defines GaussRadicalLaws
and GaussABC as explicit hypotheses, not declared axioms.

The theorem hard_upper_from_gaussian now links the actual
recurrence to the exact arithmetic margin. If K<=2^(3*B),
then hard(n)!=0 for every n>=max(2048,2*B).
An explicit sufficiently small K would settle the sequence
in combination with the existing CRT lower certificate.
The theorem does not prove a specific value of K.

## Verification and blocker

GaussianUpperCore.lean: Lean 4.35.0 on DESKTOP-688UDEC,
LEAN_EXIT=0, 3.70 seconds. All eight printed theorem reports
have only the three standard axioms (no sorryAx).
This means the conditional bridge is checked; it does not
mean its external hypotheses have been instantiated.
New CI adds the module to the linked research checks.

Read the exact pinned source
lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean
at OpenAI commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
For triples the exceptional polynomial is 1, but the
statement quantifies existentially over a real constant C.
It is not a numerical formula for that constant.
EffectiveVojta's comparator statement asks for a partial
recursive solver returning a cut and positive constant.
An actual code/solver specialization to the marked projective
line over Q(i), with control of the exceptional points,
would require further work. No numerical constant was
extracted. Do not equate this existential constant with the
integer EffectiveABC heightThreshold.

The December 7 Alpoge effective Skolem/subspace announcement
does not supply a checked proof in its public statements-only
archive (as of this check, 2026-12-13). It is not imported
as an axiom or counted as a proof.

References:
https://math.mit.edu/~drew/abc/
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean
https://github.com/openai/math/blob/main/lean/docs/383.md
https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/

Stable main, preprint and lower bound unchanged.
