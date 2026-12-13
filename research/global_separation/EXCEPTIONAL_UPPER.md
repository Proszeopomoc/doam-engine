# Escape from exceptional sets and the external lower bound

2026-12-13. Upper-bound research only; no new candidate scans.

## External lower bound

TORNADOG69/skolem-2520 PR #12 (head
1898f732edc2d94fa30315e57f8d1816e9c2de1a) reports no zero below
10^4341328, by combining all primes below 10^7.
The exact recurrence in the PR checker is the same hard sequence:
u(n)=n+2Re((4+i)*(-4+7i)^n)+68Re((8+i)^n).
The reported run uses gmpy2. This work inspected the PR and its
checker header; it did NOT rerun the full certificate or prove
its CRT chain in Lean. Keep it as an external reported result.
Our own last numerical lower certificate remains r+2L, about
4.181678244572508e5478 (also not fully reflected into Lean).
The external bound is still far below the verified EffectiveABC
upper bound 2^(2^(3*2^27960000)).
CI 49155014285 (GaussianUpperCore) passed.

## Specializing the Vojta route

The actual pinned OpenAI EffectiveVojta/Main.lean defines
solve : Input ->. Cut * Z and prescribe : Input * Z ->. Cut.
The latter accepts a prescribed integer constant on a positive
dimensional variety. ProofSearchAlgorithms.lean defines prescribe
using Nat.rfindOpt over the certified search step. Thus this is a
partial recursive proof search, not an available closed numerical
formula. No actual solver run or output polynomial is claimed.

Use the projective line over Q(i), with three marked points
0,-1,infinity and the point t=W/(2k) from the Gaussian zero triple.
The logarithmic canonical bundle for these marks has degree one.
With a degree-one big height and tolerance 1/6, the intended
height inequality rearranges to h <= (6/5)*r + constant, after
matching height normalizations, the contact count and the fixed
field discriminant. The exact geometric Problem/Input encoding
and these comparison constants remain to be formalized. Prescribe
with integer constant zero is attractive because it moves the
remaining burden into an exceptional polynomial and the fixed
normalization/discriminant costs. It does NOT imply that the
Gaussian multiplier K is 1.

## New verified escape mechanism

Let N(z)=|z|^2, W=den((2-i)^(2k))*(3+2i)^(2k), Z=2k.
Lean proves 841*65^(2k)<=N(W)<=1521*65^(2k), and N(Z)=(2k)^2.
For k>0,
  N(W_k)*N(Z_(k+1)) < N(W_(k+1))*N(Z_k).
The squared projective radius is strictly increasing, irrespective
of angular changes of both original orbits.
It also satisfies
  2^(2k)*N(Z_k) < N(W_k).
At any zero with k>0, W, Z and W+Z are nonzero: the point avoids
all three marked points.

If t=a/b, a,b Gaussian integers with b nonzero, then W*b=a*Z.
The verified theorem exception_numerator gives 2^(2k)<N(a).
More generally an exceptional squared-radius bound |t|^2<=2^E
implies 2k<E. Therefore no enumeration of the exceptional roots
or astronomical sequence indices is necessary.

For example, after clearing denominators of a nonzero polynomial
P(T)=sum a_j*T^j over Q(i), take M=max(1,max_j N(a_j)).
The ordinary Cauchy root bound gives
 |t|<=1+max_{j<d}|a_j/a_d|<=1+sqrt(M),
and hence |t|^2<=4*M. Taking E=ceil(log2(4*M)) suffices.
Include the finite complement of the chosen patch in the same
bound, by its polynomial equations. Constant nonzero polynomial
has no roots; infinity is not visited. This Cauchy step is ordinary
mathematics, not yet formalized in the new Lean module.

Theorem close_with_radius:
If the Gaussian radical laws hold, K<=2^(3B), and every even
zero either satisfies the Gaussian ABC inequality with multiplier
K or lies within the exceptional radius 2^E (squared modulus),
then hard(n)!=0 for every n>=max(2048,2B,E).
The theorem close_with_exceptions is the equivalent variant
using a numerator norm bound. Both expose the missing hypotheses
explicitly; they do not prove the Vojta inequality or its output.

Thus the external lower bound 10^4341328 would suffice, for
example, with B=10^4341327 and E<=10^4341327, assuming the
external certificate is correct and all geometric hypotheses
are actually instantiated. Much smaller bounds would also suffice.
No concrete K or E is currently available from the solver.

## Verification

ExceptionalCore.lean Lean 4.35.0 on DESKTOP-688UDEC:
LEAN_EXIT=0, 3.50 s, eight printed theorem reports, only standard
axioms propext, Classical.choice, Quot.sound. No sorryAx.
One benign unused hk warning in ratio_escape.
The preceding first compile had tactic errors, corrected.
The new linked research CI includes ExceptionalCore.
Stable main, preprint and existing bounds unchanged.

Sources:
https://github.com/TORNADOG69/skolem-2520/pull/12
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Main.lean
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ProofSearchAlgorithms.lean
