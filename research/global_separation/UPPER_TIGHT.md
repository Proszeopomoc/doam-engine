# Upper-bound-only refinement (2026-12-13)

No new lower-bound scans or candidate evaluations. The hard sequence
is still unresolved globally.

## Verified baseline and first optimization

The original imported EffectiveABC proof and adapter passed run
49129657622. With eta=1/10 the upper bound is
H=2^(2^(3*2^32000000)).
The failed numerical inequality in OptimizedABC.lean was repaired
using a kernel decision with exponentiation.threshold=6000.
Commit 19cd9859f12c367b69e45fb80dba8c8a4378136b, GitHub run
49152908211 SUCCESS. hard_optimized_upper uses only the standard
Lean axioms. The eta=143/1250 bound is now fully verified:
Hopt=2^(2^(3*2^27972050)).

## Tight integer upper bound

The existing primitive ABC triple at an even zero n=2k has
65^(2k) <= c*k^2, c>=4^(2k), and
R=rad(abc)<=771147*k*65^k*5^(2k).
For k>=2^30 we prove the sharper inequality R^699<c^619,
without any real logarithms in the arithmetic core.

The exact margin 2001*5^1398 < 2000*65^539, and
2*2000^2000 <= 2001^2000 are checked by the Lean kernel.
Dyadic absorption proves 771147^699*k^1937 < 2^(k/2000).
Consequently 771147^699*k^1937*(5^1398)^k < (65^539)^k.
Multiplying by (65^k)^699 and using the height and radical
bounds gives R^699*k^1238 < c^619*k^1238, hence R^699<c^619.

Use the actual pinned EffectiveABC log_radical_bound with
eta=80/699. Since 1-eta=619/699, if log c>=heightThreshold(eta),
then c^619<R^699, contradiction. For n>=max(2^31,Htight)
we have c>=4^n, log c>=n>=Htight. Therefore
  hard(n) != 0 for n>=max(2^31,Htight),
  Htight=2^(2^(3*2^27960000)).
The exponent follows exactly from ceil(64000/(80/699))=559200.

UpperTightCore.lean was compiled on PC in Lean 4.35.0,
exit 0, seven printed theorem reports, no sorryAx. The
hard_upper_from_tight_abc theorem takes the elementary
RadicalLaws and the integer threshold inequality as explicit
hypotheses. The final adapter in OptimizedABC.lean instantiates
these with the previously checked actual EffectiveABC proof.
The new end-to-end CI must still be checked before calling
the tighter result fully kernel-verified. The mathematical
derivation above uses the already independently verified
EffectiveABC statement. The preceding eta=143/1250 upper
bound is fully checked.

This specific estimate has asymptotic eta ceiling
1/2-log(5)/log(65) approx 0.1144493052.
The choice 80/699 approx 0.1144492132 is close to that ceiling.
Thus tuning eta cannot close the vast remaining interval.

## Gaussian ABC route (new symbolic bound, not a numerical result)

Avoid squaring the original Gaussian equation before applying ABC.
At a zero write W=V^n D, V=3+2i,
D=34(2-i)^n+(4-i)(2+i)^n. Then W+conj(W)+2k=0.
Let g be a Gaussian gcd of the three coordinates, so g divides
2k and |g|<=2k. The primitive projective height over Q(i),
normalized by field degree, satisfies
  h >= log|W|-log(2k)
    >= (n/2)*log 65 + log29 - log(2k).
Here |W|>=29*65^(n/2) follows from the existing norm bounds.
For the normalized logarithmic radical, the primes dividing W
or its conjugate contribute at most log13+log norm(D), since
V and conj(V) occur to arbitrary powers but count once.
The primes dividing 2k contribute at most log(2k).
After division by g the radical can only decrease.
As norm(D)<=1521*5^n,
  r <= n*log5 + log(39546*k).
Hence the asymptotic ratio r/h is at most 2*log5/log65,
about 0.77110, rather than the old ratio about 0.88555.
For the Gaussian abc inequality h <= (6/5)*r + C_G,
where the fixed discriminant/field cost is absorbed into C_G,
the gap is
  h-(6/5)*r >=
    n*(log65/2-(6/5)*log5) - (11/5)*log k
      + log(29/2) -(6/5)*log39546.
The leading coefficient is approximately 0.15587.
Using 65^5>4*5^12, log2>0.69, log k<=10+k/1024
for k>=1024, and log39546<16, the gap exceeds n/10.
Thus any zero with n>=2048 satisfies n<10*C_G.
The SharpHigherABC theorem for triples over Q(i), accepted
by independent Comparator checks (MIT, 2026-12-12), guarantees
a constant, but its statement provides no explicit numeric C_G.
Do NOT substitute the integer heightThreshold formula for C_G.
This Gaussian calculation is ordinary mathematics, not yet
a Lean formalization of the number-field height/radical bridge.
A concrete C_G smaller than the current lower bound divided by
10 would settle the remaining problem, provided the lower CRT
certificate is correct. No such numerical C_G was obtained.
Sources:
https://math.mit.edu/~drew/abc/
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean

No changes to stable main, public preprint, or lower bound.
