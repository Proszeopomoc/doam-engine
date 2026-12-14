# Toric log surface and five-term height bridge (2026-12-14)

Same original sequence, not Former Hard:
u(n)=n+34 A^n+34 Abar^n+c B^n+cbar Bbar^n,
A=8+i, B=-4+7i, c=4+i, U=2-i, V=3+2i.

## Verified audit updates

Universal angular seed CI 49375508317 job 151959599563,
commit 821210308d23b36e4bd64323db411945e1146f85:
EXPLICIT UNIVERSAL ANGULAR AUDIT 7/7 PASS, standard axioms only.
hard_all_large_primes discharges the angular and Bezout seeds.
Integrated smooth-support CI 49368966448 job 151936273845:
183/183 strict Galois PASS and 9/9 compiler-trusted finite-support
PASS (explicit native_decide boundary). Thus the 997-smooth
exclusion is now formally linked to the actual archived bound.
Do not count the native certificate as kernel-only.
Mann arithmetic 7/7 and AngularFermatBridge 16/16 already PASS.

## A. No proper vanishing subsum at any actual zero

For n=4+48j at a zero, n=6 mod13. Reduce the five terms in
the order displayed above via i=5 and i=-5 modulo13.
The residues are respectively (6,0,11,9,0) and (6,11,0,0,9).
The scalar powers repeat from n=4 with step48, including
the nonunit bases that are zero modulo13. A mask selecting
a proper nonempty subset of the terms cannot vanish in both
projections: exactly the empty and full masks pass.
This is an all-index algebraic argument, not a prime search.
The 32 exact masks and phase seeds have been independently
checked on the PC. Candidate formalization ToricHeightBridge.lean
on 1f503662f1e2f05a892c60aa8d33ea9c7313fc01,
CI 49378129425. Six theorem audit pending at this checkpoint.

## B. Two-dimensional toric reduction

Write t0=n, t1=34*A^n, t2=34*Abar^n,
t3=c*B^n, t4=cbar*Bbar^n. All coordinates are nonzero for n>0.
Exactly t1*t2=68*t3*t4 since 34^2=68*17 and
A*Abar=B*Bbar=65. The projective point Q=[t0:t1:t2:t3:t4]
lies on the hyperplane sum t_i=0 at a zero. The extra quadric
relation cuts that hyperplane down to a smooth split quadric
in P^3, isomorphic to P^1 x P^1.

Use Segre coordinates
[t1:t2:t3:t4]=[s*u:68*t*v:s*v:t*u].
Then x=s/t=t1/t4, y=u/v=t1/t3. For even n, using A=UV
and B=-U*conj(V), the actual orbit is
  x=2*c*(U/conj(U))^n,
  y=2*cbar*(V/conj(V))^n.
No approximate trigonometric coordinates. In particular
|x|=|y|=sqrt(68) in C.

On the surface the boundary D consists of the four coordinate
ruling lines s=0,t=0,u=0,v=0 and the curve
  (s+t)*u+(s+68*t)*v=0.
The bilinear determinant is 67, so the fifth curve is a smooth
(1,1) graph; it avoids all four coordinate corners and meets
the four ruling lines transversely at distinct points. Hence
D is a reduced simple-normal-crossings divisor, bidegree (3,3).
K_X has bidegree (-2,-2), so K_X+D is O(1,1), ample.
These elementary geometry identifications are mathematical,
not yet formalized in Lean scheme language.

At a hypothetical zero, in affine coordinates,
  G(x,y)=(x+1)*y+x+68=-n*y/t4.
At every finite place outside the primes over 2,5,13,17
(and 67 for a convenient good boundary model), x,y,t4 are
units. Thus contact with D outside S can occur only at a
prime dividing n. With normalized logarithmic counting,
  N_S^(1)(D,(x,y)) <= log n.
For H=O(1,1) choose the standard sum of absolute logarithmic
heights. The exact height is
  h_H(x,y)= n/2 * log(65) + log(68):
one denominator Gaussian prime above 5 for x, above 13 for y,
each of valuation -n; the coefficients 2*c and 2*cbar are
integral units at these primes, with complex modulus sqrt68.
This supplies the actual height and contact, not a surrogate.

Over an algebraic closure, a positive-dimensional curve
meeting the open torus complement and not of log general type
has normalization genus 0 and at most two punctures: genus 1
with no punctures, or genus 0 with fewer than two, cannot
map nonconstantly into Gm^2. Its coordinates therefore have
form a*z^r,b*z^s on Gm. For G(a*z^r,b*z^s) to have no zero
on Gm, its Laurent polynomial must be a nonzero monomial.
If both exponents are nonzero, even when r=s or r=-s at least
two distinct nonzero extreme terms survive, so this is impossible.
If r=0, it forces a=-1 or a=-68; if s=0, b=-1 or b=-68.
Hence the geometric exceptional locus in the open surface is
contained in the four curves x=-1,-68 or y=-1,-68.
The actual orbit avoids them since its complex modulus is sqrt68.
This classifies geometric non-log-general-type curves, NOT
the arbitrary arithmetic cut returned by prescribed_correct.
The positive slope threshold and explicit arithmetic constant
for height_bound_on_open still require verification.

## C. New relevant literature and exact quantitative target

Dave Goel, The Skolem Problem Is Decidable in Every Finitely
Generated Commutative Ring, first 2026-12-13, revised 2026-12-14,
https://hexagonmath.org/pdf/2612.01979v1.
Proposition 6.2 and Theorem 6.3, pp.19-21, state effective
truncated boundary/height and logarithmic ratio bounds on
nondegenerate polynomial-exponential sums, deriving them
from OpenAI's Vojta Theorem A (2026-12-11). This is a new
direct match to our five-term sum including the polynomial n.
All proper subsums excluded by A. The roots are in Q(i)
and all coefficients are nonzero at n>0. Applying Thm6.3
to the pair of bases A and 1 would give
  n/2*log(65) = h(A^n) <= C1*log(n+2)+C2.
For example it would suffice to certify both constants
C1,C2 <= 2^37750. For n>=2^37767 choose k>=0 with
2^(37767+k)<=n<2^(37768+k). Then log(n+2)<37769+k,
37770+k <=37770*2^k <2^17*2^k; the right hand side is
strictly below n, while n/2*log65>2*n. This contradicts
the archive. No values of C1,C2 have been computed or proved.
The external Goel derivation is not independently validated
or imported into Lean here.

Vojta source: https://github.com/openai/math/tree/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026
Verification https://math.mit.edu/~drew/vojta/ reports all seven
printed axioms standard and 1789/1789 kernel and lean4lean replay,
but all three lake comparator tests fail on auxiliary proof-term
mismatches (other eight comparison/kernel checks per challenge
pass). Distinguish machine checks from verifying the statement
matches the intended classical theorem. No external axiom added.
The existing prescribed cut module in this project has not yet
been instantiated with the actual geometric data.

## D. Other suggestions

The recent p-adic Schanuel preprint and the MIT verification
https://math.mit.edu/~drew/leopoldt/ merit attention. The PadicSchanuel
challenge reports every listed individual check passing, whole
closure fresh replays still running at its last update.
For our 7-adic exponential polynomial the multiplicative rank
of A,Abar,B,Bbar is three (A*Abar=B*Bbar; independent Gaussian
valuation columns for A,Abar,B). Full p-adic Schanuel would rule
out an algebraic irrational zero: for algebraic irrational t,
the three independent logs and their t-multiples have rational
rank six, but a polynomial relation among the three exponentials
at t would give transcendence degree <=5. This still leaves
rational roots, including the positive integers we need to exclude.
Mahler/Gelfond-Schneider for a single exponential cannot rule out
a sum of several transcendental terms. Tate-Voloch is for torsion,
whereas our actual orbit is non-torsion and its closure contains
the 7-adic zero. Manin-Mumford is not a metric separation theorem.
Primitive divisors do not automatically divide n or j.
Classical S-unit bounds with a fixed set of primes do not directly
cover n, whose prime support may vary.

## Priority

Implement the explicit two-dimensional log pair and its
arithmetic contact in the Vojta encoding, or verify and specialize
the new Goel height bound with numerical constants below the
archive. This is a concrete path to a usable global upper bound.
No new prime tables; no final nonvanishing claim.
