# Rational two-orbit model and review of remaining routes

2026-12-14. Exact New Hard order-six sequence, initial
76,499,4134,37393,228720,1799543. Do not confuse it with the
different coefficients in the July 2026 survey's example (13).
No new axiom, no global nonvanishing claim.

## 1. Independent rational model of the same torus

Write U^n=a+bi, V^n=c+di, with U=2-i,V=3+2i.
For even n=2k the verified hard_even identity gives

    u(n)=n+2F_h, F_h=38ac-bc+ad-30bd.

The Gaussian Bezout seeds for U,conj(U) and V,conj(V) are
already used by the strip theorem. The real part of a Gaussian
Bezout identity gives integer Bezout coefficients for (a,b)
and (c,d). Thus both pairs are primitive, and the product
Segre tuple z=(ac,bc,ad,bd) is primitive (multiply the two
integer Bezout identities). At n>0 neither a nor c is zero:
otherwise primitivity makes the corresponding imaginary part
+/-1, contradicting norm 5^n or 13^n. Hence all positive orbit
points belong to the affine chart (t,s)=(b/a,d/c).

The homogeneous cubic in the Segre embedding is

    B(z)=(z0^2+z1^2+z2^2+z3^2)*(38z0-z1+z2-30z3).

Its pullback to P1 x P1 is the product of the two quadratics
(a^2+b^2),(c^2+d^2) and the bilinear form F_h. Over Qbar
the two quadratic divisors give four distinct ruling lines
t=+/-i,s=+/-i. The bilinear graph has determinant -1139
=-17*67, so is smooth, avoids their four corners (substitute
t,s=+/-i), and meets the lines transversely at distinct points.
It is an SNC divisor, of bidegree (3,3), with log canonical
bundle O(1,1). This is a classical scheme identification,
not yet a Lean scheme proof.

At a hypothetical zero, F_h=-k, and exactly

    B(z)=-k*65^n.

Now the points, surface, equations and Segre generators are
defined over Q. Use primitive element 0 with minpoly T,
relative degree b=1, epsilon=1/2, no excluded finite places,
and prescribed integer C=64. No need to omit any bad
reduction place when using the homogeneous contact test:
the primitive integer cubic and primitive z provide the
counting formula directly at every prime.

Let M=max |z_i|, so h=log M in the standard Segre height.
Since sum z_i^2=65^n <=4*M^2,

    h/2 >= n/4*log65 - log2/2 > n-1/2.

The truncated contact count at a zero is <=log(65*k)
since every prime dividing B divides 65*k. Discriminant
of Q contributes zero. If such a point is outside a valid
prescribed cut, the intended inequality reads

    h/2 <= log(65*k)+64 < 69+log n <=69+n/2.

For n>=256 this contradicts h/2>n-1/2. Thus a valid cut
contains all actual zeros on our archived tail. This is
independent of the old Q(i) candidate and its 66 mandatory
points. Do NOT apply the old negative-control test to
this different height/contact/constant presentation.

## 2. Transfer a rational cut to the existing resultant escape

The old complex coordinates are x=(8+2i)*(1+it)/(1-it),
y=(8-2i)*(1+is)/(1-is). With Cx=8+2i,Cy=8-2i, inverse
maps are t=-i*(x-Cx)/(x+Cx), s=-i*(y-Cy)/(y+Cy).
The denominators are nonzero at our orbit points by a,c!=0.
The exact identity is G(x,y)*(1-it)*(1-is)=4*F(t,s),
where F(t,s)=38-t+s-30ts.

Let P(t,s) be a nonzero rational cut, cleared to integer
coefficients of maximum modulus H>=1 and bidegree (d,m).
Substitute the inverse Mobius maps and clear denominators
by (x+Cx)^d*(y+Cy)^m. The new nonzero polynomial is in
Z[i][x,y] of bidegree at most (d,m). Its coefficient modulus
is at most H*(d+1)*(m+1)*10^(d+m), by the coefficient l1
norms of the four linear factors (1+sqrt68<10). Therefore,
if d+m and log H are <=L=2^97, its degree and log height
fit the earlier 2^100 resultant budget:
log H'<=L+2 log(L+1)+L log10 < 4L+196 < 2^100.
A certified cut with these bounds would suffice to close
the sequence using the previous classical Matveev proof
and archive. This is a sufficient budget, not the output
of a solver. No actual cut, full Encoded proof or full Lean
formalization of the height/resultant argument yet.

ToricRationalInput.lean is a separate candidate finite code,
not even yet type-checked against the upstream package.
ToricRationalCore.lean has nine candidate exact arithmetic
lemmas, commit ce8086ec40e80766ba86dee2d7df5c1ace375295,
CI 49392773959 pending at this checkpoint. Exact Python
checks passed for 513 indices, including 257 even readouts,
plus symbolic Mobius and cubic identities. The old Q(i)
CI 49389365892 has passed its concrete payload type-check
and is still building the actual solver at this checkpoint.
No extra full solver build launched; preserve resources.

## 3. Why finite modular certificates cannot close this sequence

The survey Bacik et al., A Survey of the Skolem and Positivity
Problems for Linear Recurrence Sequences, July 26 2026, sec.
8.3, Proposition 53, proves a modular obstruction for a
DIFFERENT recurrence with the same four Gaussian roots:
https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf
The following adapts its proof to our actual coefficients.

Claim: for every positive integer m and every lower threshold
N there is an n>=N with u(n)=0 mod m.

Write V(n)=u(n)-n. For an odd prime p and exponent E>=1,
T(p,E)=(p^2-1)*p^(E-1) is a period of V mod p^E on n>=E.
For p not 5,13 each root is a unit in the Gaussian ring
mod p, whose unit order divides p^2-1 (split Fp x Fp or
inert Fp2). Raising to p lifts the period by one power each
time. For p=5,13 use the split ring modulo p^E, via Hensel
lifting the two roots of -1; each Gaussian root in each
component is either a unit with period dividing T, or
divisible by p and vanishes at all n>=E. The fixed
coefficients 34 and 4+/-i do not affect periodicity.

For p=2, all exponential corrections in our real expression
are multiples of 2. For E=1 use T=1. For E>=2 use
T(2,E)=2^(E-1): every Gaussian integer of odd norm squares
to 1 mod 2, and successive squarings lift congruence by
at least one power of 2, so the powers are periodic mod
2^(E-1). The coefficient 2 makes V periodic mod 2^E.

Factor m into powers of ascending primes. Start with n
larger than N and all exponents. Suppose u(n) vanishes
mod W*p^(e-1), with W the product of previous prime powers.
Take S=lcm(W,p^(e-1),T(p,e), all previous periods).
No previous period is divisible by p: for smaller odd q,
all prime factors of q^2-1 are <=q because q+1 is even;
the period of 2 is a power of 2. Thus v_p(S)=e-1.
By periodicity, for any lambda>=0,

    u(n+lambda*S)=u(n)+lambda*S mod W*p^e.

Since S/p^(e-1) is a unit mod p, exactly one lambda mod p
makes the new value zero mod p^e, without losing the
previous conditions. Proceed through each exponent and
each prime. This proves the claim. In fact add any
nonnegative multiple of the final common period and m
to the resulting n to obtain infinitely many modular zeros.

The proof is mathematical, not yet a complete Lean theorem.
The Python replay verifies four explicitly chosen composite
modulus examples, including the split primes and 263,10007,
at start >=10^40. No expanded prime sieve. It explains
why no single fixed modulus (nor finite conjunction of
direct modular zero tests) can certify global nonvanishing.
This does NOT rule out all arithmetic arguments using
divisibility coupled to n, effective upper bounds, or
actual p-adic irrationality. It is not evidence of an
actual integer zero.

## 4. Honest route ranking

Main: concrete Vojta prescribed arithmetic cut, either the
already running complex payload or the simpler rational
presentation; independently certify the geometry, output,
and explicit resultant budget.
Independent possible routes: prove irrationality of the
unique 7-adic zero of the actual interpolant (not a different
unit-part root), or prove the effective discrete 13-adic
contact inequality. Both remain missing. Global prime-support
exclusion could also suffice, but no uniform argument yet.
A finite modular search alone cannot suffice as shown above.
An announced general decision algorithm or a qualitative
finite exceptional set is not a numerical solution here.
No proof that one route is the only possible route, or
that any of them will succeed in available resources.

Reproduce: python verify_toric_rational.py
           python verify_modular_certificate_obstruction.py
Hashes:
- ToricRationalCore.lean: 93c7403a731bb6c06a4c299282dd37c45ab7ff7536e0ca7d02ef15eac26b767a
- ToricRationalInput.lean: 7a39dee7e4e35ad6b19bee8f9dac80f4dffcbe7c819e4becc39f1f4ff48e3f28
- verify_toric_rational.py: 3257389b71b5f37c07484d93c5122e793822520efa45da97af50305322ba7bfe
- toric_rational_checks.json: e16d36283f7236e8c911b8fe540e89d0e48af9744eb725a08081d870b18989c6
- verify_modular_certificate_obstruction.py: 8b0a307aea53d6b6c2d9cfd952568760045a4f9030929252d5e906f937ca3a7f
- modular_certificate_obstruction_checks.json: 5ed263b0b3d33e2ee1e1f5a698d4d54242861a08e93302a3a3a8ee0ab77df1e5

## Audit update

CI 49392773959 job 152021164139: first seven theorem axiom
reports contain only the standard axioms. The full audit
failed because a redundant decide tactic ran after rw had
already closed the real-coordinate goal. The two downstream
reports consequently contained sorryAx; neither is accepted.
Removed only that redundant tactic at bb8c1acba7067a8f1416064d6503bfc2792e7643.
New strict audit 49393269576 pending. No changed theorem or
audit criteria. Updated ToricRationalCore.lean SHA256:
21598ed151be465d63d9992126580675c802341729335659ec580f9726076702.
