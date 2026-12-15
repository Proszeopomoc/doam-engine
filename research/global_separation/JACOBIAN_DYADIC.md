# Jacobian, Hessian and dyadic resolution — exact joint audit (2026-12-15)

Original New Hard order-six sequence, unchanged:
u(n)=n+68 Re((8+i)^n)+2 Re((4+i)*(-4+7i)^n).
n=4+48j=2k is the surviving gate. U=2-i,V=3+2i.
Let U^n=a+ib,V^n=c+id, M=5^n,N=13^n,R=65^k.
P=34*U^n*V^n=x+iy,
Q=(4+i)*U^n*conj(V^n)=z+iw.
A zero requires x+z=-k. Norms of P,Q are 1156*R^2,17*R^2.

Recovered prior audit:
D:/SKOLEM_NEW_HARD_ORDER6/audits/20261213_hard6_jacobian_descent/report.json.
That earlier "Jacobian" is the Jacobian elliptic curve of the
genus-one torsor (2-isogeny descent, all 16 tested squareclasses
survive), NOT the differential matrix studied here.
Also reused CircleContactPoint.lean, ToricRationalCore.lean,
TRIANGLE_MOD7_REVIEW.md and FOUR_TERM_ABC.md.
No repeated finite index search or engine development.

## 1. Exact real-angle matrices and their integral local algebra

Use two independent phase perturbations of the weighted vectors,
not differentiation with respect to the discrete index n.
For the sums W13=P+conj(Q), W5=P+Q, use the independent angles
of the respective two summands. With conjugate-Q's own angle
in the first map the matrices at the actual orbital point are:
  J13=[[-y,w],[x,z]], J5=[[-y,-w],[x,z]].
Their determinant factorizations are
  det J13=34*N*L13, L13=b^2-a^2-8ab,
  det J5 =34*M*L5,  L5 =c^2-d^2-8cd.
For the actual powers, norms a^2+b^2=M and c^2+d^2=N
are established by exact recurrence induction.

Periodic phase certificates: (U^n,V^n) pairs on n=4 mod48,
  p=5:  ((3,1),(1,0))
  p=7:  ((0,4),(0,1))
  p=13: ((6,2),(11,3)).
Proof uses equality at n=4,52 then induction through every
successive exponent; no empirical extrapolation.

Therefore at p=13 the remaining coefficient 34*L13 is 3
and x=12; at p=5 coefficient 34*L5 is 4 and x=2.
So exact divisibility depths are v13(det J13)=n and
v5(det J5)=n. In particular neither determinant is zero.
Modulo 7 det J13=5 and det J5=2; both are units.
The normalized real-angle matrices (divide all entries by R)
have abs(det) at least 34/5^n and 34/13^n respectively.
The latter elementary estimates follow from nonzero integral L;
they are not independent global separation of the scalar zero.

### Exact sharp precision loss

For either integer matrix J at its indicated prime p, if
J*(s,t) is coordinatewise divisible by p^(n+m), then s,t
are both divisible by p^m. Proof: adjugate, cancellation
of p^n, then Bezout for the unit remaining determinant factor.
Conversely take (s,t)=p^m*(z,-x). The output is divisible
by p^(n+m), but t is NOT divisible by p^(m+1), since x
is a unit mod p. Thus the loss of n digits in the worst
linear direction is sharp, for every j,m, proved in Lean
actual_precision13 and actual_precision5.
For m=0 this explicitly gives a nontrivial kernel modulo p^n.
At 7 the matrix is invertible modulo7.
This is the exact arithmetic of the integer matrix of
angle perturbations. It does NOT prove a nonlinear p-adic
inverse theorem for the exponential functions in n; their
derivatives include p-adic logarithms. We have not conflated
these two derivatives.

## 2. Hessian and critical-point test

For the fixed-index scalar angular readout x+z+k, using
independent summand angles, Hessian diag(-x,-z), gradient
(-y,-w) for W5. At a hypothetical zero:
  trace H=k, det H=x*z, discriminant=k^2-4*x*z=(x-z)^2.
These identities add no new independent equation.
On every n=4 mod48, x=4,z=2,w=4 modulo7;
det H=1 mod7, so the Hessian is nonsingular and the
gradient is nonzero (w!=0). This rules out a stationary
point of the two-variable scalar readout, NOT an ordinary
transverse zero. Does not determine signs of real eigenvalues.
The analytic identification of derivatives is elementary
calculus, not a differentiation theorem formalized in this file.

## 3. Dyadic partition and exact denominator resolution

For a fixed even n=2k, normalized orbital real coordinates
have a common integer denominator R=65^k. A zero requires
(x+z)/R=-k/R.
For any k>0, 0<k<R and gcd(R,2^m)=1 for every m.
Thus k/R cannot equal l/2^m for ANY integers l and m>=0:
such an equality would imply R|k, impossible. In particular
it is not 0,1/2,1. This is a property of the hypothetical
target itself; excluding all dyadic endpoints cannot exclude
the target. A nested sequence of dyadic cells can contain it.

General bounded_rational_cell theorem: if positive denominators
b,d <= B and q >= B^2, then two rational numbers a/b,c/d in
one half-open cell [l/q,(l+1)/q) must coincide (cross-product
integer separation). For fixed common denominator R, only
q >= R is required. The exact inequality 65^k<=2^(7k)
is checked, so a unit-length interval subdivided 7k times
has at most one point of the fixed normalized integer grid
per cell. One may first locate a containing unit interval.
This is a finite localization bound for a GIVEN n, not a
uniform cutoff on n. It proves at most one candidate,
not that the candidate is absent. A sufficient certificate
of absence would show the target and actual normalized
readout lie in different cells, or show the exact integer
readout is nonzero by an independent argument.

## 4. Combined implications and limits

The precise matrix calculation explains a limitation of
attempted 5-/13-adic Jacobian inversion at the original
exponential contact depth n: its linear inverse already
loses n digits. Local nonsingularity over R and modulo7
does not contradict a zero. The dyadic method isolates
rational coordinates but its required depth grows with n.
We have not obtained a uniform independent lower bound on
the actual scalar readout, an ABC constant, or a small
exceptional polynomial. The existing conditional four-term
ABC bound n<16*C would make the practical depth depend on
an explicit C if obtained; the verified old EffectiveABC
tower is finite but astronomically large.
No new lower/upper index bound; original 183 baseline
unchanged. No claim that all nonlinear or normalized
p-adic methods are impossible.

JacobianDyadic.lean: 38/38 strict PASS, Lean 4.34.1,
only propext, Classical.choice, Quot.sound. All theorem
axiom reports checked. Initial syntax/coprime proof and
redundant dsimp errors repaired without weakening premises.
Two unused simp-argument warnings are harmless. No sorryAx,
no native_decide. No GitHub Actions, owner PC only.
