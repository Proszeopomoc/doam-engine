# Analytic trace bounds and density obstruction (2026-12-15)

Same two-orbit route and original sequence. No interpolation or new
index search. Let n be even and put
  a+ib=(8+i)^n, d+ie=(4+i)(-4+7i)^n, N=65^n.
Then a^2+b^2=N, d^2+e^2=17N, u(n)=n+68a+2d.
In the reciprocal quotient of TORIC_ANALYTIC_QUOTIENT.md,
p+68=136*a/(8-i)^n, so a!=0 by coprimality of 8+i and
8-i in Z[i]. The exact trace formulas are
  t=N/(272*a^2), r=d/(34*a).
Consequently
  272t-1=(b/a)^2,
  4t-r^2=(e/(34a))^2,
  17t=(65^(n/2)/(4a))^2.
In particular t>=1/272, |r|<=2 sqrt(t).
At a zero write epsilon_n=n/(sqrt(17)*65^(n/2)).
The previous identity gives |1+r|=epsilon_n sqrt(t).
Triangle inequality gives 1<=|r|+|1+r|<=(2+epsilon_n)sqrt(t),
hence t >= 1/(2+epsilon_n)^2. The potential-zero region
therefore lies asymptotically at t>=1/4, NOT the whole quotient.
At n=2k the zero also implies d=-34a-k and
  e^2-17b^2=-1139a^2-68ak-k^2.
These are necessary exact constraints, not sufficient conditions.
The norm equation is just a consequence of the trace identity;
it does not independently exclude the hypothetical zero.

## Polynomial upper bound for t

Let alpha=(8+i)/(8-i). Then
  t=1/(68*|1+alpha^n|^2).
alpha is not a root of unity: the two Gaussian integer factors
are coprime (a common divisor divides 2i and has odd norm),
so a Gaussian prime valuation of alpha is nonzero.
Apply the complex multiplicative Matveev bound already used in
TORIC_RESULTANT_ESCAPE.md (Bugeaud-Mignotte-Siksek, Theorem 9.4)
to alpha^n*(-1)-1, which never vanishes. Field degree 2,
h(alpha)<=log(65)<5, h(-1)=0, modified heights 16 and 4
are safe, including the principal complex log. Exponents n,1
are covered by the same conservative 1+log(2n) factor.
The prefactor bound is
  3*30^6*3^6 * 4 * (1+log 2)*16*4 < 2^52.
Thus for n>=1,
  log |1+alpha^n| > -2^52*(1+log(2n)),
  log t < 2^53*(1+log(2n)).
This is an explicit polynomial envelope for t(n), not a constant
bound. It is a classical theorem application, not yet Lean-audited.
At a hypothetical zero this forces
  log |1+r| < log n - (log 17)/2 - n*(log 65)/2
                + 2^52*(1+log(2n)).
The required approximation to r=-1 is exponentially close,
whereas t can grow at most polynomially. But no adequate
independent lower bound for |1+r| is established.

## Why a uniform lower bound cannot close this route

Let U=2-i, V=3+2i. Their ratios U/conj(U) and V/conj(V)
are multiplicatively independent, even modulo roots of unity:
at the Gaussian prime U the first has valuation 1 and the
second 0; at V the roles reverse. Thus the even orbit is dense
in the product of the two circles |x|=|y|=sqrt(68), by the
standard character criterion for density of torus rotations.
This argument is unchanged by the constant starting phases.
The quotient is continuous where p+68!=0. At the explicit
boundary point x=y=-1+i*sqrt(67), we have G=0, p+68=-2x!=0,
r=-1, t=1/4. Hence along unbounded even indices r approaches -1
while t stays bounded and approaches 1/4. There can be no positive
uniform lower bound for |1+r|, even in a fixed neighbourhood of
t=1/4. Similarly p can approach -68 and t is unbounded.
Density does NOT imply exponential approximation or actual zeros.
The elementary rational denominator bound for nonzero 1+r
is |1+r|>=1/(34|a|) because 1+r=(34a+d)/(34a).
It is of the same exponential scale as the required zero condition,
and is compatible with n>=2. It therefore does not close the gap.
The actual missing bound is a quantitative two-orbit separation
from the curved locus G=0 at the exponential scale, or a certified
arithmetic cut with the existing Matveev elimination budget.
Do not use the single-rotation Matveev estimate on t as if it also
controlled the two-rotation numerator.

Exact symbolic identities, the fixed 33 even readouts, the boundary
witness and integer majorants checked locally. No new prime search,
no fitted polynomial, no claim of global proof. Original solver
continues unmodified; GitHub Actions disabled.
Reproduce: python verify_analytic_trace_bounds.py
