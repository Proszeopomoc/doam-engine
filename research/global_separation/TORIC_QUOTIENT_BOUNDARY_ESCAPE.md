# Direct boundary elimination on the reciprocal quotient (2026-12-15)

Same New Hard order-six sequence and two-orbit route. This is a
conditional escape theorem for a cut, NOT a construction of a valid
global arithmetic cut. No new interpolation, external axiom or CI.

Use r=s/(p+68), t=p/(p+68)^2, s=x+y, p=xy. The preceding
TORIC_ANALYTIC_TRACE_BOUNDS.md gives at a hypothetical even zero
  z=1+r !=0, |z|=n sqrt(t)/(sqrt(17) 65^(n/2)),
  t>=1/272, log t < 2^53*(1+log(2n)).
Moreover w=((8+i)/(8-i))^n, |w|=1,
  t=w/(68*(1+w)^2), w!=-1.
All these statements are on the original orbit.

## 1. Direct escape theorem in quotient coordinates

Put L=2^100. Let H be a nonzero Gaussian-integer polynomial in r,t,
with total degree <=L and log(max(1,max coefficient modulus))<=L.
Then H(r_n,t_n) cannot vanish at a hypothetical even zero of u(n)
with n>=2^1024.

Translate H(r,t) to H(z-1,t) and remove its maximal power z^k.
The remaining nonzero Q(z,t) has total degree <=L and
R(t)=Q(0,t) is a nonzero polynomial. At a hypothetical common
zero, Q(z_n,t_n)=0, since z_n!=0. The coefficient l1 norm of Q
is <= (L+1)^2*exp(L)*2^L < exp(3L), by binomial expansion.
There is no multivariable factor-height estimate required.

Write m=deg R and define the one-variable Gaussian polynomial
  W(w)=[68(1+w)^2]^m R(w/[68(1+w)^2]).
It is nonzero (the substituted rational function is nonconstant),
degree <=2L, and its coefficient l1 norm is
<= exp(3L)*272^L < exp(10L).
Also W(w_n)!=0: the denominator (8-i)^n of the reduced Gaussian
fraction w_n would otherwise divide the leading coefficient,
whose norm is <exp(20L), whereas the denominator norm is 65^n.
The constant W case is immediate.

Each nonzero root rho of W has absolute logarithmic Weil height
<=20L, from W times its coefficient conjugate and the usual
Mahler measure bound by coefficient l1 norm. The field
Q(i,rho) has degree D<=4L. Use the same published complex
multiplicative Matveev estimate as TORIC_RESULTANT_ESCAPE.md,
for alpha^n/rho-1, alpha=(8+i)/(8-i), which is nonzero.
h(alpha)<=log(65)<5; h(1/rho)=h(rho)<=20L.
The principal complex log is bounded by D*h+pi.
Safe modified heights are A1=32L, A2=128L^2.
With 1+log D<2^7, the prefactor is bounded by
  2^42 * 2^204 * 2^7 * 2^105 * 2^207 = 2^565.
As log|rho|>=-80L^2, we obtain
  log|w_n-rho| > -2^566*(1+log(2n)).
Roots at zero contribute zero to log|W(w_n)|; the leading
coefficient has modulus >=1. Multiplying at most 2L root factors,
then dividing by the denominator whose modulus is <=272^m,
gives the strict lower bound
  log|R(t_n)| > -2^668*(1+log(2n)).

On the other hand, with ell=1+log(2n), the prior t bound and
log(65)>4 imply
  log|z_n| < log n-2n+2^52*ell.
For n>=2^1024 this is negative. At Q(z_n,t_n)=0,
all terms in Q(z_n,t_n)-Q(0,t_n) have positive z exponent, so
  |R(t_n)| <= |z_n|*exp(3L)*max(1,t_n)^L.
Consequently
  log|R(t_n)| < -2n+2^156*ell.
Combining the strict upper and lower bounds requires
  n < 2^671*(1+log(2n)).
If 2^b<=n<2^(b+1), b>=1024, then ell<b+3, and
2^671*(b+4)<2^b by induction starting at b=1024.
Contradiction. This proves conditional escape on the entire
archived tail. The complex Matveev invocation uses the earlier
classical theorem citation; the new proof is not Lean-audited.

## 2. Conversion of a general cut to the quotient

For any nonzero P(x,y) over Q(i), form the symmetric product
P(x,y)P(y,x)=S(x+y,xy). Set
  E(r,p)=S(r(p+68),p)
  J(r,t)=Res_p(E(r,p), t*p^2+(136t-1)*p+4624t).
J is a nonzero polynomial: r,t are algebraically independent
in the rational function field, and the quadratic is irreducible
over Q(i)(r,t), with discriminant 1-272t, not a square.
Substituting generic p and r, E is nonzero, so the two
polynomials have no common factor in Q(i)(r,t)[p].
On the chart xy!=0 and xy!=-68, P(x,y)=0 implies J(r,t)=0
by the resultant common-root property. This is an exact
construction, not interpolation. Clearing Gaussian rational
denominators yields a Gaussian-integer quotient cut.
The degrees and coefficient heights of the actual J must
be checked against the budget in section 1. No generic claim
that every previous budget automatically survives this conversion.
A factor supported only outside the chart is irrelevant on the orbit.

The practical simplification is a one-variable R on the boundary
r=-1; translating and removing powers of z uses only binomial
arithmetic. It does NOT prove that the orbit satisfies an
exceptional polynomial, and does NOT prove the global height
inequality. It is an alternate exact certificate path for an
actual returned or constructed cut.

Local exact SymPy check: six direct examples and five quotient
resultant conversions; integer majorants checked. No formal
Lean verification of this new theorem. Original solver unchanged.
GitHub Actions remain disabled. No cloud compute requested.
Reproduce: python verify_quotient_boundary_escape.py
