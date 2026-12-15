# Analytic reciprocal quotient (2026-12-15)

Same two-orbit torus, no external theorem introduced. Put
s=x+y, p=xy, G=p+s+68, D=s^2-4p. The involution I sends
(s,p) to (68*s/p,4624/p). On xy != 0 and p != -68 put
r=s/(p+68), t=p/(p+68)^2. Both are invariant under I and swap.
Conversely p satisfies t*p^2+(136*t-1)*p+4624*t=0 and
s=r*(p+68); x,y are the roots of Z^2-s*Z+p. The fibre
has at most four ordered pairs, exactly the symmetry orbit
when the roots and involution are distinct. No information
beyond those symmetries is lost on this chart.

G^2/p=(1+r)^2/t and G(I)=68*G/p.

For any scalar c, the paired factor F*(F composed with I)
has the following quotient equations after multiplication
by the indicated nonzero denominator-clearing factor:

- F=s-c, scale t: 68*r^2-c*r+c^2*t.
- F=p-c, scale t: (c+68)^2*t-c.
- F=G-c, scale t: 68*(1+r)^2-c*(1+r)+c^2*t.
- F=D-c, scale t^2:
  4624*(r^2-4*t)^2-c*(r^2-4*t)*(1-136*t)+c^2*t^2.
- P0=(p+s+1)*(p+68*s+4624), scale t/p:
  1+69*r+68*r^2+4489*t.

All are identities, not fitted coefficients.

For the original even-index orbit x=(8+2i)*(U/conj U)^n,
y=(8-2i)*(V/conj V)^n, U=2-i, V=3+2i,
conjugation is precisely I since |x|^2=|y|^2=68.
Thus r,t are rational, t>=1/272, and p+68 is nonzero:
p=68*((8+i)/(8-i))^n for even n, and the two Gaussian
integers 8+i and 8-i are coprime (a common divisor divides
2i and 16, while their norms are odd). The ratio cannot
have a positive power equal to -1. At n=0 p=68 as well.
G^2/p=|G|^2/68. The established homogeneous readout
G_h=2*(u(n)-n), |DE|^2=65^n gives the exact identity

(1+r_n)^2/t_n = (u(n)-n)^2/(17*65^n).

In particular, at a hypothetical even zero the right-hand
side is n^2/(17*65^n). This is a reduced rational analytic
condition, NOT an independent bound or a proof of nonzero.
The chart excludes p=-68 for general surface points;
a global cut constructed using it must handle that divisor.

Replayed the 98 factors of the archived symmetric candidate
(CI 49525822785). Taking its reciprocal product closes the
341 misses on the 355 reciprocal points identically. These
are images of points that were already covered, so this is
NOT independent validation. No new interpolation. A safe
total degree upper bound for the reciprocal product is
3*143=429: a polynomial of total degree d has bidegrees
each <=d, and clearing reciprocal denominators gives degree
<=2d. The candidate remains uncertified globally.

Local exact SymPy identities and 33 even orbit readouts PASS.
The proof of the global arithmetic inequality, the actual
scheme encoding and full Lean formalization remain open.
The original solver is not interrupted. GitHub Actions
disabled; this result uses only the owner PC.

Reproduce: python verify_analytic_quotient.py
