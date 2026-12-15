# Circle contact and the impossible second lattice intersection
2026-12-15. Original New Hard order-six sequence unchanged.
No new solver engine, no GitHub Actions.

Prior audits of arc caps, crossed tangents, incircles and light
cones (13 Dec) did not force a third integral point.
The circumference/diameter ratio is pi for every circle, so
comparing circumference ratios gives only the radius ratio.

Let n=4+48j=2k, U=2-i, V=3+2i, A=UV, B=-U*conj(V).
P=34*A^n=(x,y), Q=conj((4+i)*B^n)=(z,w).
W=P+Q=(s,t), M=5^n, N=13^n.
At a hypothetical zero s=-k. The two circles with centers 0,W
and squared radii 1156*M*N,17*M*N intersect at P.
The earlier exact grouping gives
W=V^n*C, C=34*U^n+(4-i)*conj(U^n).
Writing U^n=a+ib, q=norm(C)=(38a-b)^2+(30b-a)^2,
we have norm(W)=N*q. These are exact algebraic identities,
not independent constraints imposed on the recurrence.

## Non-tangency (unconditional on this gate)
1156*17*(65^n)^2 = 5 mod7 because 65^n=2 mod7.
By Lagrange's identity, parallel integral radius vectors P,Q
would force (P dot Q)^2=5 mod7, impossible.
Thus the circles intersect transversely, not tangentially.
This holds for all n on the gate, including nonzero readouts.
A zero does NOT force tangency; hence this alone cannot exclude it.

## Unique possible integral intersection at a hypothetical zero
If P'=(u,v) is any second distinct intersection, subtraction
of the circle equations gives the common radical axis:
2 W dot P = norm(W)+1139*M*N, likewise for P'.
Equality of the two norms and of the two dot products implies
P+P' is parallel to W. Since W is nonzero, the second point is
P' = (1+1139*M*N/norm(W))*W-P.
In particular
q*(x+u-s)=1139*M*s.
If P' is integral, then q divides 1139*M*s.
Lean proves that U^n has norm M and on the gate a=3,b=1 mod5.
Consequently q=3 mod5, and explicit Bezout witnesses give
gcd(q,M)=1. Thus q divides 1139*s. But
q>=841*M>1139*k=|1139*s|, s=-k!=0.
Contradiction. The other intersection is not a Gaussian integer.
In fact its x coordinate alone is nonintegral.
Its reduced rational denominator is q/gcd(q,1139*s), so it is
at least q/(1139*k) at a zero.

CircleContactPoint.lean proves the non-tangency, alternative
projection, divisibility, uniqueness, quantitative cofactor norm
and Bezout, and the coordinate recurrence/norm/modular phase of U.
The gate uniqueness theorem uses the explicit exact circle and
cofactor identities above; it is not an end-to-end nonzero theorem.
Sixteen theorem axiom reports, standard axioms only.
Compilation repairs involved integer natAbs casts and residue
period rewrites, not weakened premises.

## Actual limitation
At a hypothetical zero, the known orbital point P is already the
one allowed integral intersection. There is no independent reason
for the reflected second point P' to be integral. Thus ruling it
out gives no upper bound for n, and no new independent linear row.
Do not require both points to be integral as an extra assumption.
No alteration of the 183 baseline, archive lower bound, or
effective upper-bound problem. A proof that another genuinely
distinct integral point is forced would close this particular
construction; that is the unproved obligation.
