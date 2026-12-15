# Transfer of Gaussian factors above 17 and the second intersection
2026-12-15. Original New Hard order-six sequence unchanged.
No engine development; owner PC only; no GitHub Actions.

For n=4+48j, put u=(2-i)^n, v=(3+2i)^n, c=4+i.
P=34uv, Q=conj(c)*conj(u)*v, W=P+Q.
The other intersection of the circles centered at 0,W is
P'=W/conj(W)*conj(P) (reflection in the center line).
Non-tangency is already proved in CircleContactPoint.lean.

Transfer the prime over 17:
H=2*c*u+conj(u).
Pstar=2*conj(c)^2*conj(u)*v=(30-16i)*conj(u)*v.
Qstar=conj(c)*u*v.
W=conj(c)*v*H, Wstar=Pstar+Qstar=conj(c)*v*conj(H).
The new pair is integral with precisely the same individual
norms as P,Q. But its center is Wstar, not W.
The restoring rotation is H/conj(H), and the reflected
point is exactly P'=(H/conj(H))*Pstar. The cross-multiplied
identity and norm of Pstar are verified in Lean.

## New unconditional obstruction

Write u=a+ib. Then H=(9a-2b)+i*(2a+7b)=h+il.
The modulus 15470=2*5*7*13*17 suffices. Exact recurrence
and period-48 induction (after n=4) prove u=(-7,-24) mod15470
on the entire gate. Thus H=(-15,-182) mod15470 and
q=N(H)=33349 mod15470.
In particular gcd(q,34)=gcd(q,65)=1, so
gcd(q,N(Pstar))=gcd(q,1156*65^n)=1.
Also q!=0.

The restoring rotation has coordinates
((h^2-l^2)/q,2hl/q).
If it sends ANY integral point of norm 1156*65^n to another
integral point, multiplying by the conjugate of the original
point and using Bezout forces q to divide both h^2-l^2 and 2hl.
Their quotients must satisfy r^2+t^2=1 by Lagrange's identity.
Hence r is -1,0,1. But H is purely imaginary and nonzero
mod5, and purely real and nonzero mod7. The first coordinate
r must therefore be -1 mod5 and +1 mod7. None of the three
integer possibilities works. Contradiction.

This proves no integral restoring rotation for ANY n=4+48j,
without assuming u(n)=0. Together with the exact reflection
identity this excludes integrality of the second geometric
intersection of these particular circles throughout the gate,
not merely at a hypothetical zero. The Lean module checks the
modular/arithmetic and cross-multiplied identities; the final
identification with the geometric reflection is the ordinary
algebraic argument above, not a single combined Lean theorem
on the original recurrence.

## Scope / next obligation

The second point cannot be forced merely by the prime transfer,
conjugation or a lattice-preserving rotation. There is no
independent reason that an original zero would force this
forbidden point to be integral. No new upper/lower index bound.
The direct construction is therefore structurally blocked,
even away from zeros. Any further geometric construction
must use an additional exact consequence of the zero equation,
not just a norm-preserving symmetry. In particular do not
assume that two rational intersections of integral circles
are both integral. Preserve the earlier archive and 183
theorems. No assertion that all geometric methods are impossible.

CircleTransfer17.lean: 12 strict theorem reports; only
propext, Classical.choice, Quot.sound. Initial compilation
required a recursion-depth increase for the finite period
certificate and explicit modular simplification; final clean PASS.
