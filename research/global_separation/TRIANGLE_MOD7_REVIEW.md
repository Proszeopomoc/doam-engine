# Return to original orbital geometry: cone and triangle review

2026-12-15. Owner asked to resume actual mathematics and avoid
duplicating old scalar/vector, cone and angular-velocity studies.
Read the local archive D:/SKOLEM_NEW_HARD_ORDER6/audits, including
20261213_hard6_opposed_light_cones/report.json,
20261213_hard6_kepler_normal_rotation/report.json,
20261213_hard6_joint_triangle_area/report.json,
20261213_hard6_dependency_quartic_scale/report.json,
20261213_hard6_schur_genus_one/report.json and
20261213_lean4_hard6_joint_square_elimination/README.md.
Also PROJECTIVE_SQUARE.md and VECTOR_ORBIT.md in doam-engine.
These confirm that opposite light cones, Kepler constraints,
spatial normals, exact two-triangle area, rational charts/Pell,
and joint square elimination were already investigated.
No usable effective upper index bound was obtained by those routes.

For the original recurrence, even n, set U=2-i,V=3+2i,
A=UV=8+i,B=-U*conj(V)=-4+7i. Put u=U^n, M=5^n,
C=34*u+(4-i)*conj(u), q=N(C). Then
W13=34*A^n+conj((4+i)*B^n)=V^n*C.
At a zero Re(W13)=-n/2. The archived reduced triangle discriminant is
D=4624*M*q-(1139*M+q)^2.
For ACTUAL q, the identity
D=(68*Im((4+i)*u^2))^2
holds identically, without the zero condition: expand
|C-34*u|^2=17*M to get 68*Re(u*conj(C))=1139*M+q,
then use the norm identity. The archived triangle test is meaningful
when q is the reconstructed candidate q* derived from the hypothesized
real coordinate -n/2 and the centered 13-adic residue, not when it is
simply the norm of the actual orbital vector.

On every surviving gate n=4 mod48, n=2 mod7, exact residue
calculation gives U^n=4i,V^n=i,A^n=3,B^n=4 mod7,
P=34*A^n=4,Q=(4+i)*B^n=2+4i, W13=6+3i,W5=6+4i.
M=2,N=13^n=1 mod7. Thus q13=3,q5=5, q13*q5=1 mod7.
The real coordinate 6 is exactly -n/2 mod7. The actual
triangle D=2 mod7, a square. By contrast N-M=6 is nonsquare.
The artificial equation x^2=13^n-5^n has no integer solution
on this gate but does NOT follow from u(n)=0; the actual norm
identity is compatible with mod7. This checks the proposed
Pythagorean bridge rather than claiming a new global theorem.
The script verifies the 48-period identities and the symbolic
Lagrange identity, with no index scan or new engine work.

The actual independent obligation remains a quantitative estimate
on the reconstructed joint contact / centered residue, or a usable
upper bound below 2^37767. Do not equate geometry or an additional
re-expression with a reduction of the upper bound. No new formal
Lean result claimed; all prior proofs and limits unchanged.
GitHub Actions remain disabled.
