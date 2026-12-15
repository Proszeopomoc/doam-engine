# Single-orbit decoder (2026-12-15)

Original New Hard order-six sequence unchanged:
u(n)=n+68 Re((8+i)^n)+2 Re((4+i)*(-4+7i)^n).
On n=4+48j=2k set U^n=a+ib, V^n=c+id, U=2-i,V=3+2i,
M=5^n,N=13^n,R=65^k. P=34 U^n V^n=x+iy,
Q=(4+i) U^n conj(V)^n=z+iw. At a zero s=x+z=-k.

This follows the earlier EXPANDING_AXIS, CIRCLE_CONTACT_POINT,
and JOINT_JACOBIAN_GRID audits. No additional linear row is assumed.

## One imaginary readout from a scalar target and one orbital factor

Define A=38c+d, B=-c-30d, C=38d-c, D=30c-d. Then
s=A*a+B*b, t=y-w=C*a+D*b,
AD-BC=1139*N=17*67*N.
Consequently
  1139*N*a=D*s-B*t,
  1139*N*b=A*t-C*s.

On the entire gate (c,d)=(11,3) modulo13 and (0,1)
modulo17, so A=5 mod13 and A=1 mod17. A is a unit modulo
L=17*N. Also L>78R even at n=4: 17*13^4>78*65^2,
and the ratio 13^n/65^(n/2) is increasing.
The exact norm bounds give |t|<=39R.
At any hypothetical zero,
  A*t+C*k=0 mod L.
The centered residue t=(-C*k*A^(-1)) mod L is therefore
the only possible t; if its absolute value exceeds 39R,
the index cannot be a zero. This uses the fixed factor 17,
not the full determinant or a second imaginary observation.

If t is admissible, use the displayed adjugate equations
to obtain candidate integer a,b, checking divisibility by
1139*N. From those and c,d, both y-w and y+w and all four
coordinates are determined. This is a fixed-index inverse,
using V^n and the zero target. The previous scalar Jacobian
kernel remains valid with both angle variables free.

## Replace evaluation of U^n with norm, root, and phase

Let I^2=-1 mod M with I=2 mod5 (the simple Hensel branch).
For the actual U^n, a+I*b=0 mod M because evaluation i->I
maps (2-i)^n to (2-I)^n, divisible by 5^n.
The actual phase is (a,b)=(0,4) mod7.

Two integer pairs with norm M, the same root projection,
and identical coordinates modulo7 are equal. Indeed the
squared norm of their difference is divisible by M via
the root projection. The difference is 7 times an integer
pair (q,r); M|49(q^2+r^2) and gcd(M,49)=1 imply
M|q^2+r^2. The norm inequality gives
49(q^2+r^2)<=4M. Hence q=r=0.

Lean proves zero_iff_one_orbit: for any such root I,
the scalar zero is equivalent to existence of integers a,b
with a^2+b^2=M, M|a+I*b, a=0,b=4 mod7, and
A*a+B*b=-k. This is an exact alternative test, not just
a necessary norm condition. The Hensel root existence is
standard (simple root at 2 mod5), not re-formalized in this
module. The candidate can be computed without evaluating U^n,
then checked with these arithmetic conditions. All residues and
bounds are exact; no density assumption, ABC constant, or
probability is used.

## Status

SingleOrbitDecoder.lean: 23/23 strict PASS on owner PC,
Lean 4.34.1; only propext, Classical.choice, Quot.sound,
no sorryAx. Initial readout unfold and integer-cast rewriting
errors corrected without weakening premises.
single_orbit_decoder.py: small positive reconstruction controls
using the actual scalar and negative target controls; no new
finite index scan or claimed bound.

This is a new fixed-index reconstruction and an exact one-orbit
arithmetic characterization. It does NOT prove that the candidate
fails for every j. Computing the moduli and remaining V^n still
uses Theta(n) bits. No change to the original recurrence, prior
183-theorem baseline, archive lower bounds, or upper-bound status.
Global next target: uniform exclusion of the centered candidate
or one of its exact divisibility/norm/phase constraints, without
enumerating the astronomical CRT progression.
No GitHub Actions; owner PC only; existing untracked files untouched.

## Root-only first rejection

A^2+C^2=1445*N=85*L. For the unique CRT/Hensel branch J^2=-1 mod L, J=5 mod13, J=4 mod17, the factor A*J+C is a unit modulo L. Factoring (A*J)^2-C^2 therefore proves A*J=C mod L. The first rejection test is simply t=centered(-k*J mod L), |t|<=39R, independent of BOTH orbital evaluations. The inverse and norm/phase checks are still required if this test passes. Four additional strict Lean theorems; no global bound. Root existence follows from the ordinary simple-root Hensel lift and CRT; not formalized here.
