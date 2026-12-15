# Joint Jacobian and unique orbital grid reconstruction (2026-12-15)

Original New Hard order-six recurrence unchanged. Use n=4+48j=2k,
k=2+24j, R=65^k, U=2-i,V=3+2i. P=34 U^n V^n=x+iy,
Q=(4+i)U^n conj(V)^n=z+iw. At a hypothetical zero s=x+z=-k.
This follows from the earlier exact recurrence readout; the new
module uses the coordinate recurrences from JacobianDyadic.lean.
The original 183-theorem baseline and bounds are not modified.

Read EXPANDING_AXIS.md, JACOBIAN_DYADIC.md, JOINT_DENOMINATOR.md,
and archived joint_triangle_area / joint_full_root_contact reports.
The earlier expanding-axis CRT uses modulus 65^n for a single
imaginary coordinate; the new result is a joint frame inverse
from BOTH complex observations, and a smaller exact scalar test.
It is not a new exclusion of indices beyond the archive.

## 1. Align the independent angular parameters

W5=P+Q, W13=P+conj(Q). In the previous Jacobian audit the
second column of J13 used the angle of conj(Q), not the angle
of Q. For a common angle perturbation (s,t), the aligned rows
are:
  W5:  (-y,-w), (x,z)
  W13: (-y,-w), (x,-z).
This change of sign is necessary. We do not add the two old
matrices without aligning their second parameters.
The common real readout has only one row.

The exact phase residues of (x,y,z,w) on n=4 mod48 are
  mod 5:  (2,4,1,2)
  mod 7:  (4,0,2,4)
  mod 13: (12,8,11,10).
Consequently x,z and x+z are all coprime to every
M=5^a*7^b*13^c. Explicit Bezout proofs and phase induction.

For simultaneous imaginary-row outputs divisible by M,
  M | x*s+z*t and M | x*s-z*t,
addition/subtraction gives M|2*x*s and M|2*z*t.
As 2,x,z are units modulo M, M|s,t.
Thus the combined linear map has NO loss of modular precision,
in contrast with the n-digit worst-case loss for a single
Jacobian from the previous audit. This does not assert a
nonlinear inverse theorem for p-adic exponent interpolation.

## 2. Exact finite inverse (not just derivatives)

Suppose another Gaussian frame (X,Y,Z,W) has exactly the same
two norms, and all three readouts x+z, y+w, y-w are congruent
to their counterparts modulo M. Since 2 is a unit, recover
y,w modulo M. The difference of the two squared norms gives
  s*(x-z)=1139*R^2-y^2+w^2.
Since s=x+z is a unit, recover x-z modulo M, hence x,z.
Lean proves all four coordinate differences divisible by M.
Equivalently, if the three readouts are given, one may use
  y=(Iplus+Iminus)/2, w=(Iplus-Iminus)/2,
  x=(s^2+1139*R^2-y^2+w^2)/(2*s), z=s-x
in Z/MZ. All denominators invertible for the actual gate.
These displayed formulas are ordinary algebra; the finite
inverse uniqueness/divisibility is formalized.

## 3. Combine with the dyadic grid

For a fixed common denominator R, two candidate numerators
in the same half-open cell of width 1/q, and congruent modulo
M, must be identical once q*M >= R. This extends the prior
dyadic cell lemma (M=1). Both inequalities are exact integers.

The two norms of the actual frame are 1156*R^2,17*R^2.
Each real or imaginary coordinate of P is bounded by 34R,
each coordinate of Q by 5R (loose upper bound).
Use M=5^k*7^3*13^k=343*R, rather than 65^n.
Since M>68R, each coordinate in its norm interval has at
most one representative of its residue.
unique_frame proves that another frame with the same two
norms and all three congruences MUST equal the actual frame.
This takes k=n/2 digits at 5 and 13, plus three at 7.
Requires both imaginary observations at this modulus, not
just the individual divisibilities at 5 and 13.

scalar_exact_test proves, for EVERY j>=0,
  x+z=-(2+24j) iff M | x+z+2+24j.
The scalar readout and target lie in [-39R,39R], whose
width is less than M. Thus the original zero test can use
modular arithmetic at this smaller finite modulus. Its bit
length is still Theta(n), not Theta(log n). This is an exact
per-index criterion, not a proof of non-divisibility.

## 4. Remaining obstruction

A zero fixes the common real readout s=-k, but it does not
fix both imaginary observations. In common angular parameters,
the direction (w,-y) annihilates the real row identically.
It is nonzero modulo each of 5,7,13, since w is a unit there.
No-loss inversion is therefore available only with the
additional data; do not infer them from the scalar zero.
Need an independent bound or contradiction for the one
remaining synchronized orbital candidate for all indices,
or actual small ABC constant/exceptional cut. No new bound,
no global proof, no claim of efficient astronomical-index
evaluation. No new finite index scan.

JointJacobianGrid.lean: 25/25 strict PASS, Lean 4.34.1,
only propext, Classical.choice, Quot.sound. Initial error
in rewriting radius_square corrected by explicit exponent
identity. One unused hypothesis warning, harmless. No sorryAx,
no native_decide. Existing untracked work untouched.
Owner PC DESKTOP-688UDEC only, GitHub Actions disabled.
