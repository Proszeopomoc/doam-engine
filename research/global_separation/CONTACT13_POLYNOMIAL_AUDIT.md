# Concrete 13-adic contact: polynomial relation exclusion

Same New Hard order-six sequence throughout. This is a negative
diagnostic for one proposed effective separation route, NOT a
global solution, and NOT an expansion of the prime tables.

At a hypothetical zero the prior analytic contact argument gives
v13(n-gamma13)=n. If the unit-part root gamma13 is algebraic
irrational with an integer minimal polynomial P of degree d and
maximum absolute coefficient H, then P(n) is nonzero and
13^n divides P(n). For n>=1 this implies

    13^n <= |P(n)| <= (d+1)*H*n^d.

This would give an effective bound if usable d,H were proved.
The construction of gamma13 and analytic contact identification
are not yet formalized in full in Lean. Do NOT assume algebraicity.

## Exact diagnostic using existing archive

Extract the verified archive index r_full and square root J of -1
from ConcreteArchiveNative.lean. Set m=13^2048, r=r_full mod m.
Independently verify J^2=-1 mod m, J=5 mod13, r_full=4 mod48,
and the actual split13 unit expression vanishes mod m at r_full.
The exponent uses r_full mod(12*m), NOT r alone: this retains the
torsion phase. No extra Hensel digits are computed.

A polynomial with degree <=16, represented by a row a of 17
integer coefficients, satisfies P(r)=0 mod m iff a belongs
to the lattice with rows (m,0,...,0) and
(-r^k mod m,0,...,1 at position k,...,0), k=1..16.
This lattice has determinant m. FLINT LLL gives a new basis R;
check determinant and each evaluation exactly. All successive
Gram determinant ratios are checked by exact rational arithmetic.
The minimum ratio exceeds 17*(2^256)^2 with floor log2 margin 375.

A stronger independently checkable dual certificate T is
computed from the rational inverse of R. It has integer entries.
Verify T*R=m I, and T[i,j]=r^i*T[0,j] mod m for every i,j.
Let H=floor((m-1)/max_j sum_i |T[i,j]|). H has floor log2 442.
For any coefficient row a with |a_i|<=H and P(r)=0 mod m,
every component of a*T is divisible by m, but has absolute
value strictly less than m. Hence a*T=0; multiplying by R
gives m*a=0, so a=0. This proof requires no claim about LLL
optimality and no floating point inequality.

Therefore NO nonzero integer polynomial of degree <=16 with
all coefficient absolute values <=2^440 can vanish at the
archived residue modulo 13^2048. In particular none can be
a polynomial relation for the corresponding 13-adic unit
root having that residue. This does not establish transcendence
and does not imply the desired contact inequality for all n.
The pure-integer replay verifies every dual identity and the
original archive residue using only the Python standard library.
The lattice and dual argument are not yet formalized in Lean.

## Compilation status

AngularFermatBridge verified 16/16 strict (49371381324).
UniversalAngularSeed first CI 49372892863 failed on commutativity
and characteristic-p cast proofs. Repair d1cec5f, CI 49374581288:
the norm seed evaluation and Bezout reports are standard-axiom
only; full audit failed at the two branches of the scalar
nonzero goal. No full PASS claimed. Repair 8212103 rewrites the
local scalar using explicit if_pos/if_neg equalities before
cast_pow/cast_one; new CI pending.
Integrated 997-smooth audit 49368966448 is still in its final
finite certificate step. No modified trust policy.

## Next mathematical priority

The lattice check excludes a low-degree, modest-height
algebraic shortcut, not the general polynomial route.
The known S-part theorem gives only an ineffective cutoff;
the existing three-term local cancellation prevents a direct
two-logarithm reduction. Recent public announcements of
effective Subspace/Skolem results have not supplied a verified
proof usable here. Do not treat announced statements as axioms.
Seek independent effective control of the actual contact
or a global contradiction using the all-prime identity.
No global separation estimate obtained in this step.

## Reproduction

From research/global_separation:
    python contact13_polynomial_lattice.py
    python verify_contact13_dual.py
    python verify_contact13_certificate.py
The first two use FLINT (PC dependency directory is included);
the last uses only Python standard library and saved certificates.

SHA256:
- contact13_polynomial_lattice.py: 6e34083881932d76d7fe045e6c5ee502f7fc878135ff03c6e01e919160c1541f
- contact13_polynomial_lattice_results.json: a33549199010bda419a31912531e02232f3dd2de1cd7696dbcd3365d01edf2a4
- verify_contact13_dual.py: edc6560d8a121c01e09f431101335299d95da56bf2cfdeab555ab2abb2f7667b
- contact13_dual_certificate.json: 6b4b7f4c646bdb742b813358ea0d6d9894d25fec147cea719b81d2d17b4da318
- verify_contact13_certificate.py: 8e957f9031a0040086aa948948f935152ac4dd6cc6652156ecdb3ee643b9886a
- UniversalAngularSeed.lean: 27c10117a1601f502b20e78517c0d291bcf3e69fb8164a0d8c9fcae61065fc02
