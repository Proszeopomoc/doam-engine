# Second independent orbital row: exact structural audit (2026-12-15)

Original New Hard order-six sequence, unchanged.
u(n)=n+68 Re((8+i)^n)+2 Re((4+i)*(-4+7i)^n).
Owner PC only; no engine development, no GitHub Actions.

Source checked: Piotr Bacik, Anton Varonka, On the Subspace
Orbit Problem and the Simultaneous Skolem Problem, LICS 2026,
DOI 10.4230/LIPIcs.LICS.2026.8, Theorems 2, 18-20.
https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/html/LIPIcs.LICS.2026.8/LIPIcs.LICS.2026.8.html
Theorem 18 establishes MSTV-reducibility of SimSkolem(6,2).
It needs two independent sequences in the common order-six
space; a repeated equation, or an identity identically zero
along the orbit, cannot supply the second one. The paper's
Theorems 19,20 treat (9,4),(12,6), and Theorem 2 gives the
logarithmic sufficient criterion. No external theorem has been
added to Lean or assumed to have produced a numerical bound.

## Exact real geometry

At even n=2k set P=34*A^n=x+iy, Q=(4+i)*B^n=z+iw,
R=65^(n/2), A=8+i, B=-4+7i.
Then N(P)=1156*R^2, N(Q)=17*R^2, and u(n)=0 iff x+z+k=0.
For any 0<k<R, consider all real points on the two exact
circles satisfying this affine section, not just actual powers.
If an affine row A*x+B*y+C*z+D*w+E*k+G vanishes everywhere on
this section, circle_section_rigidity proves B=D=0, A=C,
(E-C)*k+G=0. Proof: at x=0,z=-k take independent signs of
the two nonzero imaginary coordinates; then compare x=-k,z=0.
Thus with k fixed the only linear constraints are the original
section and the fixed k coordinate. This does not show that the
integer synchronized orbit lacks another relation.

## Modular bilinear geometry

For U=2-i,V=3+2i, U^n=a+ib,V^n=c+id, the original readout
u(2k)=2*(k+F), F=38ac+ad-bc-30bd is already verified in
ToricRationalCore.lean. Modulo7 on n=4 mod48,n=2 mod7,
the residues are a=0,b=4,c=0,d=1. Use the relaxed integer coset
a=7x,b=4+7y,c=7z,d=1+7w, k=-F. All such k are 1 mod7.
coset_row_rigidity proves for ANY nonzero integer modulus m
and fixed residue tuple, any constant coefficient row
A*ac+B*ad+C*bc+D*bd+E*k+G vanishing on the whole coset has
(A,B,C,D,E,G)=E*(38,1,-1,-30,1,0).
Nine evaluations and four mixed finite differences prove this
exactly; no enumeration over actual indices. The mod7
specialization and gate have separate theorems.
Any finite polynomial congruences holding at a base point
are preserved in its full coset modulo their common modulus.
The coset is a relaxation: it does NOT impose exact norms
5^n,13^n or membership in the synchronized powers.
The real-section and coset barriers are separate, not a proof
that their combined arithmetic constraints admit no second row.
cancel_coordinate formalizes the elementary elimination that
could be used if a genuine second relation were obtained.
Five strict Lean theorems PASS.

## Monomial exponential lift

A natural proposed way to add more equations is to multiply the
original readout by different exponential monomials rho^n.
On the even or 48-step orbit, the four exponential bases
lambda_i are distinct and have common modulus >1. For a finite
nonempty set S of s distinct nonzero shifts, every shifted row
contains a term of degree 1 in the index at its base rho;
it also contains the four shifted exponential bases rho*lambda_i.
Let T be the union of S and all shifted bases. Choose a shift
of largest complex modulus. Its four shifted bases are distinct,
outside S, and in T. Hence |T|>=s+4. The common characteristic
space has dimension d>=|T|+s>=2s+4 (multiplicity two at every
shift because of the linear index factor). The number k of
independent rows is <=s. This counting applies to the distinct
root support representation, in particular monomial shifts in
the original nondegenerate multiplicative group after restricting
to the surviving gate. It is not a classification of arbitrary
nonlinear embeddings or all possible degeneracy reductions.

SecondOrbitLift.lean proves the finite-support growth for any
additive group with increasing integer grade, the dimension
bound with explicit multiplicity premise, exclusion of the
three listed pairs, and the inequality d^2<3^(d-k). To apply the
abstract grade lemma use magnitude ordering (or an integer grade
from floor of log magnitude in units of log of the common root
modulus). The arithmetic inequality excludes the sufficient
condition d-k<=2 log_3(d) in Theorem 2. Thus simply multiplying
by monomials cannot force the instance into these particular
decidability criteria. This is NOT a proof of undecidability or
an exclusion of all other MSTV reductions.
Five strict Lean theorems PASS; first failed induction proof
repaired by removing an unnecessary dependent hypothesis.

## Status

Ten new strict Lean theorems; no sorryAx; standard axioms only.
No second independent row for the ACTUAL sequence obtained.
No new lower bound, no new upper bound. The original 183
theorems and all prior work remain unchanged.
The next meaningful step would be a genuinely new exact
arithmetic relation using the synchronized powers, rather than
real circle intersections, finite congruences alone, or simple
monomial lifting. Alternatively retain the original independent
effective separation target. Do not claim Theorem 18 resolves
the given one-row instance.
