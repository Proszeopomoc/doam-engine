# Concrete prescribed-constant toric Vojta input and cut probe

2026-12-14. Same original New Hard order-six sequence. No external
result is introduced as a new axiom. No global proof is claimed.

## 1. Verified previous checkpoint

ToricResultantBudget strict 4/4 PASS, CI 49387156342,
job 152001188319, commit 564dabee79d0fdf19025110a4c31650d289d10b8.
The first audit had a wrong namespace prefix, fixed without changing
the axioms or mathematical source. Two lemmas are axiom-free; the
other two use only propext and Quot.sound. This is the integer
budget, not a Lean formalization of the entire Matveev proof.
The previous bilinear 13/13 and strip 6/6 PASS remain unchanged.

## 2. Actual upstream solver and its limits

Pinned source openai/math 0a7d702ba75db81ba09de7600adeefcd637588c1:
lean/OAI/NumberTheory/EffectiveVojta/Main.lean defines config,
solve, prescribe and algorithms_correct. ProofSearchAlgorithms.lean
defines prescribeStep and uses Nat.rfindOpt to enumerate steps.
ManySortedModel/SolutionSearch.lean decodes a possible output and
a certification stage from the natural-number step index and runs
HerbrandSearch.check. The proof of termination is conditional on
a correctly encoded geometric Problem. This is proof search, not
a direct numerical formula or a degree/height complexity bound.
No output has been computed for the toric surface yet.

Earlier P1 probe CI 49162358378 passed payload type-check but was
interrupted while building Main, runner shutdown exit 143; the
bounded solver step did not run. The new separate workflow reuses
pinned Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612
and the 1327-module source closure. It saves a partial dependency
checkpoint before building Main, attempts the concrete payload
type-check and a bounded solver probe. No change to prior workflows
or to the external source. A bounded timeout or no result in the
first steps is not a refutation of the existence theorem.

## 3. Concrete data: one affine patch and Segre contact

X=P1 x P1, base Q(i), primitive element i with minpoly t^2+1.
Take the single affine patch A2 with coordinates x,y; every
actual orbital point lies in it. The upstream Problem requires
a nonempty list of affine patches in the isomorphism locus, not
a cover of all of X. Take f=id, candidate height bundle H=O(1,1).
Use the Segre tuple [1,x,y,xy] for both positive height recipes,
and [1] for the negative recipes. K_X+D is O(1,1) classically.
The homogeneous contact equation in ordered coordinates
[z0:z1:z2:z3] is

    B = z0*z3*(z3+z1+z2+68*z0).

It restricts to xy*(xy+x+y+68) on A2 and cuts out the four
coordinate rulings and the (1,1) graph on the Segre surface.
In homogeneous product coordinates [a:b],[c:d], it is
a*b*c*d*(a*c+a*d+b*c+68*b*d).
The equation is primitive, cubic, and its graph avoids all four
corners. The determinant 67 proves smoothness of that graph.
Exclude all finite places over 2,5,13,17,67 via guard constants.
Take relative field degree b=1, epsilon=1/2, prescribed C=-1.

At an actual even positive zero, write x=X/D,y=Y/E as in the
verified orbital module. The Segre height in its intended
standard presentation is h=n/2*log65+log68. This follows by
multiplying the local maxima for [1,x] and [1,y], using the
coprime Gaussian denominators and both complex moduli sqrt68.
Away from S all coordinates are units, and contact with B
can occur only at a prime dividing n, since the homogeneous
boundary G_h=-2n. Normalized contact is at most log n.
The normalized discriminant of Q(i) is log2.
Thus a zero outside a correct arithmetic cut would imply
h/2 <= log n+log2-1. But h/2>n, and log n<=n-1 for n>=1,
so this is impossible. The cut must contain every hypothetical
positive even zero. Its affine polynomial is nonzero if the cut
is proper. If the decoded polynomial satisfies the explicit
resultant budget in TORIC_RESULTANT_ESCAPE.md, the archived
lower bound and Matveev argument would close the sequence.

These are mathematical identifications. The full actual
Problem.Encoded proof (scheme, SNC, line bundle presentations,
height normalization and contact) has NOT been completed.
ToricVojtaInput.lean is a candidate finite code, not that proof.
verify_toric_vojta_input.py independently checks the homogeneous
identities, corners, determinant, and 65 exact original readouts.

## 4. Arithmetic cut is NOT the four geometric exceptional lines

Important negative control:
P0=(x+1)(x+68)(y+1)(y+68) has bidegree (2,2), but cannot be
a correct arithmetic cut for this presentation and C=-1.
For example (x,y)=(-2,-2) has G=68, B=272, and every prime
dividing B is excluded. It is not on D or P0=0. Its height
is log4, so the claimed inequality would read
log4 <= log4-1, impossible.

For integer pairs -8<=x,y<=8, with x*y*G nonzero, define
H=|xy| and R=radical of |xy*G| outside the excluded primes.
The Segre tuple is primitive, height log H; contact<=log R.
If H>=R^2, then h/2>=log R>log R+log2-1. Any valid arithmetic
cut for this precise presentation must vanish on the pair.
Exact enumeration finds 66 such mandatory points, of which
47 are missed by P0. The independent JS and Python counts
agree. This is NOT a set of recurrence zeros; it is an
arithmetic validity test for a proposed cut on the surface.
Do not assume the geometric exceptional locus is the arithmetic
cut returned by the solver.

## 5. Decoder and bounded run

decode_toric_cut.py decodes the actual Poly list-of-terms
format, evaluates coefficients at i with rational arithmetic,
drops out-of-range variable terms exactly as upstream,
combines duplicate monomials, clears denominators and removes
integer content. It rejects zero polynomials and wrong patch
indices. It tests deg_x+deg_y<=2^100 and a sufficient squared
coefficient norm bit-length bound for log H<=2^100, and
evaluates all 66 mandatory points exactly. A candidate missing
any point is rejected. Passing the point test is necessary,
not sufficient for correctness of a cut. Self-test P0 has
degree sum 4, max squared norm 22667121 (25 bits), and is
explicitly labelled NEGATIVE CONTROL (47 missed points).

ToricVojtaProbe attempts to reconstruct the upstream explicit
Config as an executable definition, check its identity, test
one stage of the known-invalid negative control (acceptance
would stop with an error) and 16 ordinary solver steps. These
are intentionally bounded experiments; not an exhaustive
search and not a proof of feasibility. An accepted candidate
is saved and decoded separately. No successful solver step
is claimed at this checkpoint. The actual solver compilation
and the candidate input type-check are pending in the new
toric-vojta.yml workflow.

Next priority: establish the actual scheme-level encoding
and obtain a solver-produced arithmetic cut. Do not spend
effort increasing the already sufficient resultant budget
without knowing the returned polynomial. No change to
the trust policy, no new prime tables or root digits.

Reproduce exact checks (no Lean dependency):
    python decode_toric_cut.py
    python verify_toric_vojta_input.py

Hashes:
- ToricVojtaInput.lean: 72f49920f9aa804594fd375ce9d5b9a42953b8beb06d31f1e5b149a379788017
- ToricVojtaProbe.lean: fea9f25fe3330ff8aafdc058110d4f6e7e481daf49c063f41526be631b1fece3
- decode_toric_cut.py: 78a2a2014109e3daed87ce017ada96135dcee5d21433adce88e2aac11f5eed20
- toric_cut_decode_report.json: 717204d8cc130134b0bb91ea6c8c49e83d931e997566b26e558d7fd422282927
- verify_toric_vojta_input.py: b0f0d9406a1f0bb030f6371c9c998fbf35c23613031167cf3c999ffe227aa1cd
- toric_vojta_input_checks.json: 2a42f694f9d8bd5985855cf0a6c2cd4fbd28422cef24b6a6939a1af9a2d501e6
