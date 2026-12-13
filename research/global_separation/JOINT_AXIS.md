# Joint axis: complete formal per-index obstruction (2026-12-13)

## What is new
JointAxisCore.lean connects the two modular projections to the actual
hard sequence, rather than only proving generic projection identities.
For every even index n=2k>0, the required Hensel branches exist and are
unique modulo 5^n and 13^n. The proofs use integer arithmetic only.

At a hypothetical zero W_k=-k+i w, the two residue equations are
w=-I*(k+E) mod 5^(2k) and w=-J*k mod 13^(2k),
where I^2=-1, I=2 mod 5; J^2=-1, J=5 mod 13, and
E=(4-I)*(4+7I)^(2k) mod 5^(2k).
The two projections give one centered residue r modulo 65^(2k).

The new annulus theorem uses both norm bounds:
841*R^2 <= k^2+w^2 <= 1521*R^2, R=65^k.
Since k^2<=R and R>=1, integrality implies
29*R <= |w| <= 39*R.
In particular, the old interval [-39R,39R] can be replaced by two
intervals [-39R,-29R] and [29R,39R].
Their total real length is 20R rather than 78R (factor 3.9 reduction).
This is a width calculation, NOT a probability bound.

For k>=2, 78R<65^(2k). A checked centered residue r must then equal
the imaginary coordinate w of any actual zero.
The theorem hard_nonzero_of_axis proves that if
|r|<29R or |r|>39R, then hard(2k) is nonzero.
All arithmetic hypotheses are exact modular certificate obligations;
there is no assumed separation theorem, numerical approximation,
or additional axiom. This is a uniform soundness theorem for
per-index certificates, NOT a proof of nonvanishing at every index.

## Verification
Lean 4.35.0 on DESKTOP-688UDEC:
JointAxisCore.lean compiled (exit 0; final direct check 4.44 s).
Printed axiom reports for branch, proj_annihilate, projection5,
projection13, annulus, hard_annulus, hard_zero_joint, branch_unique,
join65, hard_nonzero_of_axis all contain only
[propext, Classical.choice, Quot.sound].

joint_axis_certificates.py generates concrete modular certificates
for n=4,52,100 and the file JointAxisExamples.lean.
All three certificates are outside the outer radius.
The actual Lean kernel accepted certificate_4, certificate_52 and
certificate_100 (EXAMPLE_LEAN_EXIT=0; sequential build/check 8.75 s).
All three have only the standard axioms above; no sorryAx.
These examples were already known to be nonzero. They demonstrate
end-to-end certificate checking, not new solved sequences.

## Remaining mathematical barrier
Prove that the deterministic centered residue never belongs to the
two permitted intervals for any remaining CRT candidate.
No such all-index inequality has been established here.
The exponentially shrinking relative width, by itself, does not
exclude an exceptional hit. The modulus has O(n) bits; computing
the residue at a 5478-digit index is still infeasible.
The previous explicit EffectiveABC upper bound remains verified.
No changes to the stable engine or public preprint.
