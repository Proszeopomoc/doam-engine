# Publication note: a non-trivial local obstruction at p = 263

## Scope and reproducibility

Consider the New Hard order-six sequence

    u(n) = n + 68 Re((8+i)^n) + 2 Re((4+i)(-4+7i)^n).

At a hypothetical zero on the previously established index gate, write
n=4+48j, where j is a positive integer. Put e_p=v_p(j).
The following example illustrates an exact local obstruction, not a
proof of global nonvanishing.

For p=263, write j=p^k t when p^k divides j. The common phase period
P=(p^2-1)/gcd(p^2-1,48)=1441 works at each of the three tested powers.
For each k the certificate checks the period of the original
modular Gaussian powers and the entire residue table for t modulo P.

| k | modulus | step in n | number checked | zero phases t modulo P |
|---:|---:|---:|---:|---|
| 1 | 263 | 12624 | 1441 | 52, 72, 245, 258 |
| 2 | 69169 | 3320112 | 1441 | 1031 |
| 3 | 18191447 | 873189456 | 1441 | none |

Thus the counts of surviving phases are 1441 -> 4 -> 1 -> 0.
The tables use different parameter coordinates t=j/p^k.
They must not be interpreted as literal nested subsets of the same
residue coordinate. At k=2 the sole surviving phase 1031 maps to
phase 245 at k=1, since 263*1031=245 modulo 1441. Hence the
corresponding necessary class of j is 71313239 modulo 99672529.
This class survives the recorded joint propagation.

The empty cube table excludes 263^3 dividing j at any actual zero.
It establishes e_263<=2, not e_263=2. The second power is locally
admissible in the recorded tests; existence of an actual zero
or even of a globally admissible index does not follow.

## Exact bit budget

For the 168 primes at most 997, let C_p be the explicitly recorded
upper bound on the exponent e_p. Include p=2,5,13 with caps 0,1,0.
For an index parameter supported only on those primes, its
factorization implies j divides the finite product J=prod(p^C_p).

| stage | primes with cap 0 | cap 1 | cap 2 | bit length of J | bit length of 4+48J |
|---|---:|---:|---:|---:|---:|
| Independent tables including gate primes | 82 | 85 | 1 | 737 | 743 |
| Joint phase propagation including gate primes | 120 | 47 | 1 | 428 | 433 |

The exact arithmetic inequalities are:

    2^736 <= J_initial < 2^737
    2^742 <= 4+48*J_initial < 2^743
    2^427 <= J_joint < 2^428
    2^432 <= 4+48*J_joint < 2^433

In particular the joint cap on n is strictly less than 2^433.
The archived lower threshold has 37768 bits (11370 decimal digits).
The finite-support exclusion uses that archived certificate as a
separate premise, with its native_decide trust level explicitly noted.
It is not a global upper bound and does not settle irrationality.
The products bound all supported parameters, but do not assert
that the largest product itself satisfies the residue gates.

## Formal verification and limitations

The candidate Lean declarations teich_initial_bit_budget and
teich_joint_bit_budget verify exact inequalities for explicit lists
of prime factors. The lists contain 263 twice, 5 once, and omit
all primes of cap zero. The initial and joint lists contain 87
and 49 factors, respectively, counting repetitions.
The declarations teich_initial_index_bound and teich_joint_index_bound
derive index inequalities from the explicit divisibility hypotheses.
The declaration teich_263_phase_link checks the coordinate mapping.
All five require successful strict CI before being called Lean-verified.
The derivation of the complete prime-cap tables and joint propagation
as Lean theorems remains separate and open.

The earlier 176/176 strict audit (run 49341382431) is verified.
The cube-exclusion audit (run 49344227820) subsequently completed:
178/178 PASS, with both cube lemmas using only propext,
Classical.choice and Quot.sound. The bit-budget audit
(run 49347165598) remains pending at this checkpoint.

Data: [full audit ledger](TEICH_AUDIT.md),
[phase tables](teich_smooth_support_results.json),
[joint witnesses](teich_joint_phase_results.json),
[Lean source](GaloisTraceCandidate.lean).
No claim of novelty relative to the published literature is made
for this local example without a separate literature review.
