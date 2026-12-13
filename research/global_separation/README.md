# Global separation experiment — 2026-12-13

Research branch; not a claim of a solution to the hard Skolem instance.

## Exact phase curve

For the harder sequence u(n)=n+68 Re((8+i)^n)+2 Re((4+i)(-4+7i)^n),
the already established mod-48 gate restricts a zero to n=4 mod 48.
Let U=2-i, V=3+2i. Then UV=8+i and -U conjugate(V)=-4+7i.
For even n put a=U^n, b=V^n, X=a/conjugate(a), Y=b/conjugate(b).
Both X and Y have modulus one. Direct expansion gives

    (u(n)-n)/(conjugate(a) conjugate(b))
      = (34 X+4-i)Y + (4+i)X+34.

Define the fractional linear map

    T(X) = -((4+i)X+34)/(34X+4-i).

The denominator is nonzero on the unit circle, with modulus >=34-sqrt(17).
The numerator has the same modulus as the denominator, since
(4+i)X+34 = X conjugate(34X+4-i) when |X|=1.
Hence T maps the unit circle to itself, and an exact zero requires

    |Y-T(X)| = n/(65^(n/2) |34X+4-i|)
             <= n/((34-sqrt(17))*65^(n/2)).

This is a necessary condition, not sufficient, because the exact complex
phase of the residual matters too. A computable global lower bound on
the phase distance larger than this exponentially small threshold
would exclude all sufficiently large zero indices.

The two independent rotations are dense on the two-torus, even on the
subsequence n=4+48j. Indeed U/conj(U) and V/conj(V) are multiplicatively
independent modulo roots of unity: unique factorization in Z[i] and the
distinct Gaussian primes above 5 and 13 force any relation's two exponents
to be zero. Kronecker's density theorem applies to the 48th powers.
Therefore the infimum of |Y-T(X)| along this subsequence is zero.
An index-independent positive lower bound cannot work. This does not
rule out a decaying, effective Diophantine lower bound.

## Relative angular velocity (continuous extension, diagnostic)

Write X(t)=exp(-i alpha t), Y(t)=exp(i beta t), with
alpha=2 atan(1/2), beta=2 atan(2/3). The map T reverses orientation
on the unit circle. Its angular derivative in absolute value is
1139/|34X+4-i|^2, so the unwrapped relative phase velocity is

    v(t) = beta - alpha*1139/|34X(t)+4-i|^2.

Its extrema, obtained from the denominator's exact range, are

    beta - alpha*(34+sqrt(17))/(34-sqrt(17)) ~= -0.00722934 rad/index,
    beta - alpha*(34-sqrt(17))/(34+sqrt(17)) ~=  0.44928841 rad/index.

Thus the relative phase is not monotone. Approximately 6.31 percent
of a complete X rotation has negative relative velocity. This is a
real geometric stalling/reversal phenomenon, not a proof of nonvanishing.
The numeric values are diagnostic; no physical Keplerian law is assumed.

## Exact lower bound by CRT navigation

Run from the repository root:

    python research/global_separation/crt_bound.py --prime-limit 997 --output reproduced_crt_997.json

The checked report crt_bound_997.json contains the full 184-step chain.
All indices n<12 are checked with exact integers. Each step refines a
necessary residue r modulo L to a unique residue modulo L*q, where q is
prime. To verify the inductive step, check equality of the complete
Gaussian root state at T and T+L modulo q^j (or q^j/2 for q=2, since
the orbital correction is even). Deterministic multiplication propagates
the equality for every n>=T. For n in the old residue class, the orbital
correction is constant along shifts L modulo q^j. The n term changes by
L. Since L contains exactly q^(j-1), precisely one next digit satisfies
the congruence, computed by a modular inverse. The report verifies the
actual state return, not just a theoretical period formula. The final
residue is also checked against the entire combined modulus.

All potential zeros thus lie in one arithmetic progression whose first
nonnegative admissible index is approximately 1.565349536e423 (424 digits).
The modulus is approximately 5.082894111e423. This is a rigorous necessary
lower bound via exact arithmetic and induction, not an upper bound or
a machine-checked proof of the whole infinite chain. The first possible
index satisfies every tested modular constraint but has NOT been shown
to be a zero. The procedure is related to existing p-adic/CRT profiles;
no novelty or priority claim.

## Formal verification

GlobalSeparation.lean checks the polynomial projection identity, conjugate
numerator, equality of norms, the uniform denominator lower bound
norm(den(a)) >= 29^2 norm(a), and the elementary CRT zero-difference
lemma. Lean 4.35.0, exit 0; standard axioms only, no sorryAx.
The density argument, the continuous velocity formulas and the full
184-step CRT induction-to-Python correspondence are not formalized.

## Global missing piece

A lower bound on the candidate index cannot settle the sequence without
an independent effective upper bound, or an exact obstruction valid for
all remaining indices. The nondegenerate Skolem-Mahler-Lech theorem gives
finiteness, not a computable last possible zero in general. Ordinary
density and finite experiments cannot replace an effective separation
theorem. The next target is an effective lower bound on |Y-T(X)| along
the synchronized integer orbit, or an alternative exact invariant.
See https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/html/LIPIcs.MFCS.2025.71/LIPIcs.MFCS.2025.71.html
