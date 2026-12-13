# Neighbor-axis separation (2026-12-13)

Scope: research branch, hard order-six recurrence. No global proof
of zero-freeness and no new resolved dataset entries.

## Exact adjacent-residue recurrence and twin experiment
Write n=2k, M_k=65^(2k), R_k=65^k, and let H_k be the CRT root of
-1 modulo M_k which is 2 mod 5 and 5 mod 13 (thus -8 mod 65).
Let lambda=-33+56H_k. The centered joint-axis residue is
r_k = center(-H_k*(k+(4-H_k)*lambda^k),M_k).
The coherent roots at later indices reduce to H_k modulo M_k.
The lower digits therefore satisfy
r_(k+1)+H_k*(k+1) = lambda*(r_k+H_k*k) mod M_k,
and
r_(k+4)+64*r_(k+3)+4094*r_(k+2)-8384*r_(k+1)+4225*r_k=0 mod M_k.
The second identity follows from
(X-1)^2*(X^2+66X+4225).
These recurrences concern low digits only; new high digits enter
when the modulus grows. They are not a constant-speed law.

Changing the coefficient 34 of (8+i)^n to 32,33,35,36 preserves the
joint residue, since that entire Gaussian power is annihilated by
the projection. The original sequence values differ by integer
multiples of 2 Re((8+i)^n); their order is not fixed.
No monotonic comparison or universal transfer of zero-freeness follows.

neighbor_axis.py / neighbor_axis_results.json: exact Python scan
of 5000 even indices up to 10000, 4996 fourth-order checks, and
2500 coefficient-twin checks. At the 500 twin-test indices the
values increase with the coefficient at 248, decrease at 252.
Max linear jump of r/M: 0.9961151204730877 (6780 -> 6782).
Max shortest-circle jump: 0.49996594734998834 (8718 -> 8720).
On n=4 mod48: maximum shortest-circle jump 0.49737827242041355
(868 -> 916). These are finite sample extrema, not global maxima.
The displayed decimals approximate exact fraction comparisons.
Runtime 98.8006 s. The recurrence and twin tests here are Python
checks, not separately formalized recurrence theorems.

## New unconditional neighbor obstruction

For actual axis certificates the low 5-adic branch is I=57 mod125.
It follows that r_k = -57*k+3021*34^k mod125.
The 13-adic branch obeys r_k = -J_k*k mod13^(2k),
and its coherent root J at a later index reduces to J_k.

1. For h=1 or 24, the second difference
S=r_(k+2h)-2*r_(k+h)+r_k is divisible by 13^(2k),
but is NOT divisible by 125, since it is congruent to
3021*34^k*(34^h-1)^2 mod125 (the fixed factor is nonzero
mod125 and 34 is a unit mod5).
Hence |S|>=13^(2k).
For k>=13 at h=1, or k>=214 at h=24,
39*(1+2*65^h+65^(2h))*65^k <13^(2k).
Consequently three points cannot all satisfy their outer bounds.

2. Stronger: for h=2 or 24, the determinant
D=k*r_(k+h)-(k+h)*r_k is divisible by 13^(2k).
Modulo 5 it is congruent to
3021*34^k*(k*(34^h-1)-h), which is nonzero because h
is even and 5 does not divide h.
Hence |D|>=13^(2k).
For h=2 and k>=16, or h=24 and k>=114,
(k+h)*39*65^k + k*39*65^(k+h) <13^(2k).
Therefore two axis residues cannot both satisfy their outer bounds.
For the mod48 progression this applies to n and n+48 for even
n>=228 (first gate member n=244).
At least one must fail its necessary condition for a zero.
This also shows that potential zeros are isolated at these fixed
offsets. The much finer previous CRT progression already excludes
pairs of actual zeros separated by such a small gap. The stronger
new information concerns the axis-window residues independently
of the full CRT zero gate, not a new exclusion of all candidates.

For a fixed step h=1 or24 the second-gap inequality also implies
max(|r_k/R_k|,|r_(k+h)/R_(k+h)|,|r_(k+2h)/R_(k+2h)|)
>= (169/65)^k/(1+2*65^h+65^(2h)).
Hence along such an infinite progression the radius-normalized
coordinate cannot remain bounded, and its successive jumps cannot
all have a uniform finite bound (otherwise telescoping gives at
most linear growth). This corollary is ordinary mathematics from
the checked gap inequality, not a separately Lean-checked theorem.
For the circumference-normalized coordinate r/M, the trivial
global shortest-arc bound is 1/2, but the scan cannot prove its
exact supremum.

## Formal verification
NeighborAxisCore.lean, Lean 4.35.0 on DESKTOP-688UDEC:
LEAN_EXIT=0, runtime 4.41 s.
Nine printed axiom reports for low125, second_nonzero, second_gap,
window_growth, no_three_windows, pair_nonzero, pair_gap,
pair_window_growth and no_two_windows contain only standard axioms
propext, Classical.choice, Quot.sound. No sorryAx.
The proofs use the already checked JointAxisCore branch uniqueness,
integer divisibility, and exact growth induction.
Prior linked joint-axis CI 49146016448 was SUCCESS.
The new CI adds NeighborAxisCore to the existing linked check.

## Limit
An isolated window hit is still possible under these theorems.
No claim of a final solution. The next research issue is whether
the determinant method can handle the actual enormous CRT step,
or connect one hypothetical hit to a second required hit.
The verified EffectiveABC bound remains unchanged.
Stable engine and published preprint unchanged.
