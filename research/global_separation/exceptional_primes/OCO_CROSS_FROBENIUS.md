# OCO cross-prime Frobenius collapse — 2026-12-16
Baseline 914d8d5. Same New Hard sequence, no changes to assumptions.
New exact arithmetic PASS on owner PC. No prime scan, no new factorization,
no Actions, no Lean certification of this new implication.

## All-prime coupling theorem
At a hypothetical zero let j=s*R with s the <=10000-smooth component
and R the >10000-rough component. For each p|R let e=v_p(R), r=R/p^e.
Let T_p be the exact joint order of (A^(48*s), B^(48*s)) modulo p
in Z[i]/p, with A=8+i, B=-4+7i. Then T_p divides p^2-1.
Say p is collapsed if r is congruent to one of +1,+p,-1,-p modulo T_p.
This definition uses the actual orbit order, not a presumed generic period.
For j=s*p^e*r the two powers are congruent to A^(48*s*delta*p^(e+a)),
B^(48*s*delta*p^(e+a)), where delta=+/-1 and a=0 or 1.
Frobenius fixes both bases for p=1 mod4; for p=3 mod4 it conjugates
them when e+a is odd. It follows that p divides one of four explicit
integers F_{delta,epsilon}(s), epsilon denoting reflection or identity.
Indeed p divides j, and the zero equation reduces to
4+2 Re(CA*A^(48*j))+2 Re(CB*B^(48*j))=0 modulo p,
where CA=34*A^4 and CB=(4+i)*B^4. For delta=+1 this gives the
integer F=4+2 Re(CA*A_epsilon^(48*s))+2 Re(CB*B_epsilon^(48*s)).
For delta=-1 use A^(-k)=conj(A)^k/65^k (likewise B) with k=48*s.
Clear the unit denominator 65^k, obtaining F=4*65^k+
2 Re(CA*conj(A_epsilon)^k)+2 Re(CB*conj(B_epsilon)^k).
All conjugations are on the powered bases, not the coefficients.

When the four integers are nonzero, remove every prime <=10000 from
their absolute values and let N_s be the LCM of the resulting four
positive integers. Then the radical of the collapsed-prime component C
divides N_s. If every collapsed prime has valuation <=E, then C|N_s^E.
Consequently j=s*C*U with U the noncollapsed component, and
U>=2^37761/(s*N_s^E) by the earlier lower bound.
This does not presume all primes are collapsed, nor bound their
valuations. It does not imply p^e|F: only p|F is asserted.
For any s where a branch integer is zero this particular finite
envelope is not claimed.

## Concrete s=5 result
All four branch integers are nonzero. Gaussian binary exponentiation
and independent second-order scalar trace recurrence agree on each.
The reflected positive branch equals the prior F_-(5) exactly.
Removing known <=10000 primes uses the existing 1229 catalog keys.
Four rough parts have bit lengths 732,723,1416,1436.
All six pairwise gcds are 1, so a collapsed rough prime belongs to
exactly one branch of this four-way divisibility envelope.
The LCM N_5 has 4306 bits. No residual primality is assumed.
For E=1..8 the entire collapsed-index bound 4+240*N_5^E
is strictly below 2^37767. For E=9 that bound exceeds the threshold.
Thus any hypothetical zero with s=5 and all rough valuations <=8
must have at least one NONcollapsed large prime.
If the rough part is squarefree, U>2^33453; for cap2, U>2^29147;
for cap8, U>2^3313. These bounds follow from the exact bit lengths
of 5*N_5^E, not from heuristic density.
If only positive collapse branches occur, their rough LCM is 1455 bits:
all-positive-collapse indices with s=5 and all valuations <=25 are excluded.

For a two-prime rough part R=p^e*q^f, the concrete coupling tests are
q^f in {+/-1,+/-p} mod T_p and p^e in {+/-1,+/-q} mod T_q.
They cannot both hold at a hypothetical zero with s=5 and e,f<=8.
If both exponents are 1 and one of the two primes is collapsed, that
prime is <2^1436 (largest individual branch bound). The other is
noncollapsed and >2^36322, since 5*p<2^1439 and j>=2^37761.
This is a new size separation in the conditional two-prime branch,
not exclusion of arbitrary two-prime indices.
For s=5 and a single rough prime the cofactor is 1, so it is
automatically collapsed; the existing e>=61 bound is stronger there.

## Next
The all-prime coupling result is conditional on the explicit orbit
collapse congruence, which is not established universally. The
noncollapsed component remains the obstacle. Seek an additional
relation between the two noncollapsed phase residues, rather than
repeat the finite projection or pretend this is a global upper bound.
Existing 13-adic separation remains independent and open.
