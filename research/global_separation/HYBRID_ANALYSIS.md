# Hybrid candidate checking — 2026-12-13

Starting with the 424-digit residue r and modulus L in crt_bound_997.json,
all zero indices belong to r+kL (k>=0), under the checked CRT-chain argument.
The earlier finite prefix contains no zero.

Two modular evaluators were used independently: order-six Kitamasa polynomial
reduction with recurrence coefficients (-4225,8970,-5267,532,-19,10) and
the Gaussian orbital representation. Initial terms for Kitamasa are derived
exactly from the same closed form. Both methods reuse a jump of length L.
All 4,000 modular values (1,000 candidates, four fresh primes) agreed.
These are one-run timing observations on DESKTOP-688UDEC, not general
complexity or speedup claims.

Modulo 1009 only k=778 survived in 0..999; modulo 1013 the only zero
residue in that window was k=273, so their intersection was empty.
The additional primes 1019 and 1021 were also tested. The first 1,000
candidates are excluded, hence the finite range below r+1000L contains no zero.

For each fresh prime, the full Gaussian state-return at the current r
and r+L is checked exactly; the same correction states are checked using
six Kitamasa values. With gcd(L,q)=1, the unique next digit is
t=-u(r)/L modulo q. The new class is r+tL modulo qL. Four steps refine
the original class without enumerating its infinite tail. The full report
contains exact new residue and modulus (not an actual zero).

No upper bound or general zero-free theorem is obtained. The modular check
and CRT refinement are related to the prior p-adic method; the finite test
does not establish an independent global obstruction.

Reproduce: python hybrid_candidates.py (preserve or move existing output
hybrid_results.json before rerunning).
