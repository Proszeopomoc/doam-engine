# Full archived CRT and descending dependency caps in the exact S<=2048 envelope

2026-12-17. Baseline ed2c167. Same New Hard recurrence. Reuse 3587 independently generated primes; no new range/order expansion, no prime interval search, no AI or CI.

## Full residue and ascending elimination

From ConcreteArchiveNative.lean read n=r mod M, M=2^4096*3^2048*5^4096*7^2048*13^4096. Since n=4+48j, this implies j=(r-4)/48 mod M/48. Combine by CRT with j=149935 mod154700; compatibility checked exactly. Full residue and moduli are inherited compiler-trusted data, not a new unconditional proof of the archive.

For each generated p, exact normalized period T=S*G where G=ord_p(R^S), R=65^24. All prime factors q of T are strictly less than p: S divides p-1 or p+1 and G divides p-1; odd p+1 is even and its prime factors are <p. Process primes in ascending order. Initial caps are minimum of the independently generated gate cap and previously archived global cap if available. A cap of a q not in either source is NOT assumed zero.

For a raw local contact phase j=r+S*k mod T, z=g^k=-1/w_r mod p, g=R^S. For any Q|T and target v, let h=gcd(S,Q), m=Q/h. If r!=v mod h, j=v mod Q is impossible. Otherwise k must be k0=((v-r)/h)*(S/h)^(-1) mod m, and since m|G, the condition is precisely z^(G/m)=g^(k0*G/m). This checks congruences without recovering the scalar discrete log. Use Q=gcd(T,N) for the full CRT class j=J mod N. For each q|T with a known cap c< v_q(T), reject a phase if j=0 mod q^(c+1), since every actual index in that phase would violate the previously established cap. Dependencies go strictly to smaller primes, so induction is sound. Deep valuations reused from previous task; no new higher-depth search. p dividing N is handled explicitly if J mod p nonzero. We use only necessary conditions; surviving classes are not asserted to be actual zeros.

## Exact results

All 3587 generated rows processed. Final caps 0/1/2 = 2083/1499/5. Relative to the minimum of prior caps and gate caps, 161 strengthened (160 from one to zero, one from two to one). 508463 phases removed by full CRT, 6082 by forced-cap tests, 21 by prior exponent caps (counts are phase-level, not prime-level; skipped prime rows already with cap0). The complete order envelope product L=5*product(p^cap_p) has 21528 bits, compared to the prior gate product of 23952 bits. Exact bound 4+48L <2^21534. Thus at hypothetical zero n>=2^37767, j>2^37761, with j_low the product of low-order prime powers (S<=2048) including the handled factor5 and j_high the remaining part,
 j_low | L, j_low <2^21528, j_high >2^16233.
This strengthens prior 2^13809 bound on high-order component by 2424 bits. No bound on a single individual factor follows.

## Least high-order prime constraint and negative result

Let p be the least prime divisor of j_high. Its period T=S*G has only prime factors <p, so gcd(T,j_high)=1. Consequently gcd(T,j)=gcd(T,j_low) divides gcd(T,L). In particular normalized tuple phase order d=T/gcd(T,j) is a multiple of T/gcd(T,L). This is an all-p necessary condition, not a bound on T itself. Inert scalar order here is coprime to S; for general split primes d refers to the normalized triple, not necessarily unnormalized four roots.

Test the 40 archived selected-compatible raw deep phases with S>2048. For each, the forced period gcd gcd(T,phase) must divide L if it is the least high-order prime. All 40 pass. Exact split: 36 have forced gcd 1 and 4 have forced gcd 5. Thus the descending forced-divisor approach alone cannot eliminate these candidate phases as the least high-order prime. This is a negative diagnostic on archived e>=2 contacts, not an assertion that they extend to actual zeros or that e=1 is impossible. No new prime search, and no global zero exclusion.

## Audit

Python prime_contact_order_joint_caps.py exact PASS, 19.59 s, output exceptional_primes/prime_contact_order_joint_caps.json. Lean candidate ContactOrderJointCaps.lean verifies forced exponent implication, least-high coprimality from prime-factor bounds, gcd and order divisibility, and final numerical high-component inequality. First compilation had only a missing namespaced Nat.dvd_add identifier; repaired, final LEAN_EXIT=0, 8/8 declarations (8.94 s), only standard propext, Classical.choice, Quot.sound, no sorryAx; harmless exponentiation-threshold warning. As before the full congruence-to-local-cap computation and archive lower certificate are not end-to-end Lean formalized.

Next: do not repeat forced-cap tightening as a substitute for a global proof. The least-high checks show that phase gcd=1 or 5 gives no leverage here. Seek an additional global coupling between j_high and the actual normalized phase order, or independent upper bound on j; a bound for unrestricted large periods is still missing.
