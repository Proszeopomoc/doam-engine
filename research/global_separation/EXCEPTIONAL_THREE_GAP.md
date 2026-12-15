# Three exceptional primes versus exponential zero separation
2026-12-15. Original New Hard order-six sequence only.

The question is whether the three cap-2 primes (263,3659,5387)
correspond to the at-most-three zero count from Hard13ContactGap.
The caps refer to v_p(j), with n=4+48j, not to the valuation
of u(n) itself. The three primes are exceptional within <=10000.

## Exact compatibility
Reused both archived phase ledgers. The unique square phase
for 263 was lifted from p^2 to p^3 using the actual readout.
The three square-compatible j classes (residue, modulus) are:
  23893047670, 26213875127
  1235958037991210, 27327554763254255
  84059344995070345, 189026903914836671
Their respective valuations of j at the indicated prime are 2.
In each case u(4+48j)=0 mod p^3, not just mod p^2.

For each prime also select a phase with valuation 0, and lift
its index residue until u(4+48j)=0 mod p^3. Generalized CRT
combines any of the eight 0/2 patterns with all three earlier
index gates j=435 mod1300, j=2 mod7, j=12 mod17.
All eight exact witnesses are in exceptional_three_gap_results.json.
The full local readout and arithmetic are checked by Python and
the kernel certificates pattern0..pattern7 in ExceptionalThreeGap.lean.
No enumeration of additional primes or actual zero indices.

## Relation to the gap
All eight classes have the common period
 M=4189632501425225859959350576913141841735788384900.
M=13*K with 13 not dividing K. For h>=1 set D=M*13^(h-1).
Then D is divisible by M, and v13(D)=h exactly.
Consequently j and j+D have the same local phase classes and
same valuations at the three exceptional primes, while
13^h divides their difference. Setting h=4+48j satisfies
the exponential gap condition for this pair of parameters.
The construction may repeat the same pattern three times.
The exact Gaussian modular period checks in the script
ensure the cubic readouts remain zero under every such shift.

Conversely, two actual zero indices sharing one of the recorded
unique square phases must have a difference of j parameters
divisible by its class modulus. This is a genuine conditional
strengthening of the gap, not an upper bound or a requirement
that the prime divide j in the first place.
If all three square phases are shared, together with the gates
and 13^n1 gap this implies K*13^n1 divides j2-j1.
The extra fixed factor does not eliminate the astronomical
interval between the prior lower and upper bounds.

## Limits
These witnesses are not zeros and do not satisfy every known
necessary condition at all other primes. In particular no claim
is made that the index-dependent contact to depth 13^n is
satisfied individually; the experiment checks only the
pairwise gap condition and the specified fixed modular tests.
Thus the tested conditions do not force a bijection between
the three exceptional primes and three hypothetical zeros.
A deeper relation using untested exact orbit conditions remains
possible. The global exclusion of one zero remains open.
No new broad prime scan, no engine changes, no GitHub Actions.
