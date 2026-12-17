# Local phase witness above one million
Run local_phase_witness.py with Python 3 and assertions enabled. Baseline ca2f981.
For p=1000357, q=1473391 both prime, w=pq has least prime p.
n=4+240w satisfies u(n)=0 mod p, gcd(n-4,p-1)=12.
This refutes exclusion from minimality and the local test alone.
It does not refute nonhit at the recursively forced residue.

In general n=4 mod 48 forces C(n)=C(4)=5 mod 7 by the two period checks.
Thus a zero requires n=2 mod 7, or w=6 mod 7.
For H=p-1 divisible by 7 this restricts w mod (H/gcd(H,240))
to one seventh of all classes before any unit filter. Here 83363 becomes 11909.
Direct powers give exactly one unit hit at x=488176 (3 mod 7).
A separate stride iteration verifies no hits among all 11909 classes including nonunits.
The archive gives x=292840 and (4+C(x)) mod p=916332.
This excludes this p even without minimality. No global exclusion or new index bound.
PhaseSeven.lean is an unchecked draft for the arithmetic implications only.
