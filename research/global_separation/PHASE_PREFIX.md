# First 100 split primes above one million
Baseline caca9b8. Run phase_prefix.py then verify_phase_prefix.py with Python 3 assertions enabled.
For p=1 mod 4 through 1002569, H=p-1, d=H/gcd(H,240).
Enumerate w mod d, retaining only units (necessary for a least prime divisor p of w).
8430847 classes before filtering. The scalar recurrence replay agrees on every unit hit.
98 empty lists. For 1000357 the sole hit 488176 is 3 mod 7 versus forced 2.
For 1002377 the sole hit 257156 is 35 mod 107 versus forced 73 (944348 mod 107).
The forced residues use the inherited million CRT archive. Prefix is the product of factors
of d taken in ascending order until no unit hit agrees modulo gcd(H,240*prefix).
This is a finite test of split primes only. No global proof or new index bound.
