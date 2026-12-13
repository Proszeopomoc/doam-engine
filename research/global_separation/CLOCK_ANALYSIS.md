# DOAM clock diagnostics (2026-12-13)

Two mechanisms are distinguished:
- Joint phase quasi-return: numerical, approximate; not an exact period.
- CRT modular clock: exact, conditional on checked state return and digit-inverse premises.

For u(n)=n+S(n), let the old tail class be r mod L. In the next
prime-power step m=q^j, suppose the orbital correction S repeats along L
modulo m, L=q^(j-1)*b, and gcd(b,q)=1. Choose n0>=T in the old class.
The preceding step implies u(n0)=q^(j-1)*a modulo m.
Then the next digit satisfies a+b*t=0 mod q, uniquely, and
r_new=(n0+t*L) mod (q*L).
Here S(n)=2 Re(sum c*z^n). The exact Gaussian state-return check
uses modulus m (m/2 for q=2, because S is even).
All indices in the finite prefix are checked separately.

ClockCore.lean proves four reusable lemmas: state_period, digit_exists,
digit_unique, zero_requires_digit. Lean 4.35.0, exit 0, standard axioms
only, no sorryAx. The complete Python schedule and its interpretation
for all inputs have not yet been mechanically reflected into Lean.

## Results

On DESKTOP-688UDEC:
- 4851 structured Gaussian recurrence inputs, exhaustive comparison
  of the unique tail residue over one period modulo 24: all passed.
- Same 4851 inputs, exact schedule through primes <=43:
  all passed; modulus 1255945087840322880; 366 inputs have actual
  prefix zeros; tail candidate digit lengths 14..19.
- 13 examples through primes <=997: 423..424-digit tail candidates,
  184 steps each.
- Two synthetic positive controls with an actual zero at n=200:
  first tail candidate exactly 200 for both, exact evaluation verifies zero.
- Runtime of main test 14.1709807 seconds.

The numerical joint return search tested shifts 48*k, 1<=k<=100000,
for the hard instance and all 11 benchmark root pairs. For hard
underlying factors U=2-i and V=3+2i, best shift 1111248, maximum
absolute wrapped phase error about 0.31622 degrees (versus 69.04221
degrees at shift 576). This is a finite numerical diagnostic, not a
certified optimum or a global lower bound.

## Interpretation

The clock is a necessary-condition generator, not a zero oracle.
Even the known zero-free EQ13 has a surviving modular class at every
tested precision. A tail residue is not evidence that a true zero exists.
A global effective separation or an independent upper bound remains
necessary for the hard case. The CRT method is related to existing
p-adic lifting and profiles; no claim of novelty or priority.

Run from this directory: python clock_test.py (writes a new
clock_results.json, so retain/move the old report first);
python clock_zero_controls.py; lean ClockCore.lean.
Stable engine v1.1.0 and public preprint unchanged.
