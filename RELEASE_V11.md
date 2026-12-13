# DOAM Engine 1.1.0 — 2026-12-13

## New modules
- `LiftingCore.lean`: general first-order Gaussian expansion, lifting of
  congruences, phase recovery via inverse exponent and periodic residues,
  and exact cancellation of a finite group of Gaussian coefficients.
- `GeometryCore.lean`: Lagrange identity and an exact square obstruction.
- `recurrence.py`: exact characteristic polynomial factorization within a
  bounded Gaussian root search, rational linear system for initial data,
  and a generic modular-cycle fallback for integer linear recurrences.
- `extended.py`: optional two-anchor certificate discovery using the
  existing independent verifier.
- `geometry.py`: diagnostic square sieve for the harder reference instance.

## Commands
```sh
python cli.py recurrence examples/eq13_recurrence.json --output imported.json
python cli.py verify-recurrence examples/eq13_recurrence.json imported.json
python cli.py solve eq13 --multi
python cli.py geometry-sieve
python -m unittest -v
python benchmark_v11.py
lean CertificateCore.lean
lean LiftingCore.lean
lean GeometryCore.lean
```
The recurrence format is
`{"coefficients":[c0,...,c_(d-1)],"initial":[u0,...,u_(d-1)]}`
with u(n+d)=sum_i c_i*u(n+i).
Supported exact decomposition has characteristic polynomial
(x-1)^2 times distinct monic conjugate-pair Gaussian quadratics, slope 1,
constant 0 and integer Gaussian coefficients. The search bound is configurable
(1..128); order 1..32 for the modular fallback. Unsupported decompositions
can only return ZERO, CERTIFIED_BY_MODULAR_CYCLE (exactly verified nonzero
modulo a finite-state cycle) or UNKNOWN. This does not decide arbitrary LRS.

## Validation (on DESKTOP-688UDEC, Python 3.12.10)
- 19 unit tests, 2.601 s, exit 0.
- Lean 4.35.0: CertificateCore (v1.0), LiftingCore, GeometryCore compile.
  Printed axioms are limited to propext, Classical.choice and Quot.sound.
- Same 4,851 sequences and limits as v1.0.0:
  1,758 criterion certificates; 366 exact zero witnesses; 2,727 UNKNOWN.
  No regression and no new certificate in the two-anchor extension.
  v1.0 13.038 s; v1.1 with optional multi-anchor search 62.154 s.
  Therefore single-anchor search remains the default.
- Hard sequence 76,499,4134,...: square sieve tested 16 moduli with complete
  cycles (7,275 states total), but no modulus eliminates all candidates.
  Individual survivor counts are in geometry_results_v11.json. This
  necessary-condition sieve cannot independently improve on exact zero
  testing modulo the same modulus; a global geometric argument is missing.

## Proof boundaries
The exact Gaussian congruence lifting and cancellation lemmas are formalized.
For periods D=p^2-1, `residue_phase_lift` requires only finite period and
phase congruences, unit order, and the index factorization/equality hypotheses.
The split-prime projection/Hensel construction, extraction of all hypotheses
from Python certificates, and end-to-end machine checking of all 1,758
certificates are not yet formalized. No claim that every Python result is
Lean-certified. The original published EQ13 proof remains unchanged.

The geometry module formalizes an exact algebraic projection obstruction;
no physical Kepler law or unbounded geometric exclusion theorem is assumed.

Benchmark data in benchmark_results.json is the historical v1.0.0 baseline;
benchmark_results_v11.json is the complete v1.1.0 run with optional multi-anchor.
The root pair list was independently regenerated from the published
PR14/PR18 dataset construction and matches all eleven pairs.
