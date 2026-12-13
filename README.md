# DOAM Engine 1.1.0 (research release)

Private, reproducible discrete orbital analysis engine. Author: Michal Machura.
This release is a working solver for a restricted family of integer linear
recurrences, not a general Skolem decision procedure or a general reachability
solver. No external Python dependencies.

## Version 1.1.0

See [RELEASE_V11.md](RELEASE_V11.md) for the new general Lean lifting and geometry lemmas, recurrence importer, optional multi-anchor search, and exact benchmark. Full end-to-end certificate reflection and split-prime Hensel construction are still pending.

## Input and commands

Python 3.10+; Lean 4.35.0 for the formal certificate composition core.

The sequence family is u(n) = n + 2 Re(sum_j c_j z_j^n), n >= 0,
where each coefficient c and root z is a Gaussian integer represented by
[real, imaginary]. Up to 32 terms, coordinates up to 256 bits.
For two distinct conjugate pairs and the double root 1, this includes
order-six LRS examples.

Example input.json:
```json
{"terms":[[[4,0],[8,1]],[[2,0],[-4,7]]]}
```

```sh
python cli.py solve eq13 --output eq13_certificate.json
python cli.py verify eq13 eq13_certificate.json
python cli.py solve hard
python cli.py value eq13 12 --modulus 48
python cli.py check-at eq13 6348 23
python cli.py solve input.json
python cli.py batch family.json --output family_results.json
python -m unittest -v
python benchmark.py --output reproduced_benchmark.json
lean CertificateCore.lean
```

Batch input is an array of objects of the same form as input.json.
Output files are created without overwriting existing files.
A certificate binds the exact normalized sequence by SHA-256, records the
finite gate modulus, prefix, period and anchor primes. Verification recomputes
the prefix, state return and every residue of the finite gate independently of
the search. No floating-point angles or approximate cancellations are used.

## Status semantics

* ZERO: exact witness index where u(n)=0.
* CERTIFIED_BY_CRITERION: checked all finite premises of the exact mathematical
  criterion (see METHOD.md); the full generalized certificate implication and Python-to-Lean
  certificate translation are not yet machine-checked in Lean.
* UNKNOWN: bounded search failed or the supplied certificate failed verification.
  Never means zero-free.

By default the solver searches one anchor prime at a time; optional --multi searches pairs. The verifier supports a
certificate covering residues with up to four anchor primes. It also checks
pure modular exclusion certificates with no anchor prime. It shares root
trajectories and phase patterns across batches. The budget counts scanned
modular rows, not CPU instructions, memory or wall time. The prime limit is
exclusive; maximum 128. Exact CLI value output is limited to n<=256.
The search deliberately does not implement full cyclotomic cancellation,
general characteristic-root decomposition, nonlinear systems, physical orbital
mechanics or Keplerian reachability.

## Historical v1.0.0 baseline (2026-12-13)

On DESKTOP-688UDEC, Python 3.12.10:
- 11/11 unit tests, exit 0.
- 4,851 benchmark inputs: 1,758 criterion certificates, 366 exact zeros,
  2,727 UNKNOWN. Runtime 13.038 s on this PC.
- prime_limit=44, row budget=100000 per sequence, gate_limit=20000, prefix=64.
- Raw per-sequence results are in benchmark_results.json.
- No direct timing speedup claim against an upstream implementation.
- EQ13 automatically certified; harder example 76,499,4134,... UNKNOWN.

Lean 4.35.0: CertificateCore.lean compiled (exit 0; standard axioms only).
This proves finite periodic gate composition and the integer separator
conclusion, conditional on the gate and local lifting premises. It does NOT
formalize their construction for arbitrary Gaussian roots or each of the 1,758
certificates. The previously published EQ13-specific complete Lean proof is
separate and unchanged:
https://github.com/Proszeopomoc/skolem-order6-lean
https://aixiv.online/abs/2612.04401

## Prior work and research status

This engine organizes existing modular and p-adic ideas in an orbital framework.
The December 11 elementary proof precedes the EQ13 formalization. The criterion
is related to per-term and joint-anchor methods; the public family benchmark
was reconstructed from the following published source definitions:
https://github.com/TORNADOG69/skolem-2520/pull/14
https://github.com/TORNADOG69/skolem-2520/pull/18

No priority, independent discovery, mathematical superiority or general
decidability claim is made. Future research: broader exact phase relations,
multiple-gate search, end-to-end Lean reflection, real geometry and
arbitrary recurrence input.
