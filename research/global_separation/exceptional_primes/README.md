# Exceptional primes of the concrete order-six recurrence
u(n)=n+68 Re((8+i)^n)+2 Re((4+i)(-4+7i)^n), n=4+48j.
Scope: local square-compatible phases surviving the existing ascending gate propagation, not actual zeros. Distinguish v_p(j)=2 from v_p(u(n)); lifts of u can continue beyond p^3. A phase with carry 1 is equally relevant as carry 2. No conjectural filter is used to exclude primes.
## Research program
- Population: ascending search, record every surviving square phase, coverage and stopping point; preserve negative controls and phase multiplicities.
- Structure: factor p-1,p+1, angular orders, scale orders, phase residues, normalized defect digits, compare with ordinary phases.
- Geometry: normalized orbital defects, ternary carry plane, gaps and phase angles. Do not infer a curve from small samples.
- Precision: p^24 for each case; independently verify scalar recurrence and Hensel lifts.
- Literature: see ../WITT_CARRY_OBSERVATION.md and ../GLOBAL_ANGULAR_FERMAT.md. Witt addition and Wieferich analogies are established; novelty of this concrete population is unverified.
## Falsified hypotheses
34843 has carry 1 (4492+9948+20403=34843). 33547 and 34843 are 7 mod 12, so 11 mod 12 is not necessary. The first six cases have carry 2. These are local phases, not six or seven zeros.
## Reproduction
Run analyze.py from this directory; it snapshots the live population ledger and produces exact JSON, CSV and SVG. Existing search ../witt_population_search.py is independent and may still run. No Lean certificate for the new population yet.
