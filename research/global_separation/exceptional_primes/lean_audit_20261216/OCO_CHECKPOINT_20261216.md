# OCO Lean checkpoint — 2026-12-16
Baseline 1d839b9, branch research/global-separation, PC D:\DOAM_OCO_20261216.
User requested formalization before further mathematical exploration.
Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52), owner PC.
All five modules finished exit 0. 39 audited theorem declarations, 21
with only standard axioms (or no axioms), 18 depending on explicitly
named native_decide compiler-trusted certificates. No sorryAx.
Counts refer to this checkpoint, not a re-audit of older declarations.

| Module | Standard only | Native-dependent | Result |
|---|---:|---:|---|
| OCOCheckpointCore | 12 | 0 | PASS |
| OCOPowerArithmetic | 4 | 0 | PASS |
| OCOSparseFinite | 3 | 4 | PASS |
| OCOCheckpointNumbers | 1 | 8 | PASS |
| OCOArchiveAdapter | 1 | 6 | PASS |

## Checked scope
Core: modular congruence, inverse power from an inverse witness,
CRT division, candidate recovery from a bounded divisor, cofactor
and index bounds, exponent uniqueness from a congruence and a
size bound, cross-product coupling. PowerArithmetic: proven binary
modular exponentiation (finite fuel with bound), odd-unit period
p^(2^k)=1 mod 2^(k+1), inverse witness identity.

SparseFinite: independent native computation for List.range 65537.
Even exponents return true (handled separately by ArchiveAdapter).
For all 32768 odd exponents, use Newton inverse modulo 2^663 and
verify the inverse witness and exclusion of the reconstructed candidate.
This is slightly more comprehensive than the earlier Python search,
which skipped Euler-forbidden odd exponents. The weaker period 2^663
is sufficient and proved without Mathlib. The certified theorem
sparse_lower concludes e>=65537 for odd p,e, p>997, p|residual and
p^e=target mod2^664. No residual primality assumption.

ArchiveAdapter: exact full archive r and M from ConcreteArchiveNative.lean
(SHA256 53868a483dfb0319f41e67853e6c0263801429c1d17182a8f737025b3e48a084).
Native checks divisibility of archiveM and the reduced target, kernel
derives the modular power equation from the archived CRT equality and
oddness of e from target mod4=3, then proves sparse_lower_from_archive
for p>997 odd, p|residual, and (4+240*p^e)%archiveM=archiveR.
This is a concrete conditional theorem, not a theorem about hard(n)=0
without the inherited CRT and sparse Frobenius descent hypotheses.

Numbers: direct Gaussian arithmetic verifies all four archived F(5)
factor products; all six rough gcds equal 1; product and 4306-bit
envelope; cap8 and positive cap25 index bounds; cap8 exclusion from
C|N^8; symbolic e*t>=295 given the earlier cofactor restrictions;
5610-bit length of the saved OCO projection bound. This last result
does NOT validate completeness of the phase table or derivation of
the bound. The 25 exponent bound is numerical; the descent supplying
the required divisibility remains a separate mathematical premise.

## Trust boundary and remaining work
No new scan or factorization, no Actions. Full Mathlib import probe
stalled and was stopped. Old ConcreteArchiveNative.olean has an
incompatible header on Lean 4.34.1; the adapter independently verifies
the exact numerical residue from its source rather than claiming
the old binary was imported. Earlier archive theorem's link from
hard(n)=0 and sparse Frobenius descent p|residual remain inherited
premises, not rebuilt here. The exact all-exponent LTE/order
uniqueness and Euler restrictions 3,5,13 remain mathematical results,
not fully formalized. The general cross-prime collapse identity,
global cap/phase completeness, and noncollapsed support separator
remain open for end-to-end certification. No global proof.

## Reproduce
From this directory set LEAN_PATH to this directory and use the pinned
lean.exe, compiling in order with -o <module>.olean:
OCOCheckpointCore, OCOPowerArithmetic, OCOSparseFinite,
OCOCheckpointNumbers, OCOArchiveAdapter (last depends on SparseFinite).
Generated .lean files are retained; optional generators read archived
inputs (no fresh searches). Logs record exact axiom lists and exit_code=0.
The final successful SparseFinite run took 47.53 s on owner PC.
