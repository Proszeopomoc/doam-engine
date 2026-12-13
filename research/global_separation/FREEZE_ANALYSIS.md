# Freeze-region test — 2026-12-13

Numerical diagnostic on the hard order-six instance. No new nonvanishing theorem.

The relative angular velocity is negative for a phase interval of 22.708681954 degrees, or 6.3079672095% of the full rotation. Its continuous duration is 0.4274164917 index units; integrating the relative velocity gives -0.00205608164726 radians (-0.117804801 degrees).

On the first million indices n=4+48k, the first seven negative-velocity indices are 532,1108,1684,2260,2836,3412,3988. Their separation 576 is an approximate return of X, not a period of the joint system: the phase displacements modulo a full turn are -2.938955994 degrees for X and -69.042210071 degrees for Y.

| Sample | In freeze region | Outside | Closest distance in freeze | Closest outside |
|---|---:|---:|---:|---:|
| n=4+48k | 63080 | 936920 | 6.24965285767e-6 | 2.57617486594e-6 |
| n=r+Lk (424-digit CRT progression) | 63080 | 936920 | approx. 3.95947e-6 | approx. 9.08438e-7 |

Both samples contain one million indices. For the threshold distance 0.001, counts in/out are 19/321 and 19/298, respectively. There is no observed enrichment of close approaches in the freeze region. Distances are numerical, not rigorous interval bounds. The minima in the first sample were recalculated with 80-digit Decimal arithmetic; phase increments for the CRT progression were reduced at 524-digit Decimal precision before the floating-point scan.

The first sample's closest index outside the freeze region is 6913108. At this index the necessary distance for a zero is at most 10^(-6266427.55), whereas the observed distance is approximately 2.576e-6. This is diagnostic only; the original CRT bound already excludes that index.

The rotations X=(U/conj(U))^n and Y=(V/conj(V))^n are multiplicatively independent modulo roots of unity by Gaussian prime valuations above 5 and 13. Restricting to any arithmetic progression of nonzero step preserves that independence and the torus density. Thus the freeze region cannot yield a uniform positive separation, even on the remaining CRT progression. It also has not been established as a necessary condition for zero. An effective *decaying* lower bound on distance along the integer orbit remains the target.

Reproduce from this directory using Python 3.12 (standard library):
- python freeze_scan.py
- python freeze_crt_scan.py

Both write new JSON reports with exclusive creation mode. Existing report files must be retained or moved before rerunning. The second uses the recorded crt_bound_997.json. All reported scans are approximate numerical diagnostics, not formal proofs. No modifications to the stable engine or public preprint.
