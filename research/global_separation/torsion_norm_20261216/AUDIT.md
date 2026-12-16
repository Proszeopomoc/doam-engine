# Fixed-phase torsion normalization audit — 2026-12-16
Baseline fd627c5d04dacb1aabaac3364bd9b678c8183df7; unchanged New Hard recurrence, no Actions, no new gamma13 digits.

Let a=8-i, b=-4+7i, C=34*a^4, D=(4+i)*b^4, n=4+48*t. At i=5 mod13, a=3, b=5. The Gaussian rotation b'=-i*b=7+4i has residue 1. Since (-i)^48=1, replace b^48t by (b')^48t while preserving D. For a, retain a^3 and exponent 16*t. Alternatively in Q(i,zeta_3), select zeta=3 mod13, so a'=a*zeta^2 has residue 1 and (a')^48=a^48. Keep C,D and the actual constant and linear term in both deformations. Exact formal series through degree 4 and [1/1], [2/2] Pade; evaluate at z=1. For the extension, take relative polynomial norm of q*n-p to Q(i) and make coefficients primitive by Gaussian gcd. Verify resulting polynomial contact against the same archived residue modulo 13^64. No new root lift.

| variant | order | degree | contact | max squared Gaussian coefficient norm bits |
|---|---:|---:|---:|---:|
| prior periods 3,4 |1|1|3|108|
| Gaussian rotation |1|1|3|107|
| cyclotomic norm |1|2|3|182|
| prior periods 3,4 |2|1|5|278|
| Gaussian rotation |2|1|5|275|
| cyclotomic norm |2|2|5|464|

All four new cases fail even the necessary coarse height budget H<13^h for the chosen coefficient-norm upper-bound strategy. The extra norm degree worsens that strategy further. No general lower bound on all possible approximants follows. No new excluded indices, no global separator, no new Lean declarations. The existing 137-declaration audit remains unchanged. The Python class-name collision in the initial attempt was corrected before the successful exact run. Code uses only standard-library Fraction.

Next: do not extend these Pade orders or precision without a new uniform height/contact argument; investigate a genuinely independent orbital inequality or a fixed-constant construction with controlled global height.
