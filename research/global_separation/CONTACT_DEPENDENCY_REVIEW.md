# Dependency audit after cd66739

Targeted source review, no new compilation or scan. See OCO_INVERSE_REUSE_AUDIT.md for the previous inventory.

On the established gate n=4+48j, GaloisTraceCandidate.lean hard_mahler_nat evaluates the same recurrence at j. Together with hard_mahler_exists_unique_zero and injectivity of natural numbers into Z_7, two natural zero indices must have equal j. This at-most-one inference needs no ABC height cutoff. JOINT65_INDEX_SPACING.md bounds a gap between two distinct zeros, so it adds no exclusion of the single remaining possibility.

Theorem hard_unique_zero_irrational_iff supplies an equivalence. Treating irrationality as an independent premise without proof would assume the goal. The same issue applies to the exact 13-adic criterion in CONCRETE_CLOSURE_TARGET.md.

JOINT65_CONTACT_DIGITS.md imposes precision depending on n. The projection of this condition at any fixed precision h<=n merely says n=Gamma mod 65^h. For h<=4096 the archived residue already fixes n mod 65^h since 65^4096 divides M. The full CRT step in PRIME_CONTACT_ORDER_JOINT_CAPS.md uses that residue. Compatible fixed digits at these levels cannot tighten the same filter. Higher precision or the two digits starting at n are separate obligations.

One concrete sufficient estimate for a single index is a lower bound on the least representative b_h of Gamma modulo 65^h. At a zero b_n=n since n<65^n. Thus b_h>h for every h on the surviving index class above the archive threshold would suffice. This is a target only. The first-level equality b_h=h is already very strong via the 13-adic projection. No such growth estimate follows here from uniqueness, spacing or the lower bound on the high-order component.
