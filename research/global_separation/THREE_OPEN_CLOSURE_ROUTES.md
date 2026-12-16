# Three unresolved closure routes — New Hard only
2026-12-16, baseline e216f2e. Owner decision: record all three routes,
start with route 2, solve the specific sequence before generalizing.

All use the original u(n)=n+68 Re((8+i)^n)+2 Re((4+i)(-4+7i)^n).
Archive: hypothetical zero n=4+48j, n>=2^37767, with further CRT gates.
None of the routes below is a proved separator.

1. Effective p-adic approximation: obtain explicit C,D such that
   v13(n-gamma13)<=C log(n)+D<n on the surviving tail, or another
   strict bound. Actual gamma13 is an analytic unit-part root;
   do not assume algebraicity, apply a multiplicative logarithm
   theorem directly to an additive exponential polynomial, or
   infer bounded zero blocks from Mahler coefficient valuations.
2. Local-global joint contact (ACTIVE): use actual orbit geometry
   with the simultaneous exact conditions v5(n-gamma5)=n+1,
   v13(n-gamma13)=n. Find a recurrence-specific coupling/height
   inequality excluding their joint saturation, not merely a
   multiplication of independent divisibilities. First construct
   synchronized residues in the product Z5 x Z13 = inverse limit
   Z/65^k Z, retaining leading digits and their orbit dependence.
   Then seek an independent bound on the resulting contact or a
   common nonzero integer with smaller archimedean size than its
   forced divisibility. A compatible CRT tuple alone is not a
   contradiction. The all-moduli obstruction remains valid.
3. Arithmetic height: derive a concrete upper index below 2^37767,
   or an explicit orbit-avoidance cut in the existing Matveev budget.
   Existing rational ABC cutoff remains far too large; a new
   Gaussian/toric height estimate needs actual constants or a cut.
   No further superficial ABC constant tuning.

References within this repository: CONCRETE_CLOSURE_TARGET.md,
OCO_THREE_ROUTES.md, PROOF_STATUS.md (actual normalized contact),
JOINT_DENOMINATOR.md, JOINT_JACOBIAN_GRID.md, LOCAL_GLOBAL_OBSTRUCTION.md,
CONCRETE_DIRECT_ABC_20261216.md. No previously completed scan is to
be repeated. Record failures and exact trust boundaries. No Actions.
