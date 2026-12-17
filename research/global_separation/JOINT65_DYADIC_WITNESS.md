# Joint contact and dyadic witnesses

Baseline a906835. Use Gamma and analytic premises of JOINT65_CONTACT_DIGITS.md. Write b(h) for its least residue modulo 65^h. Crucially, apply interpolation only if the candidate n=b(h) is on the established n=4 mod 48 branch. The residue modulo 65^h alone does not impose this.

For n=2k on that branch, k>=2, agreement with Gamma to depth h implies 65^min(h,n) divides u(n) by the unit-part isometries and the discarded terms. The readout is even. If h>k then 2*65^(k+1) divides u(n), while |u(n)|<80*65^k by the archived triangle bound. Thus u(n)=0. This saves one level over k+2. Exact depth n at a zero forces h<=n. Consequently b(h)<h is impossible on this branch, and equality is precisely the original zero question at h.

More usefully, for h=2^t consider the single candidate b(h) in [h,2h), subject to the gate. If present it is a zero by the parity argument. Conversely, for any zero n take the unique power of two h<=n<2h. Then h<=n and n<65^h, so b(h)=n. This gives an exact dyadic block test, one representative per block. The archive n>=2^37767 leaves t>=37767. Even the first remaining precision h is enormous. No uniform exclusion or runtime improvement over existing modular techniques is claimed.

Joint65Parity.lean verified four arithmetic lemmas with Lean exit 0 and standard axioms only. Initial BOM and reserved identifier errors repaired. The analytic input, concrete parity and size hypotheses and identification of b with Gamma are mathematical steps outside this module. No new digit scans or global proof.
