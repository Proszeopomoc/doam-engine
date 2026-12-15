# Common denominator check, 2026-12-15
On n=4 mod48, A^n=3, B^n=4 modulo7, for A=8+i,B=-4+7i.
P=34*A^n=4, Q=(4+i)*B^n=2+4i modulo7.
Centers W13=P+conj(Q)=6+3i and W5=P+Q=6+4i.
Both squared norms are 3 modulo7, hence denominators are units.
The reflected points W13^2*conj(P)/N(W13), W5^2*conj(P)/N(W5)
have residues 1-i and 1+i. Clearing both denominators in their
imaginary coordinate gives difference 3 mod7, not zero.
This holds on the entire gate without a zero premise.
CommonReflectionPoint.lean checks the periodic residues, cross
multiplication obstruction under the weighted residues, and exact
factorization of the imaginary numerator difference.
No implication from original zero to equality of the two reflected
points. They belong to different circle constructions. No new
global bound or zero exclusion. Initial induction unfolding and
recursion-depth errors repaired; 5/5 strict PASS.
