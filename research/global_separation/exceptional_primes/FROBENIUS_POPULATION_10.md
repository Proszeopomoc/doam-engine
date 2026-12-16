# Frobenius population audit — 2026-12-16
Scope: 10 previously known e=2 cases, one selected conjugate family per prime; not all phases for each prime. Main PC offline; independent exact integer calculation. No new prime search and no Lean compilation.
p,carry,M,j,fixed_field_degree,v0,v1,v2,norm_valuation
263,2,1441,23893047670,1300,1296,3,1,5
3659,2,557845,1235958037991210,104400,104369,30,1,32
5387,2,1209157,84059344995070345,1206016,1205782,233,1,235
15467,2,9967837,8905490024043851607,8346240,8345740,499,1,501
19463,2,7891841,46554241038087182995,7639920,7639543,376,1,378
33547,2,46891717,290523378255246406603,46877740,46876339,1400,1,1402
34843,1,50584777,298163210287252691333,48770400,48768996,1403,1,1405
37507,2,58615627,2994043217296893263756,46579968,46578768,1199,1,1201
38707,1,62426327,781378317921783386711,62410200,62408583,1616,1,1618
40127,1,33545336,1962237163396662644175,7222320,7222140,179,1,181
No valuation >=3 in any of these ten families. All have exactly one e=2 phase. Existence of e=2 is selection-conditioned; uniqueness in the family is additional finite information, not a universal theorem.
Method: angular_fermat.py angular period S and scale lookup G, M=S*G. For g=gcd(j,M), d=M/g, m=lcm(4,d), the family has phi(m)/2 phases; a residue r belongs iff gcd(r,M)=g and k=(r/g)*(j/g)^(-1) mod d satisfies k=1 mod gcd(4,d). Enumerate all angular r0 and possible scale t, phase=r0+S*t. Positive candidates must satisfy (hard_mod(4+48*phase,p)-48*phase)%p=0. Lift phase by CRT to j0=phase mod M, j0=0 mod p^3. Compute original hard_mod(4+48*j0,p^3) directly; all nonzero residues, so valuation exactly 1 or 2. All other family phases have valuation zero by exhaustive angular-scale filter. Norm valuation identification uses FROBENIUS_NORM_BUDGET.md, not yet Lean formalized.
Next: matched e=1 controls and compare relative rates to 1/p, selection-conditioned null model; keep carry subsets without exclusion. Main PC copy still pending. Long search checkpoint inaccessible.
