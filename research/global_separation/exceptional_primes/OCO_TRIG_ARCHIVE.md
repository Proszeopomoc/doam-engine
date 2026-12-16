# OCO trigonometric classification, 2026-12-16
Reuse final_population_140123.json, 42 primes / 44 contacts. No prime scan.
Fold carry 2 by complement, carry 1 unchanged, b0+b1+b2=p.
X=3*b0-p, Y=b2-b1, L=X^2+3Y^2, C=X*(X^2-9Y^2).
The simplex amplitude is sqrt(L)/(3p), theta=atan2(sqrt(3)*Y,X).
cos(3theta)=C/L^(3/2). Exact identity L^3-C^2=27Y^2(X^2-Y^2)^2.
Thus |cos(3theta)|=1 iff two folded coordinates coincide, provided L>0.
This is a symmetry test, not a new independent contact condition.
All 44 exact identities pass, none has cos(3theta)=1 (or -1).
101603 three cosines 0.21283444,0.76680965,0.88553197.
Nearest +1: 84247,38707,15467. Full range -0.99953756 to 0.99999735.
No special proximity to 1 for the triple-contact prime.
Exact squared cosines and signs saved; floating angles descriptive only.
OCO itself is the finite-field polynomial gcd H_p, not this real
coordinate map. Need a bridge from W_p,K_p to the symmetry invariant;
no such bridge established, no Lean run, no new zero exclusion.
