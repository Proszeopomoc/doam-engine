# Exact 360-state modular circle

For the hard sequence, use A=8+i, B=4+7i at even n. In F_19[i], i^2=-1, the multiplicative group has 19^2-1=360 elements. The element g=1+3i has order 360, with g^90=i. The exponents of A, conjugate(A), B, conjugate(B) are 87,213,339,321. For the existing CRT progression n=244 mod360 and n=6 mod19, their exponent positions are 348,132,276,204. The relative rotation B/A has order 10 in this finite group. The coefficient-weighted terms are (6,11),(6,8),(10,12),(10,7), summing to (13,0) mod19. Hence u(n)=n+13=0 mod19 for the already surviving candidates. No new exclusion follows.

Circle360Core.lean checks the finite modular calculations using kernel decision procedures, without axioms. The group-theoretic interpretation uses that -1 is not a square modulo19 and the factorization 360=2^3*3^2*5. The prior CRT restriction is taken from factor_structure.json, not proved again here.

Real geometry: B/A=(3+4i)/5 is not a root of unity. The exact finite 360-state model is not a discretization that preserves real Euclidean distances. A real 360-degree grid alone cannot exclude a zero between grid points. No global bound or newly solved sequence is claimed.