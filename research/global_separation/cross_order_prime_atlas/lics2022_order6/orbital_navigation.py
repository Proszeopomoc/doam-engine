import json
from pathlib import Path
from sympy import Poly, symbols, gcdex
p=19
def mul(a,b):return ((a[0]*b[0]-a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p)
def power(a,n):
 r=(1,0)
 while n:
  if n&1:r=mul(r,a)
  a=mul(a,a);n//=2
 return r
A=(2,4);B=(3,7)
assert 7**2%p==11 and 10*10%p==5
assert power(B,20)==(1,0) and power(B,10)!=(1,0) and power(B,4)!=(1,0)
assert power(B,8)==A and power(A,5)==(1,0) and A!=(1,0)
x=symbols('x');F=Poly(x**16+x**9-4*x**8+x**7+1,x,modulus=p);G=Poly(x**20-1,x,modulus=p)
U,V,D=gcdex(F,G);assert D==Poly(x-1,x,modulus=p) and U*F+V*G==D
assert F.eval(1)==0 and G.eval(1)==0
r=dict(p=p,normalized_orbits=[A,B,(1,0)],orders=[5,20,1],relation='A=B^8',F=[int(c) for c in F.all_coeffs()],G=[int(c) for c in G.all_coeffs()],bezout_U=[int(c) for c in U.all_coeffs()],bezout_V=[int(c) for c in V.all_coeffs()],gcd=[1,-1],zero_gate='20 divides n',coefficient_order='descending',enumerated_indices=0,real_rotation_traces=['-6/5','-1/5','-9/5'])
Path('cross_order_prime_atlas/lics2022_order6/orbital_navigation.json').write_text(json.dumps(r,indent=2)+'\n',encoding='utf8',newline='\n');print(json.dumps(r))
