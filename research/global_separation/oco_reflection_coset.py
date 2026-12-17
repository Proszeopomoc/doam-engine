import json
from pathlib import Path
from collections import Counter
from angular_fermat import normone_base,power,mul,CA,CB
def conj(a,m): return (a[0]%m,-a[1]%m)
def inv(a,m):
 n=pow((a[0]**2+a[1]**2)%m,-1,m)
 return (a[0]*n%m,-a[1]*n%m)
def factors(n):
 q=2
 while q*q<=n:
  if n%q==0:
   yield q
   while n%q==0:n//=q
  q+=1
 if n>1:yield n
out=[]
for row in json.loads(Path('exceptional_primes/polynomial_population_audit.json').read_text())['rows']:
 p,S=row['p'],row['S']; m=p*p
 X,Y=[power(normone_base(z,m),m,m) for z in [(8,1),(-4,7)]]
 H=mul(conj(X,m),Y,m); L=S
 for q in factors(S):
  while L%q==0 and power(H,L//q,m)==(1,0):L//=q
 assert power(H,L,m)==(1,0)
 C=mul(conj(CA,m),CB,m)
 ratio=mul(conj(C,m),inv(C,m),m)
 defect=power(ratio,L,m)
 out.append(dict(p=p,S=S,L=L,reflection_p=tuple(v%p for v in defect)==(1,0),reflection_p2=defect==(1,0),defect=defect))
print(Counter((r['reflection_p'],r['reflection_p2']) for r in out))
print([r for r in out if r['p'] in (5387,101603,137363)])
Path('exceptional_primes/oco_reflection_coset_report.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
