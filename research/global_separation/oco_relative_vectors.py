import json
from pathlib import Path
from collections import Counter
from angular_fermat import normone_base,power,mul,CA,CB
out=[]
for row in json.loads(Path('exceptional_primes/polynomial_population_audit.json').read_text())['rows']:
 p=row['p']; m=p*p
 X,Y=[power(normone_base(z,m),m,m) for z in [(8,1),(-4,7)]]
 for c in row['raw_phases']:
  r=c['angular_r']
  a,b=mul(CA,power(X,r,m),m)
  z,w=mul(CB,power(Y,r,m),m)
  S=(a*z+b*w)%m; D=(a*w-b*z)%m
  N=((a*a+b*b)*(z*z+w*w))%m
  C=((a+z)**2+(b+w)**2)%m
  assert (S*S+D*D-N)%m==0
  assert (C-a*a-b*b-z*z-w*w-2*S)%m==0
  out.append(dict(p=p,r=r,S=S,D=D,C=C,N=N,aligned=D%p==0,orthogonal=S%p==0))
assert len(out)==44
print(len(out),Counter((x['aligned'],x['orthogonal']) for x in out))
print([x for x in out if x['p']==101603])
Path('exceptional_primes/oco_relative_vectors_report.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
