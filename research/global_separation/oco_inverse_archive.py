import json
from pathlib import Path
from angular_fermat import normone_base,power,mul,CA,CB
src=Path('exceptional_primes/polynomial_population_audit.json')
out=[]
for row in json.loads(src.read_text())['rows']:
 p,S,G=row['p'],row['S'],row['G']; m=p*p; R=pow(65,24,p)
 X,Y=[power(normone_base(z,m),m,m) for z in [(8,1),(-4,7)]]
 for c in row['raw_phases']:
  r=c['angular_r']; x,y=power(X,r,m),power(Y,r,m)
  def read(x,y):return (mul(CA,x,m)[0]+mul(CB,y,m)[0])*pow(2,-1,m)%m
  D=read(x,y); E=read((x[0],-x[1]%m),(y[0],-y[1]%m))
  delta=(CA[1]*x[1]+CB[1]*y[1])%m
  assert (E-D)%m==delta
  def test(d,r):
   w=(pow(d,p,m)-d)%m; assert w%p==0
   return w//p,(pow(pow(R,r,p)*d%p,G,p)-pow(-1,G,p))%p
  assert test(D,r)==(0,0)
  w,k=test(E,-r)
  out.append(dict(p=p,r=r,D=D,E=E,delta=delta,W_inverse=w,K_inverse=k))
from collections import Counter
print(len(out),Counter((t['W_inverse']==0,t['K_inverse']==0) for t in out))
print([t for t in out if t['p']==101603])
Path('exceptional_primes/oco_inverse_archive_report.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
