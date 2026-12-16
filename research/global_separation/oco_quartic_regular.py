import json
from pathlib import Path
from angular_fermat import normone_base,power,CA,CB
rows=json.loads(Path('exceptional_primes/oco_inverse_archive_report.json').read_text())
out=[]
for t in rows:
 p,r,D,E=t['p'],t['r'],t['D'],t['E']; m=p*p
 x,y=power(normone_base((8,1),m),m*r,m)
 s,v=power(normone_base((-4,7),m),m*r,m)
 a,b=CA;c,d=CB
 E0=pow(E%p,p,m); M=(D+E0)%m;N=(E0-D)%m
 A=d*d*a*a-c*c*b*b;B=-2*d*d*M*a;C=-2*c*c*N*b
 F=d*d*M*M+c*c*N*N+c*c*b*b-c*c*d*d
 def Q(x):return A*x*x+B*x+F
 def P(x):return (Q(x)**2-C*C*(1-x*x))%m
 derivative=(2*Q(x)*(2*A*x+B)+2*C*C*x)%p
 J=(b*c*x*v-a*d*y*s)%p
 assert derivative==(-4*C*c*d*J)%p
 assert P(x)%p==0
 h=None
 if derivative:
  h=-(P(x)//p)*pow(derivative,-1,p)%p
  assert P(x+p*h)==0
 # Norm-one torsion lift cannot move by a nonzero p-tangent.
 out.append(dict(p=p,r=r,derivative=derivative,jacobian=J,shift=h))
print('regular',sum(bool(t['derivative']) for t in out),'jacobian',sum(bool(t['jacobian']) for t in out),'rows',len(out))
print('triple',[t for t in out if t['p']==101603])
Path('exceptional_primes/oco_quartic_regular_report.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
