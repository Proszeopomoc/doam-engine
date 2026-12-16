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
 assert (x*x+y*y)%m==(s*s+v*v)%m==1
 M=(D+E)%m; N=(E-D)%m
 assert (M-a*x-c*s)%m==(N-b*y-d*v)%m==0
 # eliminate second circle, then eliminate y^2 using first circle
 A=d*d*a*a-c*c*b*b
 B=-2*d*d*M*a; C=-2*c*c*N*b
 F=d*d*M*M+c*c*N*N+c*c*b*b-c*c*d*d
 assert (A*x*x+B*x+C*y+F)%m==0
 # square to eliminate y, exact necessary quartic
 Q=A*x*x+B*x+F
 assert (Q*Q-C*C*(1-x*x))%m==0
 E0=pow(E%p,p,m); M0=(D+E0)%m;N0=(E0-D)%m
 B0=-2*d*d*M0*a;C0=-2*c*c*N0*b
 F0=d*d*M0*M0+c*c*N0*N0+c*c*b*b-c*c*d*d
 q0=A*x*x+B0*x+F0
 residual=(q0*q0-C0*C0*(1-x*x))%m
 assert residual%p==0
 out.append(dict(p=p,r=r,quartic_lift_digit=residual//p,actual_x=x))
print('rows',len(out),'nonzero quartic',sum(t['quartic_lift_digit']!=0 for t in out))
print('triple',[t for t in out if t['p']==101603])
Path('exceptional_primes/oco_reflection_norm_report.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
