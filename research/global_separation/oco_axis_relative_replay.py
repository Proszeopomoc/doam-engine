import json
from pathlib import Path
from fractions import Fraction
p=Path('exceptional_primes')
rows=json.loads((p/'oco_axis_dynamics_report.json').read_text())
out=[]
for r in rows:
 k=r['k']; x,y=r['P']; z,w=r['Q']; s,t=r['W']; R=65**k
 S=x*z+y*w; D=x*w-y*z
 assert S*S+D*D==19652*R**4
 assert s*s+t*t==1173*R*R+2*S
 if out:
  a,b=out[-1]['S'],out[-1]['D']
  assert (S,D)==(-2975*a+3000*b,-3000*a-2975*b)
 out.append(dict(k=k,S=S,D=D,defect=s+k,delta=None if not k else s+k-out[-1]['defect']))
best=min(out,key=lambda r:Fraction(abs(r['defect']),65**r['k']))
print('states',len(out),'closest normalized k',best['k'],'distance',float(Fraction(abs(best['defect']),65**best['k'])))
print('sign crossings',sum(a['defect']*b['defect']<0 for a,b in zip(out,out[1:])))
(p/'oco_axis_relative_replay.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
