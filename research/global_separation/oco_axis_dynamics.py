import json
from pathlib import Path
x,y,z,w=34,0,4,1
out=[]
for k in range(129):
 R=65**k
 assert x*x+y*y==1156*R*R
 assert z*z+w*w==17*R*R
 s,t=x+z,y+w
 u=2*(s+k)
 out.append(dict(k=k,P=[x,y],Q=[z,w],W=[s,t],axis_defect=s+k,u=u))
 x,y,z,w=63*x-16*y,16*x+63*y,-33*z+56*w,-56*z-33*w
assert [r['u'] for r in out[:3]]==[76,4134,228720]
print('states',len(out),'zero',sum(r['u']==0 for r in out))
print('first',out[:3])
Path('exceptional_primes/oco_axis_dynamics_report.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
