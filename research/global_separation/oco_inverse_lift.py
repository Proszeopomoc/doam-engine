import json
from pathlib import Path
a=json.loads(Path('exceptional_primes/oco_inverse_archive_report.json').read_text())
out=[]
for t in a:
 p,D,E=t['p'],t['D'],t['E']; m=p*p
 d,e=D%p,E%p
 assert D==pow(d,p,m)
 target=pow(e,p,m)
 assert (target-E)%m==p*t['W_inverse']
 delta0=(target-D)%m
 assert ((t['delta']-delta0)%m)==(-p*t['W_inverse'])%m
 out.append(dict(p=p,r=t['r'],d=d,e=e,delta_mod_p=t['delta']%p,required_delta=delta0,actual_delta=t['delta'],lift_error=((E-target)%m)//p))
print('rows',len(out),'same residue',sum(t['d']==t['e'] for t in out),'zero E residue',sum(t['e']==0 for t in out))
print('triple',[t for t in out if t['p']==101603])
assert pow(1,7,49)==1 and pow(30,7,49)==30 and 30-1==29
Path('exceptional_primes/oco_inverse_lift_report.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
