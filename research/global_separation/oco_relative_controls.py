import json
from pathlib import Path
from angular_fermat import normone_base,power,mul,CA,CB
out=[]
for row in json.loads(Path('exceptional_primes/polynomial_population_audit.json').read_text())['rows']:
 p,S,G=row['p'],row['S'],row['G']; R=pow(65,24,p)
 X,Y=[power(normone_base(z,p),p*p,p) for z in [(8,1),(-4,7)]]
 a,b=CA[0]%p,CA[1]%p; z,w=CB[0]%p,CB[1]%p
 targets={c['angular_r'] for c in row['raw_phases']}
 counts=[0,0,0,0]; matched=[0,0,0,0]
 for r in range(S):
  s=(a*z+b*w)%p; d=(a*w-b*z)%p
  D=(a+z)*pow(2,-1,p)%p
  if pow(pow(R,r,p)*D%p,G,p)==pow(-1,G,p):
   dest=matched if r in targets else counts
   dest[0]+=1; dest[1]+=s==0; dest[2]+=d==0; dest[3]+=s!=0 and d!=0
  a,b=mul((a,b),X,p); z,w=mul((z,w),Y,p)
 assert matched[0]==len(targets)
 out.append(dict(p=p,ordinary=counts,target=matched))
print('ordinary', [sum(x['ordinary'][i] for x in out) for i in range(4)])
print('target', [sum(x['target'][i] for x in out) for i in range(4)])
print('101603', [x for x in out if x['p']==101603])
Path('exceptional_primes/oco_relative_controls_report.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
