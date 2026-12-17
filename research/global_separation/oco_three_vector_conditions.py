import json
from pathlib import Path
from collections import Counter
from angular_fermat import normone_base,power,mul,CA,CB
out=[]
for row in json.loads(Path('exceptional_primes/polynomial_population_audit.json').read_text())['rows']:
 p,S,G=row['p'],row['S'],row['G']; m=p*p; R=pow(65,24,p)
 X,Y=[power(normone_base(z,m),m,m) for z in [(8,1),(-4,7)]]
 a,b=CA[0]%m,CA[1]%m; z,w=CB[0]%m,CB[1]%m
 targets={c['angular_r'] for c in row['raw_phases']}
 ordinary=Counter(); target=Counter(); inv=pow(2,-1,p)
 for r in range(S):
  s=(a*z+b*w)%m; d=(a*w-b*z)%m
  k=pow(pow(R,r,p)*(a+z)*inv%p,G,p)==pow(-1,G,p)
  fs=(pow(s,p,m)-s)%m; fd=(pow(d,p,m)-d)%m
  assert fs%p==fd%p==0
  key=''.join(str(int(v)) for v in (k,fs==0,fd==0))
  (target if r in targets else ordinary)[key]+=1
  a,b=mul((a,b),X,m); z,w=mul((z,w),Y,m)
 assert sum(target.values())==len(targets)
 out.append(dict(p=p,ordinary=dict(ordinary),target=dict(target)))
for kind in ['ordinary','target']:
 total=Counter()
 for row in out: total.update(row[kind])
 print(kind,dict(sorted(total.items())))
print('101603', [x for x in out if x['p']==101603])
Path('exceptional_primes/oco_three_vector_conditions_report.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
