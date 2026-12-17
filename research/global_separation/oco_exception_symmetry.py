import json
from pathlib import Path
from angular_fermat import normone_base,power,mul,CA,CB
out=[]
for row in json.loads(Path('exceptional_primes/polynomial_population_audit.json').read_text())['rows']:
 p,S,G=row['p'],row['S'],row['G']
 if p not in (5387,137363,101603): continue
 m=p*p; R=pow(65,24,p); inv=pow(2,-1,p)
 X,Y=[power(normone_base(z,m),m,m) for z in [(8,1),(-4,7)]]
 def state(r):
  a,b=mul(CA,power(X,r,m),m); z,w=mul(CB,power(Y,r,m),m)
  s=(a*z+b*w)%m; d=(a*w-b*z)%m
  k=pow(pow(R,r,p)*(a+z)*inv%p,G,p)==pow(-1,G,p)
  return dict(r=r,s=s,d=d,center=((a+z)**2+(b+w)**2)%m,fs=(pow(s,p,m)-s)%m//p,fd=(pow(d,p,m)-d)%m//p,K=k,relative=list(mul(power(X,r,m),power(Y,-r%S,m),m)))
 targets={c['angular_r'] for c in row['raw_phases']}
 rows=[state(r) for r in range(S)]
 selected=[x for x in rows if x['r'] in targets or (x['K'] and (x['d']%p==0 or x['fd']==0))]
 for x in selected:
  x['target']=x['r'] in targets
  x['same_center_mod_p']=[y['r'] for y in rows if (y['center']-x['center'])%p==0]
  x['same_center_mod_p2']=[y['r'] for y in rows if y['center']==x['center']]
  x['reflected_mod_p']=[y['r'] for y in rows if (y['s']-x['s'])%p==0 and (y['d']+x['d'])%p==0]
  x['inverse']=state(-x['r']%S)
 out.append(dict(p=p,S=S,selected=selected))
print(json.dumps(out))
Path('exceptional_primes/oco_exception_symmetry_report.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
