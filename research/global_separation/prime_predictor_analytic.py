import json,math
from pathlib import Path
from sympy import primerange,nextprime
from polynomial_spectral_test import order,solve
from angular_fermat import normone_base,GATES
P=Path('exceptional_primes')
archive=json.loads((P/'final_population_140123.json').read_text())
hold=json.loads((P/'polynomial_holdout_results.json').read_text())
targets={v['p'] for v in archive['population']}
future={v['p'] for v in hold['new_joint_compatible']}
N=math.lcm(*(n for _,n in GATES))
def row(p):
    la,lb=[order(normone_base(z,p),p,p+1) for z in [(8,1),(-4,7)]]
    S=math.lcm(la,lb);G=order((pow(pow(65,24,p),S,p),0),p,p-1);T=S*G
    return dict(p=p,S=S,G=G,T=T,g=math.gcd(T,N),score=T/(p*(p-1)*math.gcd(T,N)),period=T/(p*p-1))
def assess(rows,target,key):
    ranked=sorted(rows,key=lambda x:(-x[key],x['p']))
    return {'n':len(rows),'positive':sum(r['p'] in target for r in rows),'top':{str(f):[r['p'] for r in ranked[:math.ceil(f*len(rows))] if r['p'] in target] for f in [.1,.25,.5]}}
test=[row(int(p)) for p in primerange(90803,archive['last_prime']+1) if p%4==3]
old=[row(r['p']) for r in hold['rows']]
out={'scope':'Post-hoc analytic heuristic, not validated probability: assume uniform D, W and compatible index. Exact gate fraction among all phases is 1/gcd(T,N); not necessarily among contact phases. Prior holdout already known. New sample ranking frozen before phase verification; no complete scan.', 'N':N,'test':{k:assess(test,targets,k) for k in ['score','period']},'prior_holdout':{k:assess(old,future,k) for k in ['score','period']}}
print('RETRO',out,flush=True)
p=max(r['p'] for r in old);rows=[]
while len(rows)<128:
    p=int(nextprime(p))
    if p%4==3:rows.append(row(p))
ranked=sorted(rows,key=lambda r:(-r['score'],r['p']))
out['prospective_plan']={'range':[rows[0]['p'],rows[-1]['p']],'all_scores':ranked,'selected':[r['p'] for r in ranked[:13]],'controls':[r['p'] for r in ranked[-13:]],'criterion':'raw H degree and original index gates; joint check separately if available'}
path=P/'prime_predictor_analytic.json'
path.write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
out['verification']=[]
for r in ranked[:13]+ranked[-13:]:
    z=solve(r['p'],False)
    for c in z['raw_phases']:c['gates_compatible']=all((c['j']-v)%math.gcd(c['modulus'],n)==0 for v,n in GATES)
    out['verification'].append({'p':r['p'],'degree':z['gcd_degree'],'phases':z['raw_phases']})
    if z['gcd_degree']:print('CONTACT',r['p'],z['gcd_degree'],z['raw_phases'],flush=True)
    path.write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print('PROSPECTIVE',[(r['p'],r['degree']) for r in out['verification']],flush=True)
