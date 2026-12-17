import json,math
from pathlib import Path
import numpy as np
from sympy import primerange
from sklearn.linear_model import LogisticRegression
from sklearn.preprocessing import StandardScaler
from sklearn.pipeline import make_pipeline
from sklearn.metrics import average_precision_score
from sklearn.ensemble import ExtraTreesClassifier
from polynomial_spectral_test import order,solve
from angular_fermat import normone_base,power,mul,CA,CB,GATES
P=Path('exceptional_primes')
# Reuse only feature definitions, not the previous training or evaluation.
src=Path('prime_predictor_experiment.py').read_text()
exec(compile(src[:src.index('ps=[int(p)')],'feature_defs','exec'))
base_names=names[:]
N=math.lcm(*(n for _,n in GATES))
def expanded(p):
    f=features(p);a,b,c=map(int,f[1:4]);S=(p+1)//math.gcd(a,b);G=(p-1)//c;T=S*G;g=math.gcd(T,N)
    q=T/(p*(p-1)*g)
    m=p*p
    # Fixed coefficient Fermat defects and relative principal-unit directions.
    A,B=[normone_base(z,m) for z in [(8,1),(-4,7)]]
    x,y=[power(z,p+1,m)[1]//p for z in [A,B]]
    vals=[CA[0],CA[1],CB[0],CB[1],CA[0]**2+CA[1]**2,CB[0]**2+CB[1]**2,CA[0]*CB[0]+CA[1]*CB[1],CA[0]*CB[1]-CA[1]*CB[0],57179,69063]
    h=[((pow(v,p-1,m)-1)%m)//p/p if v%p else 0 for v in vals]
    h += [((x+y)%p)/p,((x-y)%p)/p,((x*pow(y,-1,p))%p)/p if y else 0]
    h += [((CA[0]*x+CB[0]*y)%p)/p,((CA[1]*x+CB[1]*y)%p)/p]
    h += [math.log(q),math.log(S),math.log(G),math.log(g),math.log(math.gcd(a,b)*c*g)]
    return f+h,q
ps=[int(p) for p in primerange(998,archive['last_prime']+1) if p%4==3]
old=json.loads((P/'prime_predictor_analytic.json').read_text())
untested=sorted(r['p'] for r in old['prospective_plan']['all_scores'] if r['p'] not in {v['p'] for v in old['verification']})
allp=np.array(ps+untested);pairs=[expanded(int(p)) for p in allp];X=np.array([v[0] for v in pairs]);Q=np.array([v[1] for v in pairs]);Y=np.array([int(p in targets) for p in allp])
train=allp<90803;test=(allp>=90803)&(allp<=140123);new=allp>140123
# Train only on old training split; later data is reused diagnostic, not blind.
def evaluate(mask,s):
    p=allp[mask];y=Y[mask];ix=np.lexsort((p,-s));pos=np.flatnonzero(y[ix])+1
    return dict(n=len(p),hits=[int(sum(pos<=math.ceil(len(p)*f))) for f in [.1,.25,.5]],all_rank=int(max(pos)),all_fraction=float(max(pos)/len(p)),precision_at_all=float(len(pos)/max(pos)),ap=float(average_precision_score(y,s)),positive_ranks=pos.tolist())
scores={'analytic':Q}
for label,cols in [('base',list(range(41))),('coefficient',list(range(41,X.shape[1]))),('combined',list(range(X.shape[1]))),('no_p',list(range(1,X.shape[1])))]:
    for C in [.01,.1,1]:
        model=make_pipeline(StandardScaler(),LogisticRegression(class_weight='balanced',C=C,max_iter=2000))
        model.fit(X[train][:,cols],Y[train]);s=model.predict_proba(X[:,cols])[:,1]
        scores[f'{label}_{C}']=s
        if C==.1:scores[f'{label}_Q']=s*Q
# Exact small integer support proxy: no fitted coefficients.
scores['sqrt_Q']=np.sqrt(Q)
# Fixed ensemble, not selected on reused test: combine Q with coefficient model only.
scores['frozen_mix']=Q*(.5+scores['coefficient_0.1'])
out={'scope':'Iterative retrospective diagnostics on same test labels, not independent validation. No target-phase features. New verification only on previously untested members of frozen sample. No global exclusion.', 'features':int(X.shape[1]),'models':{}}
for k,s in scores.items():
    out['models'][k]={'train':evaluate(train,s[train]),'test':evaluate(test,s[test])}
    print(k,out['models'][k]['test'],flush=True)
# Freeze 20 highest mixed candidates before exact phase checks.
p=allp[new];s=scores['frozen_mix'][new];ix=np.lexsort((p,-s))
out['new_plan']={'rule':'Q*(0.5+coefficient logistic C=.1)','ranked':[[int(p[i]),float(s[i])] for i in ix],'selected':[int(p[i]) for i in ix[:20]]}
path=P/'prime_predictor_iterations.json'
path.write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
out['verification']=[]
for v in out['new_plan']['selected']:
    r=solve(v,False)
    for c in r['raw_phases']:c['gates_compatible']=all((c['j']-a)%math.gcd(c['modulus'],n)==0 for a,n in GATES)
    out['verification'].append({'p':v,'degree':r['gcd_degree'],'phases':r['raw_phases']})
    path.write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    if r['gcd_degree']:print('CONTACT',v,r['raw_phases'],flush=True)
print('NEW',[(r['p'],r['degree']) for r in out['verification']],flush=True)
