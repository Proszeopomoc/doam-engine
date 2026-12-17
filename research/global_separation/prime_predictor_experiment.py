import json,math,collections
from pathlib import Path
import numpy as np
from sympy import primerange,factorint
from sklearn.tree import DecisionTreeClassifier,export_text
from sklearn.ensemble import RandomForestClassifier,ExtraTreesClassifier
from sklearn.linear_model import LogisticRegression
from sklearn.preprocessing import StandardScaler
from sklearn.pipeline import make_pipeline
from sklearn.metrics import average_precision_score,roc_auc_score
from polynomial_spectral_test import order
from angular_fermat import normone_base,power,mul
P=Path('exceptional_primes')
archive=json.loads((P/'final_population_140123.json').read_text())
targets={v['p'] for v in archive['population']}
hold=json.loads((P/'polynomial_holdout_results.json').read_text())
future={v['p'] for v in hold['new_joint_compatible']}
cut=90803
names=['logp','a','b','c','gcd_ab','lcm_ab','ratio_ab','joint_index','ord_equal','pmod3','pmod5','pmod7','pmod13','pmod17']
names += [f'{s}_{t}' for s in ['minus','plus'] for t in ['omega','bigfrac','v2','v3','v5','v7','v13','v17']]
names += [f'q{b}' for b in [2,3,5,7,13,17,65]]+['qa','qb','qrel','qprod']
def features(p):
    A,B=(8,1),(-4,7)
    x,y=[normone_base(z,p) for z in [A,B]]
    la,lb=order(x,p,p+1),order(y,p,p+1)
    S=math.lcm(la,lb);R=pow(65,24,p);G=order((pow(R,S,p),0),p,p-1)
    a,b,c=(p+1)//la,(p+1)//lb,(p-1)//G
    f=[math.log(p),a,b,c,math.gcd(a,b),math.lcm(a,b),max(a,b)/min(a,b),(p*p-1)//(S*G),int(a==b)]+[p%q for q in [3,5,7,13,17]]
    for n in [p-1,p+1]:
        d=factorint(n);f += [len(d),math.log(max(d))/math.log(n)]+[d.get(q,0) for q in [2,3,5,7,13,17]]
    m=p*p
    f += [(pow(b,p-1,m)-1)//p/p for b in [2,3,5,7,13,17,65]]
    x,y=[normone_base(z,m) for z in [A,B]]
    x,y=[power(z,p+1,m) for z in [x,y]]
    f += [z[1]//p/p for z in [x,y,mul((x[0],-x[1]%m),y,m),mul(x,y,m)]]
    return f
ps=[int(p) for p in primerange(998,archive['last_prime']+1) if p%4==3]
fs=sorted(v['p'] for v in hold['rows'])
allp=ps+fs
X=np.asarray([features(p) for p in allp]); y=np.asarray([int(p in (targets if p<=archive['last_prime'] else future)) for p in allp]); p=np.asarray(allp)
tr=p<cut;te=(p>=cut)&(p<=archive['last_prime']);fu=p>archive['last_prime']
def metric(mask,s):
    yy=y[mask];pp=p[mask];idx=np.argsort(-s,kind='stable')
    out={'n':len(yy),'positive':int(sum(yy)),'ap':float(average_precision_score(yy,s)),'auc':float(roc_auc_score(yy,s))}
    for frac in [.1,.25,.5]:
        k=math.ceil(len(yy)*frac);v=idx[:k];out[str(frac)]={'tested':k,'hits':int(sum(yy[v])),'primes':pp[v][yy[v]==1].tolist()}
    return out
models={'tree3':DecisionTreeClassifier(max_depth=3,min_samples_leaf=50,class_weight='balanced',random_state=42),'tree5':DecisionTreeClassifier(max_depth=5,min_samples_leaf=30,class_weight='balanced',random_state=42),'logistic':make_pipeline(StandardScaler(),LogisticRegression(class_weight='balanced',C=.1,max_iter=2000)), 'forest':RandomForestClassifier(n_estimators=300,max_depth=5,min_samples_leaf=20,class_weight='balanced',random_state=42,n_jobs=2),'extra':ExtraTreesClassifier(n_estimators=300,max_depth=5,min_samples_leaf=20,class_weight='balanced',random_state=42,n_jobs=2)}
out={'scope':'Exploratory retrospective split; archive targets already known; future 128 previously audited, not blind. Inert primes above 997 through cutoff treated as nonselected unless in ledger, subject to archive completeness. No angular phase enumeration. Fixed features and model settings, no tuning on test.','features':names,'cut':cut,'train_n':int(sum(tr)),'train_pos':int(sum(y[tr])),'models':{}}
for name,model in models.items():
    model.fit(X[tr],y[tr]); row={k:metric(mask,model.predict_proba(X[mask])[:,1]) for k,mask in [('train',tr),('test',te),('prior_holdout',fu)]}
    if name.startswith('tree'):row['rule']=export_text(model,feature_names=names)
    out['models'][name]=row
for name,s in [('small_p',-p),('equal_orders',X[:,8]),('full_period',-X[:,7])]:
    out['models'][name]={k:metric(mask,s[mask]) for k,mask in [('train',tr),('test',te),('prior_holdout',fu)]}
(P/'prime_predictor_experiment.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print('train',out['train_n'],out['train_pos'])
for name,row in out['models'].items():
    print(name,[(k,round(v['ap'],5),round(v['auc'],3),v['0.1']['hits'],v['0.25']['hits'],v['0.5']['hits']) for k,v in row.items() if isinstance(v,dict)])
print(out['models']['tree3']['rule'])
