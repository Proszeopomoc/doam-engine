import json,math
from pathlib import Path
import numpy as np
from sklearn.model_selection import StratifiedKFold
from sklearn.metrics import average_precision_score
P=Path('exceptional_primes')
src=Path('prime_predictor_iterations.py').read_text()
exec(compile(src[:src.rindex('ps=[int(p)')],'feature_defs','exec'))
arc=json.loads((P/'final_population_140123.json').read_text())
h=json.loads((P/'polynomial_holdout_results.json').read_text())
v=json.loads((P/'prime_predictor_iterations.json').read_text())
old=json.loads((P/'prime_predictor_analytic.json').read_text())
targets={r['p'] for r in arc['population']}|{r['p'] for r in h['new_joint_compatible']}|{r['p'] for r in v['independent_validation'] if r['joint_compatible']}
assert len(targets)==44
# Preserve previous archive scope; include small positive263 but do not assume negative labels below998.
ps=sorted({int(p) for p in primerange(998,140124) if p%4==3}|targets|{r['p'] for r in h['rows']}|{r['p'] for r in old['verification']}|{r['p'] for r in v['verification']})
p=np.array(ps);Y=np.array([int(x in targets) for x in ps]);pairs=[expanded(x) for x in ps];X=np.array([a for a,b in pairs]);Q=np.array([b for a,b in pairs])
# Deterministic stratified 5-fold. All predictions for held-out items only.
folds=list(StratifiedKFold(n_splits=5,shuffle=True,random_state=42).split(X,Y))
scores={k:np.zeros(len(p)) for k in ['Q','M','Q2','combined','union_rank']}
foldreport=[]
for k,(tr,te) in enumerate(folds):
    q=Q[te]
    models=[]
    for cols in [np.arange(41,61),np.arange(61)]:
        model=make_pipeline(StandardScaler(),LogisticRegression(class_weight='balanced',C=.1,max_iter=2000))
        model.fit(X[tr][:,cols],Y[tr]);models.append(model.predict_proba(X[te][:,cols])[:,1])
    m,b=models
    vals={'Q':q,'M':m,'Q2':q*(.5+m),'combined':q*(.5+b)}
    # Within-fold relative ranks ensure comparable budget across folds.
    for name,s in vals.items():
        ix=np.lexsort((p[te],-s));rank=np.empty(len(te));rank[ix]=(np.arange(len(te))+1)/len(te);scores[name][te]=rank
    scores['union_rank'][te]=np.minimum(scores['Q'][te],scores['combined'][te])
    foldreport.append({'fold':k,'size':len(te),'positive':int(Y[te].sum())})
out={'scope':'All 44 known selected-compatible primes, retrospective fivefold out-of-fold. No presumed negatives below998 or among 82 unverified primes. Selected labels assumed complete in original archived scope. Reused model design and labels; not blind generalization. No angular scans.','folds':foldreport,'n':len(p),'positives':int(Y.sum()),'models':{}}
for name,s in scores.items():
    ix=np.lexsort((p,s));rank=np.empty(len(p),dtype=int);rank[ix]=np.arange(len(p))+1
    pos=rank[Y==1];rmax=int(max(pos))
    row={'hits':{str(f):int(sum(pos<=math.ceil(f*len(p)))) for f in [.1,.25,.5,.75]},'all_rank':rmax,'all_fraction':rmax/len(p),'precision_at_all':44/rmax,'ap':float(average_precision_score(Y,-s)),'positive_ranks':[[int(a),int(b)] for a,b in zip(p[Y==1],pos)]}
    out['models'][name]=row
    print(name,{k:v for k,v in row.items() if k!='positive_ranks'},flush=True)
    print('worst',sorted(row['positive_ranks'],key=lambda t:-t[1])[:6],flush=True)
(P/'prime_predictor_known44.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
