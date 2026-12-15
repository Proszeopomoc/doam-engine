import json,sys,math
from pathlib import Path
from sympy import primerange,n_order
limit=int(sys.argv[1]) if len(sys.argv)>1 else 1000
P=list(primerange(2,limit+1)); rows=[]
for r in range(1,11):
 for s in range(2,12):
  roots=list(range(s,s+r));good=[];bad=[];full=[];partial=[]
  for p in P:
   if any(a%p==0 for a in roots) or len({a%p for a in roots})!=r:bad.append(p);continue
   good.append(p);w=[a for a in roots if pow(a,p-1,p*p)==1]
   if w:partial.append([p,w])
   if len(w)==r:full.append(p)
  rows.append(dict(order=r,roots=roots,good_count=len(good),bad=bad,period_nonlift=full,root_nonlift=partial))
original=json.loads(Path('../exceptional_primes/population.json').read_text());out=dict(limit=limit,metric='split-root period nonlift and individual root nonlift',rows=rows,hard6_separate_metric=[x['p'] for x in original['results']]);Path(f'pilot_{limit}.json').write_text(json.dumps(out,indent=2)+'\n');print('PASS',len(rows),'recurrences',len(P),'primes', 'full events',sum(len(r['period_nonlift']) for r in rows),'partial events',sum(len(r['root_nonlift']) for r in rows))
