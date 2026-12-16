import json,collections,time
from pathlib import Path
from polynomial_spectral_test import solve
D=Path('exceptional_primes');final=json.load(open(D/'final_population_140123.json'));groups=collections.defaultdict(list)
for r in final['population']:groups[r['p']].append(r)
rows=[];start=time.perf_counter();raw=0;selected=0;reciprocal=[]
for p,rs in groups.items():
 r=solve(p,False);known={v['j'] for v in rs};found={v['j'] for v in r['raw_phases']};assert known<=found
 r['recorded_count']=len(known);r['extra_raw_count']=len(found-known);raw+=len(found);selected+=len(known)
 for v in r['raw_phases']:v['recorded']=v['j'] in known
 roots={tuple(v['root']) for v in r['raw_phases']};pairs=sorted((x,y) for x,y in roots if (x,-y%p) in roots)
 if pairs:reciprocal.append(dict(p=p,roots=pairs))
 rows.append(r)
 if p>=100000:print('CASE',p,'W',r['W_roots'],'H',r['gcd_degree'],'recorded',len(known),'time',round(r['spectral_seconds'],4),flush=True)
# Prespecified negative and rejected controls, not all unselected primes.
controls=[]
for p in (1031,2411,2731,3019,3347,4259,6007,6563,6691,6791,7027,7451):
 r=solve(p,True);controls.append(r)
report=dict(rows=rows,controls=controls,raw_phase_count=raw,recorded_phase_count=selected,prime_count=len(groups),degree_hist=dict(collections.Counter(r['gcd_degree'] for r in rows)),W_root_hist=dict(collections.Counter(r['W_roots'] for r in rows)),reciprocal_roots=reciprocal,angular_positions=sum(r['S'] for r in rows),full_positions=sum(r['T'] for r in rows),spectral_seconds=sum(r['spectral_seconds'] for r in rows),scope='targeted replay of final selected primes plus 12 prespecified controls, not exhaustive coverage of rejected primes. Complete root scan within each tested angular subgroup; no full phase enumeration. GCD reconstructed from common roots, raw phase multiplicity checked against recorded subset.')
(D/'polynomial_population_audit.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8',newline='\n');print({k:v for k,v in report.items() if k not in ('rows','controls')});print('CONTROL_DEGREES',[(r['p'],r['gcd_degree']) for r in controls]);print('ELAPSED',time.perf_counter()-start)
