import json
from pathlib import Path
from angular_fermat import power,mul,CA,CB
from local_global_obstruction import hard_mod
P=Path('exceptional_primes')
a=json.loads((P/'final_population_140123.json').read_text())
b=json.loads((P/'polynomial_holdout_results.json').read_text())
c=json.loads((P/'prime_predictor_iterations.json').read_text())
records=a['population']+b['new_joint_compatible']+[r for r in c['independent_validation'] if r['joint_compatible']]
assert len(records)==46
rows=[]
for r in records:
    p,j=r['p'],r['j'];m=p**3
    x=mul(CA,power((8,1),48*j,m),m);y=mul(CB,power((-4,7),48*j,m),m)
    C=(2+x[0]+y[0])%m
    u=hard_mod(4+48*j,m)
    assert u==(2*(C+24*j))%m==0
    assert j%p**2==C%p**2==0 and j%m!=0 and C!=0
    rows.append(dict(p=p,j=j,Cmodp3=C,jmodp3=j%m,readout=u,valuation=2))
(P/'harmonic_factor_bridge_replay.json').write_text(json.dumps(dict(scope='46 previously selected phases; original recurrence mod p^3 and contact factor bridge, not actual integer zero',rows=rows),indent=2)+'\n',encoding='utf8')
print('FACTOR BRIDGE',len(rows),'PASS',flush=True)
