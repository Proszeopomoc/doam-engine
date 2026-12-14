#!/usr/bin/env python3
"""Replay scalar phase classes and propagate forced prime powers."""
from math import gcd
from pathlib import Path
import json
from global_small_phase_orders import factors
from scalar_phase_wieferich import check
from global_phase_reduced import primes_upto

a=json.loads(Path('scalar_phase_wieferich_results.json').read_text())
b=json.loads(Path('teich_joint_phase_results.json').read_text())
initial=json.loads(Path('teich_smooth_support_results.json').read_text())
Jinitial=int(initial['smooth_j_upper']);Jjoint=int(b['smooth_j_upper'])
assert [r['p'] for r in a['rows']]==[p for p in primes_upto(a['limit']) if p>997]
caps={int(p):e for p,e in b['remaining_max_exponents'].items()}
tables={(r['p'],r['k']):r['classes'] for r in b['surviving_tables']}
removals=[];survivors=[];least=[]
for r in a['rows']:
    p=r['p']
    assert r==check(p,Jinitial,Jjoint)
    for c in r['classes']:
        if not c['gates_compatible']:continue
        j,M=c['parameter_class'],c['parameter_modulus']
        g=gcd(j,M); fs=factors(g)
        for q,k in fs:
            if q==p:continue
            if q<=997 and k>caps[q]:
                reason={'type':'forbidden_cap','q':q,'power':k,'cap':caps[q]};break
            if q<=997 and q not in (2,5,13):
                bad=next((h for h in range(1,k+1) if not any((j-x)%gcd(M,N)==0 for x,N,_ in tables[(q,h)])),None)
                if bad is not None:
                    reason={'type':'incompatible_forced_small_phase','q':q,'power':bad};break
        else:
            reason=None
        witness={'p':p,'class':c,'forced_prime_powers':fs}
        if reason:
            removals.append(dict(witness,reason=reason));continue
        survivors.append(witness)
        if all(q<=997 or q==p for q,k in fs):
            least.append(witness)
report={'checked_primes':len(a['rows']),'removals':removals,'survivors':survivors,
        'least_large_prime_survivors':least,
        'surviving_prime_count':len({r['p'] for r in survivors}),
        'least_large_prime_count':len({r['p'] for r in least})}
Path('scalar_phase_joint_results.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
print('PASS: replayed',len(a['rows']),'primes; removed',len(removals),'classes; surviving primes',
      report['surviving_prime_count'],'least-large primes',report['least_large_prime_count'])
