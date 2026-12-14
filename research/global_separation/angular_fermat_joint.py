#!/usr/bin/env python3
"""Ascending prime propagation for angular Fermat phase classes.
All eliminated classes have a recorded forced-prime obstruction.
"""
import json,sys
from pathlib import Path
from math import gcd,prod
from global_small_phase_orders import factors
sys.set_int_max_str_digits(0)
a=json.loads(Path('angular_fermat_results.json').read_text())
b=json.loads(Path('teich_joint_phase_results.json').read_text())
caps={int(p):e for p,e in b['remaining_max_exponents'].items()}
small_tables={(r['p'],r['k']):r['classes'] for r in b['surviving_tables']}
survivors={};removals=[];least=[];stats=[]
for row in a['rows']:
    p=row['p'];M=row['period']
    live=[];initial=sum(c['gates_compatible'] for c in row['classes'])
    # Every prime factor of M is smaller than p. Hence dependencies
    # are strictly descending and previously checked caps suffice.
    assert all(q<p for q,k in factors(M))
    for c in row['classes']:
        if not c['gates_compatible']:continue
        j,L=c['class'],c['modulus']
        assert L==M*p**(c['e']+1)
        fs=factors(gcd(j,M))
        reason=None
        for q,k in fs:
            assert q<p and q in caps
            if k>caps[q]:
                reason={'type':'forbidden_cap','q':q,'power':k,'cap':caps[q]};break
            if q<=997 and q not in (2,5,13):
                if not any((j-x)%gcd(L,N)==0 for x,N,_ in small_tables[(q,k)]):
                    reason={'type':'no_compatible_small_phase','q':q,'power':k};break
            if q>997:
                if not any(d['e']>=k and (j-d['class'])%gcd(L,d['modulus'])==0 for d in survivors[q]):
                    reason={'type':'no_compatible_angular_phase','q':q,'power':k};break
        if reason:
            removals.append({'p':p,'phase':c['phase'],'class':j,'modulus':L,'reason':reason})
            continue
        live.append(c)
        if all(q<=997 for q,k in fs):
            least.append({'p':p,'phase':c['phase'],'e':c['e']})
    survivors[p]=live
    caps[p]=max((c['e'] for c in live),default=0)
    stats.append({'p':p,'initial_classes':initial,'surviving_classes':len(live),'cap':caps[p]})
J=prod(p**e for p,e in caps.items())
N=4+48*J
hist={}
for e in caps.values():hist[str(e)]=hist.get(str(e),0)+1
counts={}
for r in removals:
    t=r['reason']['type'];counts[t]=counts.get(t,0)+1
report={'limit':a['limit'],'small_table_limit':997,'stats':stats,
        'removals':removals,'survivors':[{'p':p,'classes':rows} for p,rows in survivors.items() if rows],
        'least_large_phase_classes':least,'least_large_prime_count':len({r['p'] for r in least}),
        'least_large_prime_min':min((r['p'] for r in least),default=None),
        'remaining_caps':caps,'cap_histogram':hist,'removal_counts':counts,
        'surviving_large_prime_count':sum(bool(rows) for rows in survivors.values()),
        'surviving_large_classes':sum(map(len,survivors.values())),
        'smooth_j_upper':str(J),'smooth_n_upper':str(N),'smooth_j_bits':J.bit_length(),
        'smooth_n_bits':N.bit_length(),'below_archive':N<2**37767}
Path('angular_fermat_joint_results.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
print(json.dumps({k:v for k,v in report.items() if k in ('limit','least_large_prime_count','least_large_prime_min','cap_histogram','removal_counts','surviving_large_prime_count','surviving_large_classes','smooth_j_bits','smooth_n_bits','below_archive')},sort_keys=True))
