#!/usr/bin/env python3
"""Necessary-condition propagation on exact prime-power phase tables.
All eliminations have CRT or forced-divisor witnesses; no probabilistic steps.
"""
import argparse
import hashlib
import json
from math import gcd, prod
from pathlib import Path


GATES=((435,1300),(2,7),(12,17))
BASE_SHA256='cd28e769447b24d394c9f6059028f3d2293767480ebc495536f6df477a9245be'


def compatible(x,m,y,n):
    return (x-y)%gcd(m,n)==0


def main(source,output):
    raw=Path(source).read_bytes()
    assert hashlib.sha256(raw).hexdigest()==BASE_SHA256
    base=json.loads(raw)
    a={row['p']:row['max_exponent'] for row in base['rows']}
    a.update({2:0,5:1,13:0})
    initial=a.copy()
    tables={(row['p'],c['k']):[(row['p']**c['k']*t,row['p']**c['k']*c['phase_length'],t)
                              for t in c['zero_phases']]
            for row in base['rows'] for c in row['checks']}
    rounds=[]
    while True:
        updates={}; new_tables={}; removals=[]
        for (p,k),vals in tables.items():
            if k>a[p]: continue
            live=[]
            for j,L,t in vals:
                reason=None
                for v,m in GATES:
                    if not compatible(j,L,v,m):
                        reason={'gate':[v,m],'gcd':gcd(L,m)}; break
                if reason is None:
                    for q,e in a.items():
                        d=q**(e+1)
                        if L%d==0 and j%d==0:
                            reason={'forbidden_power':[q,e+1]}; break
                if reason is None:
                    for q,e in a.items():
                        if q==p or q in (2,5,13): continue
                        for h in range(1,e+1):
                            d=q**h
                            if L%d==0 and j%d==0 and not any(
                                compatible(j,L,v,m) for v,m,_ in tables[(q,h)]
                            ):
                                reason={'forced_power_no_compatible_phase':[q,h]}; break
                        if reason is not None: break
                if reason is None: live.append((j,L,t))
                else: removals.append({'p':p,'k':k,'t':t,'index_class':[j,L],'reason':reason})
            new_tables[(p,k)]=live
            if not live: updates[p]=min(updates.get(p,a[p]),k-1)
        if not removals and not updates: break
        rounds.append({'removals':removals,'exponent_updates':updates})
        tables.update(new_tables); a.update(updates)
    upper=prod(p**e for p,e in a.items())
    nmax=4+48*upper
    result={'base_sha256':BASE_SHA256,'gates':GATES,'rounds':rounds,
            'additional_excluded':[p for p in initial if initial[p]>0 and a[p]==0],
            'remaining_max_exponents':a,
            'exponent_histogram':{str(k):sum(e==k for p,e in a.items() if p not in (2,5,13)) for k in range(3)},
            'surviving_phase_count':sum(len(v) for (p,k),v in tables.items() if k<=a[p]),
            'surviving_tables':[{'p':p,'k':k,'classes':[list(x) for x in v]} for (p,k),v in tables.items() if k<=a[p]],
            'smooth_j_upper':str(upper),'smooth_n_upper':str(nmax),'smooth_n_bit_length':nmax.bit_length(),
            'archived_lower_floor_log2':37767,
            'smooth_support_excluded_conditional_on_archived_lower':nmax < 2**37767}
    Path(output).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
    print(json.dumps({k:v for k,v in result.items() if k in ('additional_excluded','exponent_histogram','surviving_phase_count','smooth_n_bit_length','smooth_support_excluded_conditional_on_archived_lower')},sort_keys=True))


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--source',default='teich_smooth_support_results.json')
    parser.add_argument('--output',default='teich_joint_phase_results.json')
    args=parser.parse_args()
    main(args.source,args.output)
