#!/usr/bin/env python3
"""Replay existing angular classes via the finite lifted original correction.
No Teichmuller representatives, norm inversion, or new prime enumeration.
"""
from pathlib import Path
from math import gcd
import json
from global_small_phase_orders import power,mul,readout,A,B
a=json.loads(Path('angular_fermat_results.json').read_text())
count=0;hist={}
for row in a['rows']:
    p,S,M=row['p'],row['angular_period'],row['period']
    s=pow(65,24*S,p)
    assert power(A,48*S,p)==power(B,48*S,p)==(s,0)
    assert pow(s,p-1,p)==1
    for c in row['classes']:
        e=c['e']; j=c['class']; q=p**e;m=p*q
        r=q*(c['angular_r']*pow(q,-1,S)%S)
        assert 0<=r<S*q and j>=r and (j-r)%(S*q)==0
        T=readout(4+48*r,m,index=0)
        K=pow(4,p-1,m)
        F=(pow(T,p-1,m)-K)%m
        assert F%q==0 and F!=0
        digit=(-F*pow(12*K,-1,m))%m
        assert digit==c['digit']==j%m
        # The lifted angular shift scales the ORIGINAL correction.
        scale=pow(65,24*(j-r),m)
        assert (readout(4+48*j,m,index=0)-scale*T)%m==0
        assert (F+12*j*K)%m==0
        hist[str(e)]=hist.get(str(e),0)+1;count+=1
report={'primes':len(a['rows']),'classes':count,'valuation_histogram':hist,
        'method':'original integer correction at r=p^e*(angular_r*(p^e)^(-1) mod S)',
        'scope':'Replay of existing exact local certificates, not global zero exclusion.'}
Path('angular_bridge_replay.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
print(json.dumps(report,sort_keys=True))
