import json,collections,math
from pathlib import Path
from fractions import Fraction
from math import gcd,lcm
from sympy import factorint
from angular_fermat import normone_base,power
from local_global_obstruction import hard_mod
r=json.load(open('angular_fermat_results.json'));s=json.load(open('witt_long_checkpoint.json'));report=dict(last_prime=s['last_prime'],elapsed=s['elapsed'],population=s['results'],higher=s['higher'],raw_997_10000={},live_above997={})
for residue in (1,3):
 a=[x for x in r['rows'] if x['p']%4==residue];k=[(x['p'],c) for x in a for c in x['classes']];expected=sum(1/p for p,c in k);gate=[(p,c) for p,c in k if c['gates_compatible']];row=dict(primes=len(a),period_sum=sum(x['period'] for x in a),raw=len(k),raw_square=sum(c['e']>=2 for p,c in k),gate=len(gate),gate_square=sum(c['e']>=2 for p,c in gate),heuristic_square_mean_raw=expected,heuristic_square_mean_gate=sum(1/p for p,c in gate),raw_square_phases=[dict(p=p,**c) for p,c in k if c['e']>=2]);report['raw_997_10000'][str(residue)]=row
 print('RAW',residue,{k:v for k,v in row.items() if k!='raw_square_phases'})
 count=collections.Counter();weighted=0;eligible=0;ps=0
 for p,cs in s['live'].items():
  p=int(p)
  if p%4!=residue:continue
  ps+=1;eligible+=bool(cs);count.update(c['e'] for c in cs);weighted+=len(cs)/p
 row=dict(primes=ps,eligible_primes=eligible,phase_counts=dict(count),heuristic_mean_sum_live_over_p=weighted);report['live_above997'][str(residue)]=row;print('LIVE',residue,row)
def order(a,p,b):
 assert power(a,b,p)==(1,0)
 for q in factorint(b):
  while b%q==0 and power(a,b//q,p)==(1,0):b//=q
 return b
for v in s['results']:
 p=v['p'];j=v['j'];t=v['period'];assert j%p**2==0 and j%p**3 and hard_mod(4+48*j,p**3)==0 and hard_mod(4+48*v['j0'],p**3)==v['direct_cubic_residue'];a=order(power(normone_base((8,1),p),j,p),p,p+1 if p%4==3 else p-1);b=order(power(normone_base((-4,7),p),j,p),p,p+1 if p%4==3 else p-1);scale=order((pow(65,24*j,p),0),p,p-1);v['orders']=[a,b,scale];v['period_bound']=(p*p-1)//gcd(p*p-1,48) if p%4==3 else (p-1)//gcd(p-1,48);assert v['period_bound']%t==0
print('LATEST',s['results'][-1]);print('POPULATION',len(s['results']),len(set(v['p'] for v in s['results'])),s['last_prime'],s['elapsed']);report['scope']='Raw baseline before index gates, live checkpoint after ascending propagation; heuristic sum 1/p is not a probability theorem or calibrated significance test. All current phases independently checked modulo p^3. No new prime search.'
Path('exceptional_primes/split_inert_exposure.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8',newline='\n')
