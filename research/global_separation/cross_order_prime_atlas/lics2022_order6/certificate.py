import json
from pathlib import Path
from math import atan2,degrees,sqrt
s=(2,3,1); initial=(0,3,11,-12,-125,-177);coeff=(6,-26,66,-130,150,-125)
def nextstate(x,m):return x[1:]+(sum(a*b for a,b in zip(coeff,x[::-1]))%m,)
def vp(x,p=5):
 assert x!=0;k=0
 while x%p==0:k+=1;x//=p
 return k
m=19;x=tuple(a%m for a in initial);start=x;z=[];tr=[(2,a) for a in s]
for n in range(180):
 assert x[0]==(tr[0][0]+tr[1][0]-2*tr[2][0])%m
 if not x[0]:z.append(n)
 x=nextstate(x,m);tr=[(b,(a0*b-5*a)%m) for a0,(a,b) in zip(s,tr)]
assert x==start and z==list(range(0,180,20));roots=[next(a for a in range(125) if a%5==ss and (a*a-ss*a+5)%125==0) for ss in s];fourth=[pow(a,4,125) for a in roots];d=[(a-1)//5 for a in fourth];assert roots==[12,93,96] and fourth==[111,76,31] and (d[0]+d[1]-2*d[2])%25==0 and (d[0]**2+d[1]**2-2*d[2]**2)%5==2
x=initial;count=0
for n in range(10001):
 if n and n%20==0:assert vp(x[0])==vp(n)+2;count+=1
 if n:assert x[0]!=0
 x=x[1:]+(sum(a*b for a,b in zip(coeff,x[::-1])),)
r=dict(mod19_state_period_certificate=180,zero_residues=z,unit_roots_mod125=roots,fourth_powers_mod125=fourth,unit_coefficients_mod25=d,angles_deg=[degrees(atan2(2,1)),degrees(atan2(sqrt(11),3)),degrees(atan2(sqrt(19),1))],exact_valuation_replays=count,finite_replay_limit=10000,proof='see README; no Lean yet')
Path('cross_order_prime_atlas/lics2022_order6/certificate.json').write_text(json.dumps(r,indent=2)+'\n',encoding='utf8',newline='\n');print(json.dumps(r))
