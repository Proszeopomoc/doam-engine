import json,collections
from pathlib import Path
from math import gcd
A=(8,1);B=(-4,7)
def mul(a,b,m=None):
 c=(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]);return tuple(x%m for x in c) if m else c
def powers(a,N,m=None):
 s=[(1,0)]
 for _ in range(N):s.append(mul(s[-1],a,m))
 return s
N=1000;aa=powers(A,N);bb=powers(B,N);a48=powers(A,48,48);b48=powers(B,48,48);assert a48[-1]==b48[-1]==(1,0)
a23=powers(A,24,23);b23=powers(B,24,23);assert a23[12]==b23[12]==(0,21) and a23[24][1]==b23[24][1]==0
# Same minimal characteristic polynomial if a!=0 and (b,c)!=0.
def gates(a,b,c):return [n for n in range(48) if (n+a*a48[n][0]+b*b48[n][0]+c*b48[n][1])%48==0]
def axis_certificate(a,b,c,g):return not g or (c==0 and all(n%24==12 for n in g))
family=[];hist=collections.Counter();positive=[];certified=[]
for a in range(-8,9):
 if not a:continue
 for b in range(-8,9):
  for c in range(-4,5):
   if b==c==0:continue
   g=gates(a,b,c);cert=axis_certificate(a,b,c,g);zs=[n for n in range(N+1) if n+a*aa[n][0]+b*bb[n][0]+c*bb[n][1]==0];assert not(cert and zs)
   hist['total']+=1;hist['cert_mod48' if not g else 'cert_axis23' if cert else 'not_certified']+=1
   if zs:hist['with_zero_in_window']+=1;hist['positive_zero_in_window']+=any(n>0 for n in zs);positive.append(dict(a=a,b=b,c=c,zeros=zs,gates=g))
   if cert:certified.append(dict(a=a,b=b,c=c,gates=g,certificate='mod48 empty' if not g else 'common 23-axis'))
   family.append(dict(a=a,b=b,c=c,gates=g,certificate=cert,zeros=zs))
examples=[]
for name,a,b,c in [('Former Hard',8,4,0),('New Hard',68,8,-2),('Control zero 1',1,4,1),('Control zero 2',1,-15,10)]:
 g=gates(a,b,c);zs=[n for n in range(N+1) if n+a*aa[n][0]+b*bb[n][0]+c*bb[n][1]==0];examples.append(dict(name=name,a=a,b=b,c=c,initial=[n+a*aa[n][0]+b*bb[n][0]+c*bb[n][1] for n in range(6)],gates=g,zeros_in_window=zs,certificate=axis_certificate(a,b,c,g)))
assert examples[0]['certificate'] and examples[0]['gates']==[36] and examples[1]['gates']==[4] and 1 in examples[2]['zeros_in_window'] and 2 in examples[3]['zeros_in_window']
# Direct phase readouts for original surviving modulo-48 branches, n=4+48j /36+48j.
phase=[]
for n0 in (4,36):
 for j in range(11):
  n=n0+48*j;x=tuple(k%23 for k in aa[n]);y=tuple(k%23 for k in bb[n]);phase.append(dict(n=n,A=x,B=y))
report=dict(window=N,grid={'a':[-8,8],'b':[-8,8],'c':[-4,4],'exclusions':'a=0 or b=c=0'},counts=dict(hist),examples=examples,certificates=certified,with_observed_zeros=positive,all_family=family,phase23=phase,scope='same orbit family, constructed controls; no claim complete zeros unless certified; original window is redundant sanity check, not new lower bound')
Path('cross_order_prime_atlas/linear_drift_family/results.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8',newline='\n');print('COUNTS',dict(hist));print('EXAMPLES',examples);print('POSITIVE_EXAMPLES', [r for r in positive if any(n>0 for n in r['zeros'])][:15]);print('AXIS_EXAMPLES',[r for r in certified if r['certificate']=='common 23-axis'][:10]);print('MAX_OBSERVED_ZERO',max(n for r in positive for n in r['zeros']));print('PHASE23',phase)
