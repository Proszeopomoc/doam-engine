from pathlib import Path
import math,json,sys,re
from sympy import factorint,primerange
sys.set_int_max_str_digits(0)
P=Path('exceptional_primes')
a=json.loads((P/'prime_contact_order_joint_caps.json').read_text())
caps={v['p']:v['cap'] for v in a['stats']}
src=Path('ConcreteArchiveNative.lean').read_text(encoding='utf-8-sig')
def literal(k):return int(re.search('^def '+k+r' : Nat := ([0-9]+)$',src,re.M)[1])
r,L=literal('r'),literal('M')
assert L==2**4096*3**2048*5**4096*7**2048*13**4096 and 0<r<L
base={2,3,5,7,13}
need={}
def require(p,e):
    if p in base:return
    if p not in need:
        need[p]=0
        for q,b in factorint(p*p-1).items():
            assert q<p
            require(int(q),int(b))
    need[p]=max(need[p],e)
for p in primerange(2,53018):require(p,1)
for p,c in caps.items():require(p,c+1)
def gp(z,n,m):
    x,y=1,0
    u,v=z
    while n:
        if n&1:x,y=(x*u-y*v)%m,(x*v+y*u)%m
        u,v=(u*u-v*v)%m,2*u*v%m
        n//=2
    return x,y
def corr(n,m):
    x,_=gp((8,1),n,m)
    y,z=gp((-4,7),n,m)
    return (68*x+8*y-2*z)%m
# independent scalar second order recurrence via companion matrix
def trace(t,c,d,n,m):
    x,y=1,0
    u,v=0,1
    while n:
        if n&1:x,y=(x*u-65*y*v)%m,(x*v+y*u+t*y*v)%m
        u,v=(u*u-65*v*v)%m,(2*u*v+t*v*v)%m
        n//=2
    return (x*c+y*d)%m
steps=[]
for p,e in sorted(need.items()):
    m=1
    for i in range(e):
        T=(p*p-1)*m
        assert L%T==0 and L%(p*m)!=0
        x=r%T;M=p*m
        C=corr(x,M)
        assert C==(trace(16,68,544,x,M)+trace(-8,8,-46,x,M))%M
        for z in [(8,1),(-4,7)]:assert gp(z,T,M)==(1,0)
        v=(r+C)%M
        assert v%m==0
        t=(-v//m*pow((L%M)//m,-1,p))%p
        r+=t*L;L*=p
        assert r<L and (r+C)%M==0
        steps.append([p,i+1,x,C,t])
        m=M
assert (r-4)%48==0 and L%48==0
j=(r-4)//48;K=L//48
low=5
assert j%25 and j%5==0 and all(j%p for p in (2,3,7,13))
forced={}
for p,c in caps.items():
    assert K%p**(c+1)==0 and j%p**(c+1)
    if j%p==0:
        e=next(i for i in range(1,c+1) if j%p**(i+1))
        forced[p]=e;low*=p**e
assert K%low==0
high=(j//low).bit_length()-1
assert j>low*2**high
out=dict(primes=len(need),digits=len(steps),lower_exp=r.bit_length()-1,first_dyadic_t=r.bit_length()-1,forced=forced,low=low,high_gt_exp=high,other_forced=[p for p in need if p not in caps and j%p==0],r=hex(r),L=hex(L),steps=steps)
print({k:v for k,v in out.items() if k not in ('r','L','steps')})
(P/'joint65_support_jump.json').write_text(json.dumps(out)+'\n')
