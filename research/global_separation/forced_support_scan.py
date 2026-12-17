import math,json,time
from pathlib import Path
from array import array
P=Path('exceptional_primes')
base=json.loads((P/'joint65_support_jump.json').read_text())
R,L=int(base['r'],16),int(base['L'],16)
B=1000000
s=array('I',range(B+2))
for i in range(2,math.isqrt(B+1)+1):
    if s[i]==i:
        for j in range(i*i,B+2,i):
            if s[j]==j:s[j]=i
def factors(n,f):
    while n>1:
        q=s[n];f[q]=f.get(q,1)*q;n//=q
def gp(x,y,n,m):
    a,b=1,0
    while n:
        if n&1:a,b=(a*x-b*y)%m,(a*y+b*x)%m
        x,y=(x*x-y*y)%m,2*x*y%m
        n//=2
    return a,b
cache={}
def residue(p,m):
    if (p,m) in cache:return cache[p,m]
    if p in (2,3,5,7,13):
        assert L%m==0
        return R%m
    f={}
    factors(p-1,f)
    if p%4==3:factors(p+1,f)
    if m>p:f[p]=m//p
    x,t=0,1
    for q,g in f.items():
        assert q<p or (q==p and g<m)
        x+=t*((residue(q,g)-x)*pow(t,-1,g)%g);t*=g
    a,_=gp(8,1,x,m);b,c=gp(-4,7,x,m)
    v=(-68*a-8*b+2*c)%m
    if m>p:assert v%(m//p)==cache[p,m//p]
    cache[p,m]=v
    return v
hits=[];n=0;start=time.time()
for p in range(11,B+1):
    if p==13 or s[p]!=p:continue
    v=residue(p,p);n+=1
    if p<=53017:assert v==R%p
    if v==4:
        w=(residue(p,p*p)-4)*pow(240,-1,p*p)%(p*p)
        hits.append([p,w]);print('HIT',p,w,flush=True)
print(n,len(cache),hits,time.time()-start)
(P/'forced_support_scan.json').write_text(json.dumps(dict(limit=B,count=n,hits=hits,rows=[[p,m,v] for (p,m),v in sorted(cache.items())]))+'\n')
