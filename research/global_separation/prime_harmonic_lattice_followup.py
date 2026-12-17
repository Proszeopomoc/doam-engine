import json,statistics,collections,math
from pathlib import Path
from scipy.stats import mannwhitneyu
from sympy import factorint
from angular_fermat import normone_base,power
P=Path('exceptional_primes');path=P/'prime_harmonic_lattice.json'
d=json.loads(path.read_text());a=d['rows'];d['summary']={}
for k in ['full','restricted']:
    x=[r[k]['normalized'] for r in a if r['target']];y=[r[k]['normalized'] for r in a if not r['target']]
    z=mannwhitneyu(x,y,alternative='two-sided')
    d['summary'][k]=dict(median_target=statistics.median(x),median_control=statistics.median(y),U=float(z.statistic),nominal_p=float(z.pvalue),thresholds=[dict(threshold=t,targets=sum(v<=t for v in x),controls=sum(v<=t for v in y)) for t in [.25,.5,.75,1]])
    print(k,d['summary'][k],flush=True)
    for r in a:
        p=r['p'];h=r[k]['h'];x,y=r[k]['relation'];m=p*p
        A,B=[normone_base(z,m) for z in [(8,1),(-4,7)]]
        # Raw norm-one bases, not Teichmuller torsion lifts.
        from angular_fermat import mul
        Z=mul(power(A,x*h if x>=0 else (-x*h),m),power(B,abs(y*h),m),m)
        if x<0 or y<0:
            A=A if x>=0 else (A[0],-A[1]%m)
            B=B if y>=0 else (B[0],-B[1]%m)
            Z=mul(power(A,abs(x*h),m),power(B,abs(y*h),m),m)
        assert Z[0]%p==1 and Z[1]%p==0
        r[k]['lift_defect']=Z[1]//p
        r[k]['lift_survives']=Z==(1,0)
    print('raw lifts',k,[(flag,sum(r[k]['lift_survives'] for r in a if r['target']==flag)) for flag in [True,False]],flush=True)
# Candidate generation example: factor imaginary part of fixed Gaussian power, not prime-by-prime tests.
def gm(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def gp(a,n):
    r=(1,0)
    while n:
        if n&1:r=gm(r,a)
        n//=2
        if n:a=gm(a,a)
    return r
d['factor_examples']=[]
for r in a:
    k=r['restricted']
    if not r['target'] or k['norm2']>64:continue
    x,y=k['relation'];h=k['h'];Z=gm(gp((8,1 if x>=0 else -1),abs(x)),gp((-4,7 if y>=0 else -7),abs(y)))
    V=abs(gp(Z,24*h)[1]);assert V and V%r['p']==0
    f=factorint(V,limit=10000)
    from sympy import isprime
    candidates=[int(q) for q in f if q%4==3 and q>3 and isprime(q)]
    rec=dict(p=r['p'],relation=[x,y],h=h,integer_digits=len(str(V)),prime_factors=candidates,unfactored=[str(q) for q in f if not isprime(q)],recovered=r['p'] in candidates)
    d['factor_examples'].append(rec);print('factor',rec,flush=True)
path.write_text(json.dumps(d,indent=2)+'\n',encoding='utf8')
