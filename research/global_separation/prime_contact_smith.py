import json,math
from pathlib import Path
from polynomial_spectral_test import order
from angular_fermat import normone_base,power,mul,CA,CB
P=Path('exceptional_primes')
def gm(a,b,m=None):
    z=(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    return tuple(x%m for x in z) if m else z
def add(a,b,m=None):
    z=(a[0]+b[0],a[1]+b[1])
    return tuple(x%m for x in z) if m else z
def sub(a,b,m=None):return add(a,(-b[0],-b[1]),m)
def conv(a,b,m):
    n=len(a);c=[(0,0)]*n
    for i,x in enumerate(a):
        if x==(0,0):continue
        for j,y in enumerate(b):
            if y!=(0,0):c[(i+j)%n]=add(c[(i+j)%n],gm(x,y,m),m)
    return c
def cpow(a,e,m):
    r=[(1,0)]+[(0,0)]*(len(a)-1)
    while e:
        if e&1:r=conv(r,a,m)
        e//=2
        if e:a=conv(a,a,m)
    return r
def coeff(d,u,v,G,m=None):
    a=[(0,0)]*d
    for k,z in [(u,CA),(-u,(CA[0],-CA[1])),(v,CB),(-v,(CB[0],-CB[1]))]:
        a[k%d]=add(a[k%d],z,m)
    c=cpow(a,G,m)
    c[0]=add(c[0],(pow(4,G,m) if m else 4**G,0),m)
    return c
def matrix(c):
    n=len(c);return [[c[(i-j)%n] for j in range(n)] for i in range(n)]
def gdiv(a,b):
    d=b[0]**2+b[1]**2
    x,y=gm(a,(b[0],-b[1]))
    assert x%d==y%d==0
    return x//d,y//d
def det(c):
    a=matrix(c);n=len(a);last=(1,0);sign=1
    for k in range(n-1):
        if a[k][k]==(0,0):
            j=next((j for j in range(k+1,n) if a[j][k]!=(0,0)),None)
            if j is None:return (0,0)
            a[k],a[j]=a[j],a[k];sign=-sign
        pivot=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                a[i][j]=gdiv(sub(gm(pivot,a[i][j]),gm(a[i][k],a[k][j])),last)
        for i in range(k+1,n):a[i][k]=(0,0)
        last=pivot
    return sign*a[-1][-1][0],sign*a[-1][-1][1]
def val(z,p,k):
    v=0
    while v<k and z[0]%p==z[1]%p==0:
        v+=1;z=(z[0]//p,z[1]//p)
    return v
def local_smith(c,p,k):
    m=p**k;a=matrix(c);n=len(a);out=[]
    for h in range(n):
        v,i,j=min((val(a[i][j],p,k),i,j) for i in range(h,n) for j in range(h,n))
        if v==k:out.extend([k]*(n-h));break
        a[h],a[i]=a[i],a[h]
        for row in a:row[h],row[j]=row[j],row[h]
        out.append(v);pv=p**v;mm=m//pv
        x,y=a[h][h];x//=pv;y//=pv
        inv=pow((x*x+y*y)%mm,-1,mm);w=(x*inv%mm,-y*inv%mm)
        for i in range(h+1,n):
            z=a[i][h];q=gm((z[0]//pv,z[1]//pv),w,mm)
            for j in range(h,n):a[i][j]=sub(a[i][j],gm(q,a[h][j],m),m)
            assert a[i][h]==(0,0)
    return out
# Inputs from the fixed archived full angular coordinates, not discovered by Smith.
archive=json.loads((P/'polynomial_population_audit.json').read_text())
ref={r['p']:r for r in archive['rows']+archive['controls']}
out={'scope':'Specific recurrence. Contact matrix over Gaussian integers for fixed angular group and scalar order; local Smith valuation test only on three archived primes. Inputs d,u,v,G recovered from known p. No new prime search or claim of global exclusion.','rows':[]}
for p in [263,1031,2411]:
    r=ref[p];d,G=r['S'],r['G'];g=tuple(r['g'])
    a,b=[normone_base(z,p) for z in [(8,1),(-4,7)]]
    # Small demonstration only: obtain exponents from archived group by direct lookup.
    tab={power(g,k,p):k for k in range(d)};u,v=tab[a],tab[b]
    c=coeff(d,u,v,G,p**3);vs=local_smith(c,p,3)
    rec=dict(p=p,d=d,G=G,u=u,v=v,smith_valuation_hist={str(k):vs.count(k) for k in range(4)},raw_degree=sum(v>=2 for v in vs),expected=r['gcd_degree'])
    assert rec['raw_degree']==rec['expected']
    if p==263:
        import sys
        sys.set_int_max_str_digits(0)
        exact=det(coeff(d,u,v,G));assert exact[1]==0 and exact[0]!=0
        v=0;q=abs(exact[0])
        while q%p==0:q//=p;v+=1
        assert v==sum(vs)
        rec['integer_determinant_digits']=len(str(abs(exact[0])));rec['determinant_vp']=v
        rec['determinant_sha256']=__import__('hashlib').sha256(str(exact[0]).encode()).hexdigest()
    out['rows'].append(rec);print(rec,flush=True)
(P/'prime_contact_smith.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
