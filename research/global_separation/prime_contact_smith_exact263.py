import json,sys,math,time,hashlib
from pathlib import Path
sys.set_int_max_str_digits(0)
P=Path('exceptional_primes')
src=Path('prime_contact_smith.py').read_text()
exec(compile(src[:src.index('# Inputs from')],'smith_defs','exec'))
def bareiss(a):
    a=[r[:] for r in a];n=len(a);last=(1,0);sign=1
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
def ggcd(a,b):
    while b!=(0,0):
        d=b[0]**2+b[1]**2;x,y=gm(a,(b[0],-b[1]))
        q=((2*x+d)//(2*d),(2*y+d)//(2*d))
        a,b=b,sub(a,gm(q,b))
    # unique associate in first quadrant, real strictly positive
    if a==(0,0):return a
    return next(z for z in [a,(-a[1],a[0]),(-a[0],-a[1]),(a[1],-a[0])] if z[0]>0 and z[1]>=0)
def digits(z):return max(len(str(abs(x))) for x in z)
def vp(z,p):
    assert z!=(0,0)
    k=0
    while all(x%p==0 for x in z):k+=1;z=tuple(x//p for x in z)
    return k
start=time.perf_counter()
p,d,u,v,G=263,11,1,3,131
c=coeff(d,u,v,G);M=matrix(c);D=bareiss(M)
assert D[1]==0 and D[0]!=0
old=json.loads((P/'prime_contact_smith.json').read_text())['rows'][0]
assert hashlib.sha256(str(D[0]).encode()).hexdigest()==old['determinant_sha256']
adj=[]
for j in range(d):
    # adj[j,0] = cofactor[0,j]
    z=bareiss([row[:j]+row[j+1:] for row in M[1:]])
    if j%2:z=(-z[0],-z[1])
    adj.append(z)
    print('COFACTOR',j,digits(z),flush=True)
g=(0,0)
for z in adj:g=ggcd(g,z)
s=gdiv(D,g)
# Verify full integer adjugate identity using circulant symmetry.
def dot(a,b):
    r=(0,0)
    for x,y in zip(a,b):r=add(r,gm(x,y))
    return r
assert [dot(row,adj) for row in M]==[D]+[(0,0)]*(d-1)
b=[gdiv(z,g) for z in adj]
assert [dot(row,b) for row in M]==[s]+[(0,0)]*(d-1)
content=(0,0)
for z in b:content=ggcd(content,z)
assert content==(1,0)
assert vp(D,p)==5 and vp(g,p)==3 and vp(s,p)==2
# Independent scalar integer reconstruction by rational norm, if s is real up to a unit.
out=dict(scope='Exact global Gaussian largest Smith invariant for the fixed 263 parameter tuple. Cofactors first column sufficient because inverse of nonsingular circulant is circulant. No prime scan, no proof for unknown parameters.',p=p,d=d,u=u,v=v,G=G,det_digits=digits(D),cofactor_gcd_digits=digits(g),largest_factor_digits=digits(s),v_det=vp(D,p),v_minor_gcd=vp(g,p),v_largest=vp(s,p),det=list(map(str,D)),cofactor_gcd=list(map(str,g)),largest_factor=list(map(str,s)),primitive_inverse_column=[list(map(str,z)) for z in b],seconds=time.perf_counter()-start)
(P/'prime_contact_smith_exact263.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print({k:v for k,v in out.items() if k not in ['det','cofactor_gcd','largest_factor','primitive_inverse_column']},flush=True)
