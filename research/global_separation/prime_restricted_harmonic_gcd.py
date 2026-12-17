import json,math,time
from pathlib import Path
import numpy as np
from sympy import factorint
from angular_fermat import normone_base,power,mul,CA,CB
from polynomial_spectral_test import order
P=Path('exceptional_primes')
J=149935;N=154700
checkpoint=json.loads(Path(r'D:\DOAM_ENGINE\research\global_separation\witt_long_checkpoint.json').read_text())
caps={int(k):v for k,v in checkpoint['caps'].items()}
def cyclic(a,b,m,n):
    nb=(n*(m-1)**2).bit_length()//8+1
    def enc(v):return int.from_bytes(b''.join(int(x).to_bytes(nb,'little') for x in v),'little')
    ar,ai=zip(*a);br,bi=zip(*b)
    def prod(x,y):
        buf=(enc(x)*enc(y)).to_bytes(2*n*nb,'little')
        c=[int.from_bytes(buf[i:i+nb],'little') for i in range(0,len(buf),nb)]
        return [(c[i]+c[i+n])%m for i in range(n)]
    rr=prod(ar,br);ii=prod(ai,bi);ab=prod([(x+y)%m for x,y in a],[(x+y)%m for x,y in b])
    return [((x-y)%m,(z-x-y)%m) for x,y,z in zip(rr,ii,ab)]
def cpow(a,e,m,n):
    r=[(1,0)]+[(0,0)]*(n-1)
    while e:
        if e&1:r=cyclic(r,a,m,n)
        e//=2
        if e:a=cyclic(a,a,m,n)
    return r
def trim(a):
    while len(a) and not np.any(a[-1]):a=a[:-1]
    return a
def inv(z,p):
    x,y=map(int,z);v=pow((x*x+y*y)%p,-1,p)
    return x*v%p,-y*v%p
def rem(a,b,p):
    a=trim(np.array(a,dtype=np.int64).reshape(-1,2).copy()%p);b=trim(np.array(b,dtype=np.int64).reshape(-1,2)%p)
    if not len(b):raise ZeroDivisionError
    d=len(b);u,v=inv(b[-1],p)
    while len(a)>=d:
        x,y=map(int,a[-1]);c=(x*u-y*v)%p;e=(x*v+y*u)%p
        k=len(a)-d;ar=a[k:,0];ai=a[k:,1];br=b[:,0];bi=b[:,1]
        ar[:]=(ar-c*br+e*bi)%p;ai[:]=(ai-c*bi-e*br)%p
        a=trim(a)
    return a
def pgcd(a,b,p):
    a=trim(np.array(a,dtype=np.int64).reshape(-1,2));b=trim(np.array(b,dtype=np.int64).reshape(-1,2))
    while len(b):a,b=b,rem(a,b,p)
    u,v=inv(a[-1],p);x=a[:,0];y=a[:,1]
    return np.column_stack(((x*u-y*v)%p,(x*v+y*u)%p))
def pmul(a,b,p):
    a=np.asarray(a,dtype=np.int64).reshape(-1,2);b=np.asarray(b,dtype=np.int64).reshape(-1,2)
    if not len(a) or not len(b):return np.empty((0,2),dtype=np.int64)
    r=np.zeros((len(a)+len(b)-1,2),dtype=np.int64)
    for k,(x,y) in enumerate(a):
        r[k:k+len(b),0]=(r[k:k+len(b),0]+x*b[:,0]-y*b[:,1])%p
        r[k:k+len(b),1]=(r[k:k+len(b),1]+x*b[:,1]+y*b[:,0])%p
    return trim(r)
def mpow(a,e,H,p):
    a=rem(a,H,p);r=np.array([(1,0)],dtype=np.int64)
    while e:
        if e&1:r=rem(pmul(r,a,p),H,p)
        e//=2
        if e:a=rem(pmul(a,a,p),H,p)
    return r
def minus_const(a,c,p):
    a=np.array(a,dtype=np.int64).reshape(-1,2).copy()
    if not len(a):a=np.zeros((1,2),dtype=np.int64)
    a[0]=(a[0]-np.array(c))%p
    return trim(a)
def solve(p):
    assert 3<p<2**30 and p%4==3 and math.gcd(p,65*N)==1;start=time.perf_counter();m=p*p
    X,Y=[power(normone_base(z,m),m,m) for z in [(8,1),(-4,7)]]
    oa,ob=[order(z,p,p+1) for z in [X,Y]];S=math.lcm(oa,ob)
    R=pow(65,24,p);G=order((R,0),p,p-1);assert math.gcd(S,G)==1
    hs,hg=math.gcd(S,N),math.gcd(G,N);d=S//hs
    # Generator of the restricted angular group; use BSGS only for its two frequency indices.
    a,b=[power(z,hs,p) for z in [X,Y]];oa,ob=[order(z,p,p+1) for z in [a,b]]
    delta=(1,0)
    for q,e in factorint(d).items():
        z,o=next((z,o) for z,o in [(a,oa),(b,ob)] if o%q**e==0)
        delta=mul(delta,power(z,o//q**e,p),p)
    assert order(delta,p,p+1)==d
    step=math.isqrt(d)+1;table={};z=(1,0)
    for k in range(step):table.setdefault(z,k);z=mul(z,delta,p)
    f=power(delta,(-step)%d,p)
    def log(z):
        for k in range(step+1):
            if z in table:return (k*step+table[z])%d
            z=mul(z,f,p)
        raise ValueError('log')
    u,v=log(a),log(b);D=[(0,0)]*d
    ca=mul(CA,power(X,J,m),m);cb=mul(CB,power(Y,J,m),m)
    for k,(x,y) in [(u,ca),(-u,(ca[0],-ca[1])),(v,cb),(-v,(cb[0],-cb[1]))]:
        i=k%d;D[i]=((D[i][0]+x*pow(4,-1,m))%m,(D[i][1]+y*pow(4,-1,m))%m)
    F=cpow(D,p,m,d);dif=[((x-a)%m,(y-b)%m) for (x,y),(a,b) in zip(F,D)]
    assert all(x%p==y%p==0 for x,y in dif)
    W=[(x//p,y//p) for x,y in dif];U=[(p-1,0)]+[(0,0)]*(d-1)+[(1,0)]
    H=pgcd(U,W,p);wdegree=len(H)-1
    # Scalar power only modulo the usually small W gcd, not the full quotient.
    if len(H)>1:
        K=minus_const(mpow(D,G//hg,H,p),(pow(-pow(R,-J,p),G//hg,p),0),p)
        H=pgcd(H,K,p)
    raw=H.copy()
    # Zero-cap angular factors. If q divides hs, the gate already fixes j mod q.
    for q in factorint(S):
        if len(H)<=1 or caps.get(q)!=0:continue
        if hs%q==0:
            if J%q==0:H=np.array([(1,0)],dtype=np.int64)
            continue
        k0=(-J*pow(hs,-1,q))%q
        E=minus_const(mpow([(0,0),(1,0)],d//q,H,p),power(delta,k0*(d//q),p),p)
        C=pgcd(H,E,p)
        # Exact quotient, with monic factors.
        H=quot(H,C,p)
    for q in factorint(G):
        if len(H)<=1 or caps.get(q)!=0:continue
        E=minus_const(mpow(D,G//q,H,p),(pow(-1,G//q,p),0),p)
        H=quot(H,pgcd(H,E,p),p)
    return dict(p=p,S=S,G=G,d=d,hs=hs,hg=hg,delta=delta,frequencies=[u,v],W_degree=wdegree,gate_degree=len(raw)-1,degree=len(H)-1,H=H.tolist(),seconds=time.perf_counter()-start)
def quot(a,b,p):
    a=np.array(a,dtype=np.int64).copy();b=np.array(b,dtype=np.int64);out=np.zeros((len(a)-len(b)+1,2),dtype=np.int64)
    assert tuple(b[-1])==(1,0)
    for k in range(len(out)-1,-1,-1):
        x,y=map(int,a[k+len(b)-1]);out[k]=(x,y)
        a[k:k+len(b),0]=(a[k:k+len(b),0]-x*b[:,0]+y*b[:,1])%p
        a[k:k+len(b),1]=(a[k:k+len(b),1]-x*b[:,1]-y*b[:,0])%p
    assert not np.any(a)
    return out
def ev(H,z,p):
    a=(0,0)
    for c in H[::-1]:
        a=mul(a,z,p);a=((a[0]+c[0])%p,(a[1]+c[1])%p)
    return a
if __name__=='__main__':
    data=json.loads((P/'prime_exact_gate_formula.json').read_text());ref={r['p']:r for r in data['rows']}
    sample=[263,1031,2411,41047,134039,90803,64591,101603,144407,146023]
    out={'scope':'Exact polynomial calculation in restricted angular quotient; no phase enumeration or ML. Archived phases used only after construction. Frozen zero caps, not full joint criterion.','rows':[]}
    path=P/'prime_restricted_harmonic_gcd.json'
    for p in sample:
        r=solve(p);expected=[v for v in ref[p]['phases'] if v['capzero']]
        assert r['degree']==len(expected)
        for v in expected:
            assert (v['r']-J)%r['hs']==0
            k=((v['r']-J)//r['hs'])%r['d']
            assert ev(r['H'],power(tuple(r['delta']),k,p),p)==(0,0)
        out['rows'].append(r);path.write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
        print(r,flush=True)
