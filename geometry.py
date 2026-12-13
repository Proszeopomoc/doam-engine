"""Exact geometric diagnostics. No floating-point proof claims."""
from doam import mul,powg,norm,value,HARD

def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def weighted(a):return 38*a[0]-a[1],a[0]-30*a[1]

def hard_geometry(k,M=None):
    if type(k) is not int or k<0 or (M is not None and (type(M) is not int or M<2)):
        raise ValueError("invalid k or modulus")
    a=weighted(powg((2,-1),2*k,M));b=powg((3,2),2*k,M)
    d=dot(a,b);c=cross(a,b);rhs=norm(a)*norm(b)-k*k
    if M is None:
        assert d*d+c*c==norm(a)*norm(b)
        assert 2*d+2*k==value(HARD,2*k)
        return {"k":k,"dot":d,"cross":c,"necessary_square":rhs,"exact_value":2*d+2*k}
    assert (d*d+c*c-norm(a)*norm(b))%M==0
    assert (2*d+2*k-value(HARD,2*k,M))%M==0
    return {"k":k,"dot":d%M,"cross":c%M,"necessary_square":rhs%M,"value_mod":(2*d+2*k)%M}

def hard_square_sieve(moduli=(5,7,8,11,13,16,17,19,23,25,29,31,37,41,43,47),budget=200000):
    """For candidates k=2 mod 24, check complete modular state cycles.
    A negative square-residue test eliminates a necessary condition only.
    If no survivors, the verified k class plus this sieve would exclude zeros.
    """
    if type(budget) is not int or not 1<=budget<=1000000:raise ValueError("invalid budget")
    out=[];used=0
    for M in moduli:
        if type(M) is not int or not 2<=M<=10000:raise ValueError("invalid modulus")
        a=powg((2,-1),4,M);b=powg((3,2),4,M);h=powg((2,-1),48,M);j=powg((3,2),48,M)
        k=2%M;seen={};flags=[];squares={x*x%M for x in range(M)}
        state=(k,a,b)
        while state not in seen and used<budget:
            seen[state]=len(flags)
            k,a,b=state
            flags.append((norm(weighted(a))*norm(b)-k*k)%M in squares)
            state=((k+24)%M,mul(a,h,M),mul(b,j,M));used+=1
        if state not in seen:
            out.append({"modulus":M,"status":"UNKNOWN_BUDGET"});break
        start=seen[state];survivors=sum(flags)
        out.append({"modulus":M,"prefix":start,"period":len(flags)-start,"survivors":survivors,"tested":len(flags),"eliminated":len(flags)-survivors})
    return {"status":"NO_CONCLUSION" if not any(r.get("survivors")==0 for r in out) else "NECESSARY_CONDITION_EXCLUDED", "rows":out,"work_units":used}
