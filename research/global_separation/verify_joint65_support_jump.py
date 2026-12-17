from pathlib import Path
import math,json,re
P=Path('exceptional_primes')
d=json.loads((P/'joint65_support_jump.json').read_text())
R,L=int(d['r'],16),int(d['L'],16)
s=Path('ConcreteArchiveNative.lean').read_text(encoding='utf-8-sig')
import sys
sys.set_int_max_str_digits(0)
def lit(k):return int(re.search('^def '+k+r' : Nat := ([0-9]+)$',s,re.M)[1])
M=lit('M')
assert 0<R<L and R%M==lit('r') and R>=2**148943
def prime(p):return p>1 and all(p%q for q in range(2,math.isqrt(p)+1))
def mul(a,b,m):return ((a[0]*b[0]-a[1]*b[1])%m,(a[1]*b[0]+a[0]*b[1])%m)
def power(a,n,m):
    z=(1,0)
    for bit in bin(n)[2:]:
        z=mul(z,z,m)
        if bit=='1':z=mul(z,a,m)
    return z
# Rebuild from final modulus alone, ignoring all stored digits and correction values.
ps=sorted({p for p,*_ in d['steps']})
assert all(prime(p) and p not in (2,3,5,7,13) for p in ps)
assert {p for p in range(2,53018) if prime(p)}<=set(ps)|{2,3,5,7,13}
assert {x[1] for x in json.loads((P/'prime_contact_order_generator_2048.json').read_text())['generated']}<=set(ps)|{7}
for p in ps:
    assert M%(p*p-1)==0 and (R-4)%p
    q=p
    while L%q==0:

        t=(p*p-1)*(q//p)
        assert M%t==0
        for z in [(8,1),(-4,7)]:assert power(z,t,q)==(1,0)
        x=power((8,1),R%t,q)
        y=power((-4,7),R%t,q)
        assert (R+68*x[0]+8*y[0]-2*y[1])%q==0
        M*=p
        q*=p
assert (R-4)%7 and M==L and (R-4)%240==0 and (R-4)//240>2**148935
assert math.gcd((R-4)//240,L//240)==1
print('PASS',len(ps),R.bit_length(),L.bit_length())
