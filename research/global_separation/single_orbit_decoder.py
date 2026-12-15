"""Exact single-orbit decoder; targeted controls, not a scan."""
from math import gcd

def mul(z, w):
    a,b=z; c,d=w
    return a*c-b*d, a*d+b*c

def power(z, n):
    out=(1,0)
    while n:
        if n&1:
            out=mul(out,z)
        z=mul(z,z); n//=2
    return out

def root5(n):
    I,m=2,5
    for _ in range(1,n):
        I+=((-((I*I+1)//m)*pow(2*I,-1,5))%5)*m
        m*=5
    assert (I*I+1)%m==0 and I%5==2
    return I

def root13_17(n):
    J,m=5,13
    for _ in range(1,n):
        J+=((-((J*J+1)//m)*pow(2*J,-1,13))%13)*m
        m*=13
    J+=((4-J)*pow(m,-1,17)%17)*m
    assert (J*J+1)%(17*m)==0 and J%13==5 and J%17==4
    return J

def decode(n,s):
    assert n%48==4
    M,N,R=5**n,13**n,65**(n//2)
    L=17*N; det=1139*N
    assert L>78*R
    J=root13_17(n)
    t=(s*J)%L
    if 2*t>L: t-=L
    if abs(t)>39*R: return None,"imaginary interval"
    c,d=power((3,2),n)
    A,B,C,D=38*c+d,-c-30*d,38*d-c,30*c-d
    assert A*D-B*C==det and gcd(A,L)==1 and (A*J-C)%L==0
    p,q=D*s-B*t,A*t-C*s
    if p%det or q%det: return None,"integral inverse"
    a,b=p//det,q//det
    if a*a+b*b!=M: return None,"norm"
    if (a+root5(n)*b)%M: return None,"root projection"
    if (a%7,b%7)!=(0,4): return None,"phase7"
    assert A*a+B*b==s and C*a+D*b==t
    return (a,b,t),"accepted"

def control(n):
    a,b=power((2,-1),n); c,d=power((3,2),n)
    s=(38*c+d)*a+(-c-30*d)*b
    t=(38*d-c)*a+(30*c-d)*b
    actual,why=decode(n,s)
    assert actual==(a,b,t),why
    target,reason=decode(n,-n//2)
    assert (target is not None)==(s==-n//2)
    print(f"n={n}: actual scalar reconstruction PASS; zero target: {reason}")

if __name__=="__main__":
    for n in (4,52,100):
        control(n)
