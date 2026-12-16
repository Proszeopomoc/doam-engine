"""Exact low-order joint contact digits; no new candidate search."""
from pathlib import Path
import json
def lift_i(p,k,i):
    m=p
    for _ in range(1,k):
        i=next(i+a*m for a in range(p) if ((i+a*m)**2+1)%(p*m)==0)
        m*=p
    return i
def gmul(a,b,m):
    return ((a[0]*b[0]-a[1]*b[1])%m,(a[0]*b[1]+a[1]*b[0])%m)
def gp(a,n,m):
    b=(1,0)
    while n:
        if n&1:b=gmul(b,a,m)
        a=gmul(a,a,m);n//=2
    return b
def read(n,m):
    return (n+68*gp((8,1),n,m)[0]+2*gmul((4,1),gp((-4,7),n,m),m)[0])%m
def split(n,p,k):
    m=p**k;i=lift_i(p,k,2 if p==5 else 5)
    u=2-i;uc=2+i;v=3+2*i;vc=3-2*i
    if p==5:
        g=(n+34*pow(uc*vc,n,m)+(4-i)*pow(uc*v,n,m))%m
        e=pow(u,n,m)*(34*pow(v,n,m)+(4+i)*pow(vc,n,m))%m
    else:
        g=(n+34*pow(uc*vc,n,m)+(4+i)*pow(u*vc,n,m))%m
        e=pow(v,n,m)*(34*pow(u,n,m)+(4-i)*pow(uc,n,m))%m
    assert (g+e)%m==read(n,m)
    return g
def constants(n):
    assert n%48==4 and n%20==4 and n%156==136
    i=lift_i(5,2,2);assert i==7
    C=(34*pow(3+2*i,n,25)+(4+i)*pow(3-2*i,n,25))%25
    assert C==15
    H5=pow((2-i)//5,n,5)*(C//5)%5
    i=lift_i(13,3,5);assert i==239
    m=169;v=3+2*i;u=2-i;uc=2+i;vc=3-2*i
    E=pow(v//13,n,m)*(34*pow(u,n,m)+(4-i)*pow(uc,n,m))%m
    A=uc*vc;B=u*vc
    D=(1+(34*pow(A,n,m)*(pow(A,48,m)-1)+(4+i)*pow(B,n,m)*(pow(B,48,m)-1))*pow(48,-1,m))%m
    H13=E*pow(D,-1,m)%m
    # q is normalized CRT contact: gamma-n = 65^n*q mod65^(n+2)
    a=5*H5*pow(pow(13,n,25),-1,25)%25
    b=H13*pow(pow(5,n,169),-1,169)%169
    q=a+25*((b-a)*pow(25,-1,169)%169)
    assert (H5,E,D,H13,a,b,q)==(3,110,66,58,15,19,1540)
    return dict(H5=H5,E13=E,D13=D,H13=H13,mod25=a,mod169=b,q=q,digits=[q%65,q//65])
controls=[]
# Three fixed gate representatives, not zero searches.
for n in (142564,142564+371280,142564+2*371280):
    row=constants(n)
    for p,D,extra in ((5,1,1),(13,row["D13"],2)):
        for h in (2,3,5):
            m=p**(h+extra);delta=48*p**h
            g0=split(n,p,h+extra);g1=split(n+delta,p,h+extra)
            assert (g1-g0-delta*D)%m==0
    controls.append(dict(n=n,**row,projection_and_slope="PASS"))
out=dict(scope="Necessary at a hypothetical zero; low residue and slope controls, no new zero exclusion",
 baseline="e216f2e",conditional_digits_little_endian=[45,23],controls=controls)
Path(__file__).with_name("joint65_contact_digits_report.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
print(json.dumps(out,indent=2))
