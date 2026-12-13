"""Numerical freeze-region diagnostics, NOT a global nonvanishing proof.
Standard library only. Run: python freeze_scan.py
"""
import cmath
import json
import math
from decimal import Decimal as D, localcontext

def atan_dec(x):
    z=x; total=x; k=1
    while True:
        z=-z*x*x
        new=total+z/(2*k+1)
        if new==total:return new
        total=new;k+=1

def expi_dec(t,pi):
    t=(t+pi)%(2*pi)-pi
    # Decimal remainder preserves the sign of its dividend.
    if t< -pi:t+=2*pi
    c=D(1);s=t;tc=c;ts=s;k=1
    while True:
        tc=-tc*t*t/D((2*k-1)*(2*k))
        ts=-ts*t*t/D((2*k)*(2*k+1))
        nc=c+tc;ns=s+ts
        if nc==c and ns==s:return c,s
        c,s=nc,ns;k+=1

def refined_distance(n):
    with localcontext() as ctx:
        ctx.prec=80
        pi=16*atan_dec(D(1)/5)-4*atan_dec(D(1)/239)
        a=2*atan_dec(D(1)/2);b=2*atan_dec(D(2)/3)
        x,y=expi_dec(-a*n,pi);u,v=expi_dec(b*n,pi)
        # denominator 34X+4-i, numerator (4+i)X+34.
        p,q=34*x+4,34*y-1
        r,s=4*x-y+34,x+4*y
        return str(((p*u-q*v+r)**2+(p*v+q*u+s)**2).sqrt()/(p*p+q*q).sqrt())

def scan(count=1000000):
    a=2*math.atan(.5);b=2*math.atan(2/3);q=math.sqrt(17)
    phi=math.atan(.25)
    delta=math.acos((1173-a*1139/b)/(68*q))
    rows={key:{"count":0,"near_001":0,"near_0001":0,"min_distance":2.1,"min_index":None} for key in ("freeze","outside")}
    first=[]
    for k in range(count):
        n=4+48*k
        th=(-a*n+phi)%math.tau
        freeze=abs(th-math.pi)<delta
        if freeze and len(first)<10:first.append(n)
        X=cmath.exp(1j*((-a*n)%math.tau))
        Y=cmath.exp(1j*((b*n)%math.tau))
        T=-((4+1j)*X+34)/(34*X+4-1j)
        e=abs(Y-T)
        row=rows["freeze" if freeze else "outside"]
        row["count"]+=1;row["near_001"]+=e<.01;row["near_0001"]+=e<.001
        if e<row["min_distance"]:row["min_distance"]=e;row["min_index"]=n
    for row in rows.values():
        n=row["min_index"];row["refined_distance"]=refined_distance(n)
        row["log10_required_distance_upper"]=math.log10(n)-math.log10(34-q)-n/2*math.log10(65)
    # Simpson integration of the relative phase velocity.
    m=10000;h=2*delta/m
    integral=0
    for i in range(m+1):
        t=math.pi-delta+i*h
        vel=b-a*1139/(1173+68*q*math.cos(t))
        integral+=(1 if i in (0,m) else (4 if i%2 else 2))*vel
    return {"status":"NUMERICAL_DIAGNOSTIC_ONLY","indices":count,"first_freeze_indices":first,
            "freeze_fraction":delta/math.pi,"arc_degrees":math.degrees(2*delta),
            "duration_index_units":2*delta/a,"relative_phase_change_rad":integral*h/(3*a),
            "shift_576_X_deg":math.degrees(math.remainder(-576*a,math.tau)),
            "shift_576_Y_deg":math.degrees(math.remainder(576*b,math.tau)),
            "groups":rows}

if __name__=="__main__":
    report=scan()
    with open("freeze_scan.json","x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps(report,indent=2))
