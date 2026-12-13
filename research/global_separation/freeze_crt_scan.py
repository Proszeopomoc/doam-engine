"""Freeze scan on the surviving CRT progression; numerical diagnostic only."""
import cmath,math,json
from decimal import Decimal as D, localcontext
from pathlib import Path
from freeze_scan import atan_dec

def scan(count=1000000):
    data=json.loads(Path("crt_bound_997.json").read_text(encoding="utf-8"))
    r=int(data["residue"]);L=int(data["modulus"])
    with localcontext() as ctx:
        ctx.prec=len(str(L))+100
        pi=16*atan_dec(D(1)/5)-4*atan_dec(D(1)/239)
        a=2*atan_dec(D(1)/2);b=2*atan_dec(D(2)/3)
        tau=2*pi
        x0=float((-a*r)%tau);y0=float((b*r)%tau)
        dx=float((-a*L)%tau);dy=float((b*L)%tau)
    a=2*math.atan(.5);b=2*math.atan(2/3);q=math.sqrt(17)
    phi=math.atan(.25);delta=math.acos((1173-a*1139/b)/(68*q))
    rows={key:{"count":0,"near_001":0,"near_0001":0,"min_distance":2.1,"min_k":None} for key in ("freeze","outside")}
    for k in range(count):
        tx=(x0+dx*k)%math.tau;ty=(y0+dy*k)%math.tau
        freeze=abs((tx+phi)%math.tau-math.pi)<delta
        X=cmath.exp(1j*tx);Y=cmath.exp(1j*ty);T=-((4+1j)*X+34)/(34*X+4-1j)
        e=abs(Y-T);row=rows["freeze" if freeze else "outside"]
        row["count"]+=1;row["near_001"]+=e<.01;row["near_0001"]+=e<.001
        if e<row["min_distance"]:row["min_distance"]=e;row["min_k"]=k
    return {"status":"NUMERICAL_DIAGNOSTIC_ONLY","indices":count,"residue_digits":len(str(r)),"modulus_digits":len(str(L)),"phase_reduction_decimal_precision":len(str(L))+100,"initial_X_deg":math.degrees(x0)%360,"initial_Y_deg":math.degrees(y0)%360,"step_X_deg":math.degrees(dx)%360,"step_Y_deg":math.degrees(dy)%360,"groups":rows}
if __name__=="__main__":
    report=scan()
    with open("freeze_crt_scan.json","x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps(report,indent=2))
