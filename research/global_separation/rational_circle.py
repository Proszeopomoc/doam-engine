"""Exact rational circle verification, no floating-point phase arithmetic."""
import json,sys,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from doam import mul,powg,norm
def scale(a,z):return (a*z[0],a*z[1])
def sub(z,c):return (z[0]-c[0],z[1]-c[1])
def main():
    start=time.perf_counter()
    z=(1,0);v=(1,0);R=1;checks=0
    targets=((1,0),(0,1),(1,1),(1,-1),(3,2),(4,1))
    for n in range(1,1001):
        z=mul(z,(2,1));v=mul(v,(3,4));R*=5
        assert norm(z)==R and v==mul(z,z) and norm(v)==R*R
        assert (z[0]-2*z[1])%5==0 and z[1]%5!=0
        for c in targets:
            assert (c[0]-2*c[1])%5!=0
            N=norm(c);cross=z[0]*c[1]-z[1]*c[0]
            assert cross!=0
            delta=sub(scale(N,v),scale(R,mul(c,c)))
            assert norm(delta)==4*R*N*cross**2>=4*R*N
            checks+=1
        assert norm(sub(v,(R,0)))>=4*R
    assert mul((8,1),(3,4))==(20,35)
    report={"scope":"rational relative rotation, fixed target chord lower bound; no full nonvanishing proof",
            "indices":1000,"target_count":len(targets),"exact_chord_checks":checks,
            "coordinate_bit_length_at_n1000":max(abs(x).bit_length() for x in v),
            "denominator_bit_length_at_n1000":R.bit_length(),
            "seconds":time.perf_counter()-start}
    with Path(__file__).with_name("rational_circle_results.json").open("x",encoding="utf-8") as f:json.dump(report,f,indent=2)
    print(json.dumps(report,indent=2))
if __name__=="__main__":main()
