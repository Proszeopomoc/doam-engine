#!/usr/bin/env python3
"""Check a returned EffectiveVojta.Cut for our single A2 chart.
Checks algebraic shape and degree/height budgets, NOT solver correctness.
No cut supplied => only a labelled synthetic self-test.
"""
from fractions import Fraction
from math import gcd,lcm
from pathlib import Path
import argparse,ast,json,sys
sys.set_int_max_str_digits(0)
L=2**100

def coeff(code):
    re=im=Fraction(0)
    for k,(a,b) in enumerate(code):
        q=Fraction(a,b) if b else Fraction(0)
        if k%4==0:re+=q
        elif k%4==1:im+=q
        elif k%4==2:re-=q
        else:im-=q
    return re,im

S={2,5,13,17,67}

def radical_out(n):
    n=abs(n)
    assert n>0
    r=1
    p=2
    while p*p<=n:
        if n%p==0:
            if p not in S:r*=p
            while n%p==0:n//=p
        p+=1
    if n>1 and n not in S:r*=n
    return r

def mandatory_points():
    # For rational integer x,y, the Segre tuple [1,x,y,xy] is
    # primitive and h=log(|xy|) for nonzero x,y.
    # B=xy*G; N^(1) outside S is at most log R.
    # If |xy|>=R^2, h/2>=log R>log R+log2-1.
    # Thus any valid cut for epsilon=1/2, C=-1 must contain this point.
    rows=[]
    for x in range(-8,9):
        for y in range(-8,9):
            if not x or not y:continue
            g=x*y+x+y+68
            if not g:continue
            H=abs(x*y)
            R=radical_out(x*y*g)
            if H>=R*R:
                rows.append({'x':x,'y':y,'G':g,'H':H,'R':R})
    return rows

def missed_points(Z):
    rows=mandatory_points()
    return [r for r in rows if any(sum(c[j]*r['x']**i*r['y']**k
                for (i,k),c in Z.items())!=0 for j in (0,1))]

def normalize(cut):
    patch,terms=cut
    if patch!=0:raise ValueError('not our sole affine chart')
    P={}
    for vs,c in terms:
        # Exact upstream Poly.eval semantics for missing indices.
        if any(v not in (0,1) for v in vs):continue
        ij=(vs.count(0),vs.count(1))
        a,b=coeff(c);r,s=P.get(ij,(Fraction(0),Fraction(0)))
        P[ij]=r+a,s+b
    P={ij:(a,b) for ij,(a,b) in P.items() if a or b}
    if not P:raise ValueError('cut polynomial is identically zero over Q(i)')
    M=lcm(*(x.denominator for c in P.values() for x in c))
    Z={ij:(int(M*a),int(M*b)) for ij,(a,b) in P.items()}
    content=gcd(*(abs(x) for c in Z.values() for x in c))
    Z={ij:(a//content,b//content) for ij,(a,b) in Z.items()}
    dx=max(i for i,j in Z);dy=max(j for i,j in Z)
    norm=max(a*a+b*b for a,b in Z.values())
    # If N<=2^(2L) then ln|c|<=L ln2<L.
    # This stricter bit_length check avoids constructing any huge exponent.
    good=dx+dy<=L and norm.bit_length()<=2*L
    return {'patch':patch,'degree_x':dx,'degree_y':dy,'degree_sum':dx+dy,
        'coefficient_denominator_lcm':str(M),'integer_content_removed':str(content),
        'max_squared_norm':str(norm),'max_squared_norm_bits':norm.bit_length(),
        'fits_sufficient_resultant_budget':good,
        'mandatory_point_count':len(mandatory_points()),
        'missed_mandatory_points':missed_points(Z),
        'integer_terms':[[i,j,str(a),str(b)] for (i,j),(a,b) in sorted(Z.items())]}

def selftest():
    # Trial cut (x+1)(x+68)(y+1)(y+68) -- NOT a certified cut.
    f=[68,69,1]
    cut=(0,[([0]*i+[1]*j,[(a*b,1)]) for i,a in enumerate(f) for j,b in enumerate(f)])
    out=normalize(cut)
    assert (out['degree_x'],out['degree_y'],out['max_squared_norm'])==(2,2,str(4761**2))
    assert normalize((0,[([0],[(1,2),(2,3),(1,2)]),([],[(3,4)])]))['integer_terms']==[[0,0,'9','0'],[1,0,'0','8']]
    # Cancellation over Q(i), repeated powers, ignored out-of-range index.
    assert normalize((0,[([],[(1,1),(0,1),(1,1)]),([9],[(5,1)]),([1,1],[(0,1),(1,1)])]))['integer_terms']==[[0,2,'0','1']]
    assert coeff([(4,0),(2,1)])==(0,2)
    try:normalize((0,[([],[(1,1),(0,1),(1,1)])]))
    except ValueError:pass
    else:raise AssertionError('zero polynomial accepted')
    assert out['mandatory_point_count']==66 and len(out['missed_mandatory_points'])==47
    assert any((r['x'],r['y'])==(-2,-2) for r in out['missed_mandatory_points'])
    out['scope']='NEGATIVE CONTROL; explicitly fails required arithmetic inequality at 47 sampled points'
    return out

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--cut-file',type=Path,help='Literal Lean repr or JSON (patch, terms)')
    ap.add_argument('--output',type=Path,default=Path('toric_cut_decode_report.json'))
    a=ap.parse_args()
    if a.cut_file:
        raw=a.cut_file.read_text(encoding='utf-8').strip()
        try:cut=json.loads(raw)
        except json.JSONDecodeError:cut=ast.literal_eval(raw)
        out=normalize(cut)
        out['scope']='Shape and coefficient budget ONLY; requires proof of solver validity and correct geometry'
    else:out=selftest()
    a.output.write_text(json.dumps(out,indent=2,sort_keys=True)+'\n',encoding='utf-8',newline='\n')
    print(json.dumps({k:v for k,v in out.items() if k not in ('integer_terms','missed_mandatory_points')},sort_keys=True))
    print('MISSED_MANDATORY_POINTS',len(out['missed_mandatory_points']))
    if a.cut_file and out['missed_mandatory_points']:
        raise SystemExit('REJECTED: cut fails a necessary arithmetic point test')
