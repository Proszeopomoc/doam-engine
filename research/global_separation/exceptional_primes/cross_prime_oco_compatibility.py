"""Exact cross-prime CRT compatibility, only archived known square contacts."""
import json
from pathlib import Path
from math import gcd,prod
from functools import lru_cache
d=json.loads(Path("single_contact_exact_depth.json").read_text(encoding="utf-8-sig"))
pop=json.loads(Path("final_population_140123.json").read_text(encoding="utf-8-sig"))
ps={x["p"] for x in pop["population"]}|{140443}
rows=[x for x in d["rows"] if x["p"] in ps]
assert len(rows)==45 and len(ps)==43 and {x["p"] for x in rows}==ps
assert all(x["e"]==2 and x["j"]%x["p"]**2==0 and x["j"]%x["p"]**3!=0 for x in rows)
N=len(rows); adj=[0]*N;edges=[]
for i,a in enumerate(rows):
    for k in range(i+1,N):
        b=rows[k];g=gcd(a["modulus"],b["modulus"])
        if (a["j"]-b["j"])%g:
            adj[i]|=1<<k;adj[k]|=1<<i
            edges.append(dict(i=i,k=k,gcd=g,residues=[a["j"]%g,b["j"]%g]))
def vertices(mask):
    while mask:
        b=mask&-mask;yield b.bit_length()-1;mask^=b
def components(mask):
    while mask:
        bit=mask&-mask;c=0;front=bit
        while front:
            c|=front;new=0
            for i in vertices(front):new|=adj[i]
            front=new&mask&~c
        yield c;mask&=~c
@lru_cache(None)
def optimize(mask,weighted):
    if not mask:return (1 if weighted else 0,0)
    cc=list(components(mask))
    if len(cc)>1:
        out=[optimize(c,weighted) for c in cc]
        return (prod(v for v,_ in out) if weighted else sum(v for v,_ in out),sum(m for _,m in out))
    v=max(vertices(mask),key=lambda i:(adj[i]&mask).bit_count())
    b=1<<v
    x,m=optimize(mask&~b&~adj[v],weighted)
    x=x*rows[v]["p"]**2 if weighted else x+1
    y,n=optimize(mask&~b,weighted)
    return (x,m|b) if x>=y else (y,n)
full=(1<<N)-1
count,cm=optimize(full,False)
weight,wm=optimize(full,True)
def witness(mask):
    inds=list(vertices(mask))
    assert all(not(adj[i]&mask) for i in inds)
    # Construct a simultaneous residue by generalized CRT.
    a,m=0,1
    for i in inds:
        b,n=rows[i]["j"],rows[i]["modulus"];g=gcd(m,n)
        assert (b-a)%g==0
        t=((b-a)//g*pow(m//g,-1,n//g))%(n//g) if n//g>1 else 0
        a+=m*t;m*=n//g;a%=m
    assert all(a%rows[i]["modulus"]==rows[i]["j"]%rows[i]["modulus"] for i in inds)
    return dict(indices=inds,primes=[rows[i]["p"] for i in inds],crt_residue=str(a),crt_modulus=str(m))
out=dict(scope="45 archived selected classes on 43 primes; exact pairwise CRT only, no global bound on other factors or higher valuations",source_commit="96b73a884ff4c24efa1d4f214ac57ac93aa3bef5",rows=rows,edges=edges,max_simultaneous=count,cardinality_witness=witness(cm),max_square_product=str(weight),max_square_product_bits=weight.bit_length(),product_witness=witness(wm),naive_square_product_bits=prod(p*p for p in ps).bit_length(),cache=str(optimize.cache_info()))
assert count==23 and len(edges)==102
Path("cross_prime_oco_compatibility.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
print(json.dumps({k:v for k,v in out.items() if k not in ("rows","edges","cardinality_witness","product_witness","max_square_product")},indent=2))

