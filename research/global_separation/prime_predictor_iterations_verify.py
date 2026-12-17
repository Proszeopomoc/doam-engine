import json,math
from pathlib import Path
from sympy import factorint
from angular_fermat import normone_base,power,mul,CA,CB,check_prime,GATES
from local_global_obstruction import hard_mod
P=Path('exceptional_primes')
r=json.loads((P/'prime_predictor_iterations.json').read_text())
s=json.loads(Path(r'D:\DOAM_ENGINE\research\global_separation\witt_long_checkpoint.json').read_text())
caps={int(k):v for k,v in s['caps'].items()}
live={int(k):v for k,v in s['live'].items()}
small=json.loads(Path('teich_joint_phase_results.json').read_text())
st={(v['p'],v['k']):v['classes'] for v in small['surviving_tables']}
out=[]
for row in r['verification']:
    if not row['degree']:continue
    p=row['p'];ref=check_prime(p)
    assert sorted((c['j'],c['modulus'],c['e']) for c in row['phases'])==sorted((c['class'],c['modulus'],c['e']) for c in ref['classes'] if c['e']>=2)
    for c in row['phases']:
        j,L=c['j'],c['modulus'];T=L//p**(c['e']+1);reasons=[]
        assert hard_mod(4+48*j,p**3)==0 and j%p**2==0 and j%p**3!=0
        for q,k in factorint(math.gcd(j,T)).items():
            if q>s['last_prime']:reasons.append(['outside_checkpoint',int(q),int(k)]);continue
            if k>caps[q]:reasons.append(['cap',int(q),int(k)]);continue
            if q<=997 and q not in (2,5,13) and not any((j-x)%math.gcd(L,M)==0 for x,M,_ in st[q,k]):reasons.append(['small_phase',int(q),int(k)])
            if q>997 and not any(d['e']>=k and (j-d['class'])%math.gcd(L,d['modulus'])==0 for d in live.get(q,[])):reasons.append(['large_phase',int(q),int(k)])
        m=p**3;ex=(j%T)*p**4;x,y=[power(normone_base(z,m),ex,m) for z in [(8,1),(-4,7)]]
        a=mul(CA,x,m)[0]*pow(2,-1,m)%m;b=mul(CB,y,m)[0]*pow(2,-1,m)%m
        tau=lambda z:pow(z%p,p*p,m)
        ds=[((a-tau(a))%m)//p%p,((b-tau(b))%m)//p%p,((tau(a)+tau(b)-tau(a+b))%m)//p%p]
        assert sum(ds)%p==0
        out.append(dict(p=p,T=T,j=j,e=c['e'],gates_compatible=c['gates_compatible'],joint_compatible=c['gates_compatible'] and not reasons,joint_rejections=reasons,digits=ds,carry=sum(ds)//p,independent_reference=True))
        print(out[-1],flush=True)
r['joint_checkpoint']=s['last_prime'];r['independent_validation']=out
(P/'prime_predictor_iterations.json').write_text(json.dumps(r,indent=2)+'\n',encoding='utf8')
