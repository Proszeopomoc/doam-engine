import json,collections,time
from pathlib import Path
from math import gcd,lcm,prod
from angular_fermat import normone_base,power,mul,CA,CB
from polynomial_spectral_test import order
from sympy import symbols,expand,factor_list,primerange
D=Path('exceptional_primes');a=json.load(open(D/'polynomial_population_audit.json'));h=json.load(open(D/'polynomial_holdout_results.json'));rows=a['rows']+a['controls']+h['rows'];assert len({r['p'] for r in rows})==182
out=[];start=time.perf_counter();controls=[('new',(68,8,-2)),('former_same_phase',(8,4,0)),('new_real_only',(68,8,0)),('new_imaginary_sign',(68,8,2))]
for r in rows:
 p,S,G=r['p'],r['S'],r['G'];m=p*p;R=pow(65,24,p);assert order((R,0),p,p-1)==G and gcd(S,G)==1 and G%2==1
 assert ((p+1)//gcd(p+1,24))%S==0 and ((p-1)//gcd(p-1,24))%G==0
 # D = orbital correction at n=4+48j divided by 4 and radial factor.
 X,Y=[power(normone_base(z,m),p*p,m) for z in [(8,1),(-4,7)]];a0,b0=[power(z,4,m) for z in [(8,1),(-4,7)]];x,y=a0,b0;iv=pow(4,-1,m);counts={name:dict(W=0,K=0,H=0,legendre=0,W_nonresidue=0,phases=[]) for name,c in controls}
 for k in range(S):
  for name,(aa,bb,cc) in controls:
   v=(aa*x[0]+bb*y[0]+cc*y[1])*iv%m;w=pow(v,p,m)==v;leg=pow(v%p,(p-1)//2,p)==p-1;K=pow(v%p,G,p)==p-1
   assert not K or leg
   if G==(p-1)//2:assert K==leg
   q=counts[name];q['W']+=w;q['K']+=K;q['legendre']+=leg;q['W_nonresidue']+=w and leg;q['H']+=w and K
   if w and K:q['phases'].append(k)
  x=mul(x,X,m);y=mul(y,Y,m)
 assert x==a0 and y==b0 and counts['new']['H']==r['gcd_degree'] and counts['new']['W']==r['W_roots'] and counts['new']['K']==r['K_roots']
 out.append(dict(p=p,S=S,G=G,scale_index=(p-1)//G,angular_orders=r['orders'],counts=counts))
 if len(out)%32==0:print('PROGRESS',len(out),flush=True)
print('CONTROL_TOTALS',[(name,sum(r['counts'][name]['H'] for r in out),dict(collections.Counter(r['counts'][name]['H'] for r in out))) for name,c in controls]);print('MAXIMAL_SCALE',sum(r['scale_index']==2 for r in out));print('NEW_FILTER',sum(r['counts']['new']['W'] for r in out),sum(r['counts']['new']['W_nonresidue'] for r in out),sum(r['counts']['new']['H'] for r in out));print('DEGREE_BY_INDEX',dict(collections.Counter((r['scale_index'],r['counts']['new']['H']) for r in out)));print('MISMATCH_FORMER',sum(r['counts']['new']['H']!=r['counts']['former_same_phase']['H'] for r in out));print('EXAMPLES',[(r['p'],{k:v['H'] for k,v in r['counts'].items()}) for r in out if r['p'] in (263,101603,111667,140443,141539)]);print('TIME',time.perf_counter()-start)
M=prod(r['p']**2 for r in out);print('INDISTINGUISHABLE_M_BITS',M.bit_length());(D/'coefficient_scale_controls.json').write_text(json.dumps(dict(rows=out,control_coefficients=controls,finite_alias_modulus_bits=M.bit_length(),scope='182 previously tested inert primes, selected sample not representative. All controls use n=4+48j, not Former Hard natural zero gate. Raw e>=2 only. No new interval scan.'),indent=2)+'\n',encoding='utf8',newline='\n')
