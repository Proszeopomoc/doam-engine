import json,math,sys,collections
from pathlib import Path
from sympy import factorint,isprime
sys.set_int_max_str_digits(0)
P=Path('exceptional_primes')
# Import arithmetic only; do not replay archived positive calculations.
src=Path('prime_harmonic_contact_gcd.py').read_text()
exec(compile(src[:src.index("out={'scope'")],'harmonic_defs','exec'))
data=json.loads((P/'prime_harmonic_lattice.json').read_text())
out={'scope':'Ordinary-prime control for harmonic inverse reconstruction, using same full lattice basis. No new phase searches. Basis computed from known p; inverse uniqueness is not exceptionality.','rows':[]}
for row in data['rows']:
    if row['target']:continue
    p=row['p'];k=row['full'];a,b=lattice(k['u'],k['v'],k['d']);D=abs(a[0]*b[1]-a[1]*b[0])
    I,II=relation(*a),relation(*b);assert I and II and I%p==II%p==0
    L=summary(math.gcd(I,II))
    cand=[q for q in L['prime_factors'] if (q+1)%D==0]
    out['rows'].append(dict(p=p,basis=[a,b],D=D,candidates=cand,complete=not L['unfactored']))
out['unique']=sum(r['candidates']==[r['p']] and r['complete'] for r in out['rows'])
out['complete']=sum(r['complete'] for r in out['rows'])
out['exceptions']=[r for r in out['rows'] if r['candidates']!=[r['p']] or not r['complete']]
(P/'harmonic_inverse_control.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print('CONTROL',len(out['rows']),'unique',out['unique'],'complete',out['complete'],'exceptions',out['exceptions'],flush=True)
