import json,math
from fractions import Fraction as F
from pathlib import Path
import hashlib
src=Path(__file__).with_name('final_population_140123.json')
a=json.loads(src.read_text())['population']
out=[]
for t in a:
 p=t['p']; b=t['digits'] if t['carry']==1 else [p-v for v in t['digits']]
 assert sum(b)==p
 X=3*b[0]-p; Y=b[2]-b[1]; L=X*X+3*Y*Y
 # cos(3theta)^2, exact rational, and sign
 C=X*(X*X-9*Y*Y)
 assert L>0 and C*C<=L**3
 assert L**3-C*C==27*Y*Y*(X*X-Y*Y)**2
 out.append(dict(p=p,j=t['j'],folded=b,r2=str(F(L,9*p*p)),theta=math.atan2(math.sqrt(3)*Y,X),cos3=C/L**1.5,cos3_squared=str(F(C*C,L**3)),cos3_sign=(C>0)-(C<0)))
print(len(out),len(set(t['p'] for t in out)))
print('triple', [t for t in out if t['p']==101603])
print('nearest 1',sorted(out,key=lambda t:1-t['cos3'])[:3])
print('range',min(t['cos3'] for t in out),max(t['cos3'] for t in out))
print('exact cos3=1',sum(t['cos3_squared']=='1' and t['cos3_sign']==1 for t in out))
Path(__file__).with_name('oco_trig_archive_report.json').write_text(json.dumps(dict(source_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),rows=out),indent=2)+'\n',encoding='utf8',newline='\n')
