import json,math
from pathlib import Path
rows=json.loads(Path('phase_prefix.json').read_text())
def pair(t,a,b,p):
 vals=[a,b]
 for i in range(244):
  vals.append((t*vals[-1]-65*vals[-2])%p)
 return vals[4],vals[244]
for r in rows:
 p=r["p"]
 a,c=pair(16,68,544,p)
 b,e=pair(-8,8,-46,p)
 j=pair(16,2,16,p)
 def trace(t):
  a,b=2,t
  for i in range(239):a,b=b,(t*b-65*a)%p
  return b
 s,t,u=trace(16),trace(-8),pow(65,240,p)
 hits=[]
 for k in range(r["d"]):
  if (4+a+b)%p==0 and math.gcd(k,r["d"])==1:hits.append((4+240*k)%(p-1))
  a,c=c,(s*c-u*a)%p
  b,e=e,(t*e-u*b)%p
 assert hits==r["hits"]
print(len(rows),rows[-1]["p"],944348%107,257156%107)
