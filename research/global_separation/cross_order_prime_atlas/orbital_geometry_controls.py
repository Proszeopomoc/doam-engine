import json,math
from pathlib import Path
D=json.load(open('quadratic_controls.json')); rows=[]
for r in D:
 a,b=r['a'],r['b']
 if a==b:continue
 g=math.gcd(a,b);a//=g;b//=g
 rows.append(dict(a=a,b=b,angle=2*math.atan2(b,a),events=r['events']))
unique={ (r['a'],r['b']):r for r in rows};rows=list(unique.values());Path('orbital_geometry_controls.json').write_text(json.dumps(rows,indent=2)+'\n')
s=['<svg xmlns="http://www.w3.org/2000/svg" width="650" height="650"><rect width="650" height="650" fill="white"/><circle cx="325" cy="325" r="250" fill="none" stroke="black"/><path d="M75 325H575 M325 75V575" stroke="gray"/>']
for r in rows:
 x=325+250*math.cos(r['angle']);y=325-250*math.sin(r['angle']);s.append(f'<circle cx="{x}" cy="{y}" r="5" fill="teal"/><text x="{x+8}" y="{y}" font-size="10">{r["a"]}:{r["b"]}</text>')
s.append('</svg>');Path('orbital_geometry_controls.svg').write_text(''.join(s));print('Nondegenerate distinct normalized bases',len(rows),'events',sum(len(r['events']) for r in rows))
