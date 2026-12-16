import json
from sympy import Matrix,linsolve
from pathlib import Path
p=[263,3659,5387,15467,19463,33547,34843,37507,38707,40127];out=[]
for r in range(1,6):
 A=Matrix([[p[i-j-1] for j in range(r)] for i in range(r,len(p))]);b=Matrix(p[r:]);s=linsolve((A,b));out.append(dict(order=r,rank=A.rank(),augmented_rank=A.row_join(b).rank(),solutions=str(s)));print(out[-1])
Path('initial_exact_tests.json').write_text(json.dumps(dict(prefix=p,tests=out),indent=2)+'\n')
