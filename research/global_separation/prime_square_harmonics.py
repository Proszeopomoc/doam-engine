import json,math
from pathlib import Path
import numpy as np
P=Path('exceptional_primes')
d=json.loads((P/'final_population_140123.json').read_text())
ps=np.array(sorted({r['p'] for r in d['population']}),dtype=np.int64)
gaps=np.diff(ps)
# Complete selected archive only; newer targeted hits do not establish consecutive gaps.
assert len(ps)==42 and np.all(gaps%4==0)
n=29;t=np.arange(len(gaps),dtype=float);train=gaps[:n];actual=gaps[n:]
freq=np.fft.rfftfreq(n)[1:]
amp=np.abs(np.fft.rfft(train-train.mean()))[1:]
rank=np.argsort(-amp)
def triangle(x):return 2/np.pi*np.arcsin(np.sin(x))
def design(fs,kind):
    cols=[np.ones(len(t))]
    for f in fs:
        z=2*np.pi*f*t
        if kind=='circle':cols.extend([np.sin(z),np.cos(z)])
        else:cols.extend([triangle(z),triangle(z+np.pi/2)])
    return np.column_stack(cols)
def assess(pred):
    pred=np.maximum(4,4*np.rint(pred/4)).astype(int)
    return dict(mae=float(np.mean(np.abs(pred-actual))),rmse=float(np.sqrt(np.mean((pred-actual)**2))),exact=int(np.sum(pred==actual)),predicted_gaps=pred.tolist())
results={'mean':assess(np.repeat(train.mean(),len(actual))),'median':assess(np.repeat(np.median(train),len(actual)))}
for k in [1,2,3,5,8,14]:
    for kind in ['circle','square']:
        M=design(freq[rank[:k]],kind)
        c=np.linalg.lstsq(M[:n],train,rcond=None)[0]
        results[f'{kind}_{k}']=assess(M[n:]@c)
        results[f'{kind}_{k}']['train_mae']=float(np.mean(np.abs(M[:n]@c-train)))
# Invertible radial square mapping on real unit circle, using actual recurrence phases.
thetaA=math.atan2(1,8);thetaB=math.atan2(7,-4);phi=math.atan2(1,4)
err=0.;square_err=0.
for j in range(1024):
    n0=4+48*j
    a=np.array([math.cos(n0*thetaA),math.sin(n0*thetaA)])
    b=np.array([math.cos(n0*thetaB+phi),math.sin(n0*thetaB+phi)])
    qa=a/np.max(np.abs(a));qb=b/np.max(np.abs(b))
    square_err=max(square_err,abs(np.max(np.abs(qa))-1),abs(np.max(np.abs(qb))-1))
    recovered=68*qa[0]/np.linalg.norm(qa)+2*math.sqrt(17)*qb[0]/np.linalg.norm(qb)
    err=max(err,abs(recovered-(68*a[0]+2*math.sqrt(17)*b[0])))
out=dict(scope='Specific New Hard recurrence only. Real square radial chart exactly invertible analytically; numerical roundtrip on 1024 j. Gap Fourier and triangle-wave regression on archived selected primes only, first29 gaps train last12 test, no ML, no new prime scan. Archive gaps not asserted complete outside frozen scope. Frequencies picked from training FFT, exploratory, not prime generator.',prime_count=len(ps),primes=ps.tolist(),train_gaps=train.tolist(),test_gaps=actual.tolist(),dominant_periods=(1/freq[rank[:5]]).tolist(),square_roundtrip_max_abs_error=err,square_boundary_max_abs_error=square_err,results=results)
(P/'prime_square_harmonics.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print('PERIODS',out['dominant_periods'],'ROUNDTRIP',err,'BOUNDARY',square_err)
for k,v in results.items():print(k,round(v['mae'],2),round(v['rmse'],2),v['exact'],round(v.get('train_mae',0),2))
