"""Strict upstream theorem and runtime configuration audit.
An accepted cut still needs the actual Problem.Encoded proof.
"""
from pathlib import Path
import re,sys
def audit(s):
    allowed={'propext','Classical.choice','Quot.sound'}
    expected={'DOAMToricVojtaProbe.config_checked',
              'OAI.NumberTheory.EffectiveVojta.algorithms_correct',
              'OAI.NumberTheory.EffectiveVojta.prescribed_correct'}
    reports={}
    for name,axs in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s):
        if name in expected:
            assert name not in reports, name
            reports[name]={x.strip() for x in axs.split(',') if x.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms",s):
        if name in expected:
            assert name not in reports,name
            reports[name]=set()
    assert reports.keys()==expected,(expected,reports.keys())
    for name,axs in reports.items():
        assert axs<=allowed,(name,axs-allowed)
    print('EXPLICIT VOJTA CONFIG AND UPSTREAM AUDIT: 3 / 3 PASS')
if __name__=='__main__':
    if len(sys.argv)==2 and sys.argv[1]=='--self-test':
        names=['DOAMToricVojtaProbe.config_checked','OAI.NumberTheory.EffectiveVojta.algorithms_correct','OAI.NumberTheory.EffectiveVojta.prescribed_correct']
        valid='\n'.join(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names)
        audit(valid)
        for invalid in [valid.replace('Quot.sound','sorryAx'),valid.splitlines()[0],valid+'\n'+valid]:
            try:audit(invalid)
            except AssertionError:pass
            else:raise AssertionError('bad audit accepted')
        print('AUDIT SCRIPT SELF-TEST PASS; not an actual theorem audit')
    else:audit(Path(sys.argv[1]).read_text(encoding='utf-8'))
