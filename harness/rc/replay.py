"""Regression replay of previously exposed problems only."""
import json
from hashlib import sha256
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT),str(ROOT/'harness/openlab')]
from rc_worker import Session
import confirm
import draw

step=ROOT/'harness/step1'
examples=[dict(id=k,mission=json.loads((step/'enc_v188'/(k+'.json')).read_text()),reference=v)
          for k,v in json.loads((step/'answers.json').read_text()).items()]
draw.FAMILIES=(confirm.intervals,confirm.ripple,confirm.packages,confirm.divisors,
               confirm.saturation,confirm.middle)
cases, skipped=draw.build(3831914955662643555,[])
payload=(json.dumps(cases,sort_keys=True,indent=2)+'\n').encode()
assert not skipped
assert sha256(payload).hexdigest()=='375d1de61592b3ffe81d79f1bbcf3cbfea4f43b2e2d1d5a58eb57fa0f151b9e6'
result={}
with TemporaryDirectory() as tmp:
    path=Path(tmp)/'statement.json'
    with Session(Path(tmp)/'replay.db') as s:
        before=s.status()['digest']
        for row in examples+cases:
            path.write_text(json.dumps(row['mission']))
            r=s.process(path,1000000,reference=row['reference'],mode='frozen',details=True)
            assert r['solve']==sum(r['report']['ledger'].values())<=1000000
            assert r['boundary']['submissions']<=1
            if r['status']=='solved':
                assert r['answer']==row['reference'] and type(r['answer']) is type(row['reference'])
            result[row['id']]=[r['status'],r['route'],r['paid']]
        assert s.status()['digest']==before
print(json.dumps(result,indent=2,sort_keys=True))
