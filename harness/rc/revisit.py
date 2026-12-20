"""Replay the exposed miss from the second draw. Use a private database copy."""
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from rc_worker import Session


def replay(folder):
    tasks = json.loads((folder/'cases.json').read_text())
    item = next(x for _,x in tasks if x['id']=='transfer-window-2')
    with TemporaryDirectory() as tmp:
        db=Path(tmp)/'db'
        path=Path(tmp)/'mission.json'
        shutil.copyfile(folder/'full.db',db)
        path.write_text(json.dumps(item['mission']))
        with Session(db) as worker:
            before=worker.status()
            miss=worker.process(path,100000,reference=item['reference'],mode='full',research=0)
            study=worker.study(500000)
            retry=worker.process(path,100000,reference=item['reference'],mode='frozen',details=True)
            after=worker.status()
            cost=miss['paid']+study['paid']+retry['paid']
            assert cost == after['paid']-before['paid']
            rounds=study['research']['rounds']
            return dict(first=miss['status'],retry=retry['status'],paid=cost,
                        study=study['paid'],solve=retry['paid'],task=miss['task'],
                        method=retry['report']['routes'][0]['evidence'].get('method'),
                        generation=after['inventory']['shape']['generation'],
                        rounds=[{k:r.get(k) for k in ('decision','task','method','work','nominate','adopt')}
                                for r in rounds],
                        sources={r['method']:after['inventory']['shape']['methods'][r['method']]['program']
                                 for r in rounds if r.get('method')})


if __name__=='__main__':
    print(json.dumps(replay(Path(sys.argv[1])),indent=2,sort_keys=True))
