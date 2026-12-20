"""After scoring only. Replay previously exposed tasks with identical inherited state."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import shutil
import sys

from run import ROOT, load, dump, digest, arm
sys.path.insert(0,str(ROOT))
import meta_worker
import v1


def paired(folder, control, practice, prior, cap):
    folder.mkdir()
    source = folder/'snapshots'
    source.mkdir()
    jobs = load(prior/'test.json')
    databases = {}
    for name in ('learn','control'):
        (source/name).mkdir()
        db = source/name/'db'
        shutil.copyfile(prior/'live/worker.db',db)
        with meta_worker.Session(db) as session:
            _,state,key = session.read()
            assert key==load(prior/'live/train.state.json')['digest']
            if name=='learn':
                # Append only the new namespace, leaving prior knowledge identical.
                state['meta'] = load(practice/'learn/state.json')['inventory']['meta']
                with session.db:
                    session.db.execute("UPDATE versions SET payload=?,digest=? WHERE slot='live'",
                                       v1.encode(state))
        databases[name]=digest(db)
    dump(source/'seal.json',dict(databases=databases))
    with ProcessPoolExecutor(2) as pool:
        result = dict(pool.map(arm,[(k,False,folder,control,source,jobs,cap) for k in databases]))
    dump(folder/'summary.json',result)
    print(prior.name,result,flush=True)


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('practice','control','prior','out'):
        p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--cap',type=int,required=True)
    a = p.parse_args()
    paired(a.out.resolve(),a.control.resolve(),a.practice,a.prior,a.cap)
