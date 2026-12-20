"""Check compatibility with the earlier trained meta worker and all 80 prior tasks."""
from pathlib import Path
import sys
import argparse
from run import arm, TEST, ROOT, load, dump, digest
sys.path.insert(0,str(ROOT))
import open_worker
import v1


def main():
    p = argparse.ArgumentParser()
    for name in ('meta','practice','control','cases','out'):
        p.add_argument('--'+name,type=Path,required=True)
    a = p.parse_args()
    folder = a.out.resolve()
    folder.mkdir()
    snap = folder/'snapshot'
    snap.mkdir()
    for base in ('learn','control'):
        (snap/base).mkdir()
    import shutil
    shutil.copyfile(a.meta/'learn/db',snap/'control/db')
    shutil.copyfile(a.meta/'learn/db',snap/'learn/db')
    with open_worker.Session(snap/'learn/db') as mixed:
        revision,state,_ = mixed.read()
        state['open'] = load(a.practice/'learn/state.json')['inventory']['open']
        with mixed.db:
            mixed.db.execute("UPDATE versions SET payload=?, digest=? WHERE slot='live'",v1.encode(state))
        mixed.read()
    dump(snap/'seal.json',dict(databases={k:digest(snap/k/'db') for k in ('control','learn')}))
    jobs = load(a.cases)
    dump(folder/'inputs.json',jobs)
    stats = dict(arm((label,False,folder,a.control.resolve(),snap,jobs,1000000))
                 for label in ('control','learn'))
    dump(folder/'summary.json',stats)
    print(stats)


if __name__=='__main__':
    main()
