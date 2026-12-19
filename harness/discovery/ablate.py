"""Post-hoc control. Replay the return grid with the first learned rule only."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import campaign as C
from return_trial import question, reference


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    out = parser.parse_args().out
    out.mkdir(parents=True, exist_ok=False)
    book = C.mp.memory()
    label, m, _ = next(C.questions('fixed'))
    path = out/(label+'.json')
    C.dump(path, m)
    practice = C.predict((label, path, 'carried', book))
    C.mp.learn(book, practice[2])
    if len(book['operations']) != 1:
        raise ValueError('expected one acquired program')
    C.mp.save(out/'memory.json', book)
    jobs = []
    for n in range(12, 37, 2):
        path = out/(str(n)+'.json')
        C.dump(path, question(n))
        jobs.append((str(n), path, 'carried', book))
    with ProcessPoolExecutor(4) as pool:
        results = list(pool.map(C.predict, jobs))
    C.dump(out/'predictions.json', [practice]+results)
    for k, _, r in results:
        t = r['routes'][0]
        print(k, 'prediction', C.first(r), 'reference', reference(int(k)),
              'route work', t['paid'], 'candidates', [e['tested'] for e in t['evidence']['operations']])


if __name__ == '__main__':
    main()
