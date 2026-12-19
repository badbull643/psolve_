"""Count which source files and functions actually execute in the full CP103 engine on the CP88 demo + Part B tasks."""
import sys, json, collections, os
HERE = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath('.')
sys.path.insert(0, root)
calls = collections.Counter(); funcs = collections.Counter()
def prof(frame, event, arg):
    if event == 'call':
        f = frame.f_code.co_filename
        if f.startswith(root):
            rel = os.path.relpath(f, root); calls[rel] += 1; funcs[(rel, frame.f_code.co_name)] += 1
import full_engine
loaded = sorted(os.path.relpath(m.__file__, root) for m in list(sys.modules.values())
                if getattr(m, '__file__', None) and m.__file__.startswith(root))
demo = json.load(open(os.path.join(os.environ.get('PSOLVER_OLD_REPO','../Psolverproj'),'CP88/demo.json')))
partb = json.load(open(os.path.join(HERE,'partb_requests.json')))
e = full_engine.FullEngine(horizon=len(demo) + len(partb))
sys.setprofile(prof)
for rows in [demo] + [partb[i:i+12] for i in range(0, len(partb), 12)]:
    list(e.batch(rows))
sys.setprofile(None)
allpy = sorted(os.path.relpath(os.path.join(d, f), root) for d, _, fs in os.walk(root) for f in fs if f.endswith('.py'))
out = dict(loaded=loaded, calls=dict(calls), never_loaded=[p for p in allpy if p not in loaded],
           loaded_not_called=[p for p in loaded if p not in calls],
           top_funcs=[[a, b, n] for (a, b), n in funcs.most_common(60)],
           funcs_by_file={f: sorted({b for (a, b) in funcs if a == f}) for f in calls})
json.dump(out, open(os.path.join(HERE,'runs/trace_cp103.json'), 'w'), indent=1)
print('loaded', len(loaded), 'called', len(calls), 'never loaded', len(out['never_loaded']))
for f, n in sorted(calls.items(), key=lambda x: -x[1]): print(f'{n:>10}  {f}')
print('LOADED BUT NEVER CALLED:', out['loaded_not_called'])
print('NEVER LOADED:', out['never_loaded'])
