"""Run one engine over all Part A encodings in fresh isolated processes."""
import json, os, shutil, signal, subprocess, sys, tempfile, time
from pathlib import Path
REPO = Path(os.environ.get('PSOLVER_OLD_REPO', '../Psolverproj')).resolve(); HERE = Path(__file__).resolve().parent
engine = sys.argv[1]; budget = float(sys.argv[2]) if len(sys.argv) > 2 else 120
out_dir = HERE / 'runs' / f'{engine}_{int(budget)}'; out_dir.mkdir(parents=True, exist_ok=True)
for i in range(1, 17):
    pid = f'A{i:02d}'
    if (out_dir / f'{pid}.json').exists():
        continue
    with tempfile.TemporaryDirectory(prefix=f'{engine}-{pid}-') as td:
        td = Path(td)
        if engine == 'v114':
            shutil.copytree(REPO / 'versions/V114/psolve', td / 'psolve', ignore=shutil.ignore_patterns('__pycache__'))
            shutil.copy2(HERE / f'enc_v114/{pid}.py', td / f'{pid}.py')
            cmd = [sys.executable, '-m', 'psolve.run', f'{pid}.py', '--budget', str(budget), '--out', 'answer.json']
        else:
            V = REPO / 'v188_development'
            shutil.copytree(V / 'psolve', td / 'psolve', ignore=shutil.ignore_patterns('__pycache__'))
            shutil.copy2(HERE / f'enc_v188/{pid}.json', td / 'problem.json')
            shutil.copy2(V / 'control/v187_templates.json', td / 'templates.json')
            shutil.copy2(V / 'library.json', td / 'library.json')
            cmd = [sys.executable, '-m', 'psolve.synthesis_engine', 'problem.json', '--catalogue', 'templates.json',
                   '--library', 'library.json', '--seconds', str(budget), '--cap', '300000', '--out', 'answer.json']
        env = dict(os.environ, PYTHONPATH=str(td), PYTHONDONTWRITEBYTECODE='1', PYTHONHASHSEED='0')
        start = time.monotonic(); killed = False
        with open(out_dir / f'{pid}.stdout', 'w') as so, open(out_dir / f'{pid}.stderr', 'w') as se:
            p = subprocess.Popen(cmd, cwd=td, env=env, stdout=so, stderr=se, start_new_session=True)
            try:
                p.wait(timeout=budget * 1.25 + 30)
            except subprocess.TimeoutExpired:
                killed = True; os.killpg(p.pid, signal.SIGKILL); p.wait()
        wall = time.monotonic() - start
        ans = json.loads((td / 'answer.json').read_text()) if (td / 'answer.json').exists() else None
        rec = dict(problem=pid, engine=engine, budget=budget, wall=round(wall, 2), exit=p.returncode, killed=killed, result=ans)
        (out_dir / f'{pid}.json').write_text(json.dumps(rec, indent=1, default=str))
        short = {k: ans.get(k) for k in ('answer', 'strength', 'status', 'chosen', 'how')} if isinstance(ans, dict) else None
        print(pid, round(wall, 1), p.returncode, short, flush=True)
