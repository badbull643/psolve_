"""What the engine uses to reach the boundary. It holds no evaluator and no answer: it only forwards requests
to a boundary.server process and, if given the engine's meter, mirrors each charge onto it."""
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class Boundary:
    def __init__(self, mission_path, budget, max_submissions=3, log=None, meter=None, reference=None,
                 experiments=True, max_questions=None):
        # reference is passed straight to the server process; the client never stores it
        cmd = [sys.executable, '-m', 'boundary.server', str(mission_path), '--budget', str(budget),
               '--max-submissions', str(max_submissions)] + (['--log', str(log)] if log else []) \
            + (['--reference', json.dumps(reference)] if reference is not None else []) \
            + ([] if experiments else ['--no-experiments']) \
            + ([] if max_questions is None else ['--max-questions', str(max_questions)])
        env = dict(os.environ, PYTHONPATH=str(ROOT))
        self._p = subprocess.Popen(cmd, cwd=ROOT, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        self._meter = meter

    def _ask(self, **req):
        self._p.stdin.write(json.dumps(req) + '\n')
        self._p.stdin.flush()
        reply = json.loads(self._p.stdout.readline())
        if self._meter is not None and reply.get('cost'):
            self._meter.pay('boundary/' + req['op'], reply['cost'])
        return reply

    def statement(self):
        return self._ask(op='statement')['statement']

    def experiment(self, constants, max_work=None):
        return self._ask(op='experiment', constants=constants, max_work=max_work)

    def submit(self, answer, certificate=None):
        if certificate is None:
            return self._ask(op='submit', answer=answer)
        return self._ask(op='submit', answer=answer, certificate=certificate)

    def settles(self, p, sizes):
        """Ask whether p (exponent tuple -> int) is nonnegative on a cell. None when the boundary refuses."""
        reply = self._ask(op='settles', terms=[[list(e), c] for e, c in p.items()], sizes=list(sizes))
        return reply['yes'] if reply.get('status') == 'answered' else None

    def explain(self, p, sizes):
        """The boundary's reason for settling p on a cell: None, 'termwise', 'squares' or ('amgm', allocations);
        'refused' when it has no questions left."""
        reply = self._ask(op='explain', terms=[[list(e), c] for e, c in p.items()], sizes=list(sizes))
        if reply.get('status') != 'answered':
            return 'refused'
        if reply.get('why') == 'amgm':
            return ('amgm', reply['allocations'])
        return reply.get('why')

    def check(self, proof):
        """Check a steps/v1 proof without submitting. The reply: ok and value, or the failing step, why, a witness."""
        return self._ask(op='check', proof=proof)

    def status(self):
        return self._ask(op='status')

    def close(self):
        if self._p.poll() is None:
            self._p.stdin.write(json.dumps(dict(op='close')) + '\n')
            self._p.stdin.flush()
            self._p.wait(30)
        for f in (self._p.stdin, self._p.stdout):
            if f and not f.closed:
                f.close()

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()
