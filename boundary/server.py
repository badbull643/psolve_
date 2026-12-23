"""Run the boundary for one problem in its own process. JSON lines on stdin and stdout.

    python -m boundary.server MISSION.json --budget N [--max-submissions K] [--log LOG.jsonl]

Requests: {"op": "statement"} | {"op": "experiment", "constants": {...}, "max_work": N} | {"op": "submit", "answer": ...} |
{"op": "settles", "terms": [[exponents, c], ...], "sizes": [...]} | {"op": "status"} | {"op": "close"}. Each reply also carries the units charged ("cost") and the total paid.
"""
import argparse
import json
import sys

from .convert import load
from .session import Session


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mission')
    ap.add_argument('--budget', type=int, required=True)
    ap.add_argument('--max-submissions', type=int, default=3)
    ap.add_argument('--log')
    ap.add_argument('--no-experiments', action='store_true', help='strict arm: refuse every experiment')
    ap.add_argument('--max-questions', type=int, default=None, help='settle questions allowed (default: the session default)')
    ap.add_argument('--reference', help='hidden answer as JSON (kept inside the boundary process)')
    a = ap.parse_args()
    s = Session(load(a.mission), budget=a.budget, max_submissions=a.max_submissions,
                reference=json.loads(a.reference) if a.reference is not None else None,
                experiments=not a.no_experiments,
                **({} if a.max_questions is None else dict(max_questions=a.max_questions)))
    for line in sys.stdin:
        req = json.loads(line)
        op = req.get('op')
        before = s.meter.paid
        if op == 'statement':
            reply = dict(statement=s.statement())
        elif op == 'experiment':
            reply = s.experiment(req.get('constants'), req.get('max_work'))
        elif op == 'submit':
            reply = s.submit(req.get('answer'), req.get('certificate'))
        elif op == 'settles':
            reply = s.settles(req.get('terms'), req.get('sizes'))
        elif op == 'explain':
            reply = s.explain(req.get('terms'), req.get('sizes'))
        elif op == 'check':
            reply = s.check(req.get('proof'))
        elif op == 'status':
            reply = s.status()
        elif op == 'close':
            break
        else:
            reply = dict(status='refused', reason='unknown op')
        reply.update(cost=s.meter.paid - before, paid=s.meter.paid)
        sys.stdout.write(json.dumps(reply) + '\n')
        sys.stdout.flush()
    if a.log:
        with open(a.log, 'w') as f:
            for rec in s.log:
                f.write(json.dumps(rec) + '\n')


if __name__ == '__main__':
    main()
