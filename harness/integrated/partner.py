"""Optional plain-language paired trial for a locally installed model.

Each arm receives the same wall deadline. Hidden integer grades are read
only by the harness. Only the literal encoding goes into the solver process.
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import time

from run import BUDGET, P, entry, write


class Ungraded:
    """The model can supply a bad encoding. Never grade it against the original."""
    def __init__(self, mission):
        self.mission = mission

    def statement(self):
        return self.mission

    def status(self):
        return {'paid': 0}

    def submit(self, answer):
        return {'status': 'undecided'}


def candidate(mission, state):
    from psolve import mission as parser
    if mission.get('kind') != 'evaluate' or not isinstance(mission.get('term'), str):
        raise ValueError('literal evaluation query required')
    parser.normalize(mission)
    r = entry.solve(Ungraded(mission), BUDGET, state=state, arm='strict')
    guesses = [dict(answer=t['answer'], evidence=t['kind'], method=t['name'])
               for t in r['routes'] if t.get('status') == 'candidate']
    return dict(candidates=guesses, work=r['paid'], reason=r.get('reason'))


ENCODE = """Translate the problem literally into one JSON object. Do not solve it.
Use {"schema":"psolver-v185","kind":"evaluate","parameters":{"n":5},
"term":"count(x, integers(1,n), x % 2 == 1)"} as a syntax example.
Put stated constants in parameters. Inclusive integers(lo,hi) allows None as upper bound.
Domains include subsets(D), permutations(D), sequences(D,n) with zero-based indexing.
Use count(x,D,condition), total(x,D,expression), minimum(x,D,expression,condition),
maximum(x,D,expression,condition), exists(x,D,condition), forall(x,D,condition),
member(x,S), card(S), arithmetic, and, or, not. No simplifications or hints.
Respond with just JSON. Problem follows.
"""
ANSWER = 'Solve this problem. Return only JSON of the form {"answer":integer}.\n'


def call(command, prompt, deadline):
    left = deadline - time.monotonic()
    if left <= 0:
        raise TimeoutError
    raw = subprocess.run(command, input=prompt, text=True, capture_output=True,
                         check=True, timeout=left).stdout.strip()
    return json.loads(raw)


def arm(question, model, seconds, solver=None):
    start = time.monotonic()
    deadline = start + seconds
    result = {}
    try:
        prompt = ANSWER + question
        if solver:
            encoded = call(model, ENCODE + question, deadline)
            result['encoding'] = encoded
            evidence = call(solver, json.dumps(encoded), deadline)
            result['evidence'] = evidence
            prompt += ('\nReview this ungraded proposed encoding and solver output. Check that the encoding '
                       'matches the question before relying on a candidate.\n' + json.dumps(result))
        reply = call(model, prompt, deadline)
        if type(reply.get('answer')) is not int:
            raise ValueError('expected an integer answer')
        result['answer'] = reply['answer']
    except (subprocess.SubprocessError, OSError, TimeoutError, ValueError, AttributeError) as exc:
        result['failure'] = type(exc).__name__
    result['seconds'] = round(time.monotonic() - start, 3)
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--state', type=Path, required=True)
    ap.add_argument('--worker', action='store_true', help=argparse.SUPPRESS)
    ap.add_argument('--model', help='installed Ollama model tag')
    ap.add_argument('--questions', type=Path, help='JSON array of objects with question and integer answer')
    ap.add_argument('--seconds', type=int, default=300)
    ap.add_argument('--out', type=Path)
    args = ap.parse_args()
    state = P.S.load(args.state)
    if args.worker:
        print(json.dumps(candidate(json.load(sys.stdin), state)))
        return
    if not args.questions or not args.out or args.out.exists() or not args.model or args.model.startswith('-'):
        ap.error('supply questions, an installed model and an unused output path')
    try:
        subprocess.run(['ollama', 'show', args.model], check=True, stdout=subprocess.DEVNULL, timeout=30)
    except (OSError, subprocess.SubprocessError):
        ap.error('local Ollama model unavailable')
    model = ['ollama', 'run', args.model]
    worker = [sys.executable, str(Path(__file__).resolve()), '--worker', '--state', str(args.state)]
    report = dict(model=args.model, seconds=args.seconds, state=state.digest, trials=[])
    for i, item in enumerate(json.loads(args.questions.read_text())):
        if type(item['answer']) is not int or not isinstance(item['question'], str):
            ap.error('invalid trial')
        row = dict(index=i, question=item['question'])
        order = [('alone', None), ('assisted', worker)]
        for name, solver in (order[::-1] if i % 2 else order):
            row[name] = arm(item['question'], model, args.seconds, solver)
        for name, _ in order:
            row[name]['correct'] = row[name].get('answer') == item['answer']
        report['trials'].append(row)
        write(args.out, report)


if __name__ == '__main__':
    main()
