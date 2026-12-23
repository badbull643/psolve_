"""The fixed boundary for one problem: experiment service (A8), checker with a submission limit (A2, A3),
metering (A4) and an append-only, hash-chained log (A7).

The engine must not import this module. In a real run it lives in a separate process (boundary/server.py) and the
engine talks to it through boundary/client.py, which holds no evaluator and no reference answer.
"""
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

from . import certificate as CERT
from .convert import to_v114, validate

HERE = Path(__file__).resolve().parent
EVALUATOR = HERE / 'evaluator' / 'run_eval.py'
EVALUATOR_PATH = HERE / 'evaluator' / 'v114'

EXPERIMENT_OVERHEAD = 100          # units charged per experiment on top of the work it does
DEFAULT_SUBMISSIONS = 3            # checker submissions allowed per problem
DEFAULT_QUESTIONS = 50_000         # settle questions allowed per problem (see settles)
MAX_PROOF_BYTES = 20_000_000       # largest proof the check op reads
CHECK_WORK_CAP = 50_000_000        # the checker's own evaluation limit (never charged to the engine)
WALL_SECONDS = 120                 # safety limit per evaluator process


class BudgetExhausted(Exception):
    pass


class Meter:
    """Same interface as the engine's residual_unified.Meter (cap, paid, pay(kind, n))."""
    def __init__(self, cap):
        self.cap, self.paid, self.count = int(cap), 0, {}

    def pay(self, kind, n=1):
        if n < 0:
            raise ValueError('negative charge')
        if self.paid + n > self.cap:
            raise BudgetExhausted(kind)
        self.paid += n
        self.count[kind] = self.count.get(kind, 0) + n


def evaluate(encoding, params, work_cap):
    """Run the hidden evaluator in its own process. Deterministic in result and work."""
    env = {'PYTHONPATH': str(EVALUATOR_PATH), 'PATH': os.environ.get('PATH', '/usr/bin:/bin'),
           'PYTHONHASHSEED': '0', 'PYTHONDONTWRITEBYTECODE': '1'}
    req = json.dumps(dict(encoding=encoding, params=params, work_cap=int(work_cap)))
    try:
        r = subprocess.run([sys.executable, str(EVALUATOR)], input=req, capture_output=True, text=True,
                           env=env, timeout=WALL_SECONDS)
        out = json.loads(r.stdout)
    except subprocess.TimeoutExpired:
        out = dict(status='too_costly', work=int(work_cap))       # wall safety net; charged as the full cap
    except (ValueError, json.JSONDecodeError):
        out = dict(status='error', error='evaluator failure', work=0)
    return out


class Session:
    def __init__(self, mission, budget=None, meter=None, max_submissions=DEFAULT_SUBMISSIONS, reference=None,
                 experiments=True, max_questions=DEFAULT_QUESTIONS):
        """reference: the hidden answer, computed independently (task generator or harness). Without one the
        checker falls back to evaluating the stated problem, which only works when that is feasible."""
        validate(mission)
        self._mission = json.loads(json.dumps(mission))
        self._encoding = to_v114(self._mission)
        self._stated = dict(self._mission['parameters'])
        if meter is None and budget is None:
            raise ValueError('give a budget or a meter')
        self.meter = meter if meter is not None else Meter(budget)
        self.max_submissions = max_submissions
        self.submissions = 0
        self.log = []
        self._reference = ('ok', reference) if reference is not None else None
        self._basis = None                      # 'certificate' once a checked certificate settled the value
        self.experiments = experiments          # False in the strict arm: the service refuses every request
        self._cache = {}
        self.max_questions, self.questions = max_questions, 0

    # ------------------------------------------------------------------ what the engine may see
    def statement(self):
        """The problem as stated: the mission itself (schema, parameters, term)."""
        return json.loads(json.dumps(self._mission))

    def status(self):
        return dict(paid=self.meter.paid, cap=self.meter.cap, submissions=self.submissions, experiments=self.experiments,
                    submissions_left=self.max_submissions - self.submissions, questions=self.questions,
                    log_digest=self.digest())

    # ------------------------------------------------------------------ A8 experiment service
    def experiment(self, constants, max_work=None):
        """max_work: the most the engine is willing to spend on this experiment (default: all that is left)."""
        problem = self._check_smaller(constants) if self.experiments else 'experiments are off in this arm'
        if problem is None and max_work is not None and (type(max_work) is not int or max_work < 1):
            problem = 'max_work must be a positive integer'
        if problem is not None:
            return self._record('experiment', dict(constants=constants, max_work=max_work), dict(status='refused', reason=problem), 0)
        key = json.dumps(sorted(constants.items()))
        left = self.meter.cap - self.meter.paid - EXPERIMENT_OVERHEAD
        if max_work is not None:
            left = min(left, max_work)
        if left <= 0:
            return self._record('experiment', dict(constants=constants, max_work=max_work), dict(status='too_costly'), 0)
        if key in self._cache and (self._cache[key]['status'] != 'too_costly' or self._cache[key]['cap'] >= left):
            r = self._cache[key]
            work = min(r['work'], left)
        else:
            params = dict(self._stated, **constants)
            r = evaluate(self._encoding, params, left)
            r['cap'] = left
            self._cache[key] = r
            work = r['work']
        cost = EXPERIMENT_OVERHEAD + work
        self._pay('experiment', cost)
        reply = dict(status=r['status'])
        if r['status'] == 'done':
            reply['value'] = r['value']
        return self._record('experiment', dict(constants=constants, max_work=max_work), reply, cost)

    def _check_smaller(self, constants):
        if not isinstance(constants, dict) or not constants:
            return 'give at least one constant'
        smaller = False
        for k, v in constants.items():
            if k not in self._stated:
                return 'unknown constant ' + str(k)
            s = self._stated[k]
            if type(v) is not int or type(s) is not int:
                return 'constants must be integers'
            if v > s:
                return 'constants may only be made smaller'
            smaller = smaller or v < s
        if not smaller:
            return 'at least one constant must be smaller than stated'
        return None

    # ------------------------------------------------------------------ settle questions
    def settles(self, terms, sizes):
        """Is the polynomial nonnegative on a cell of these sizes, by the box checker's own arguments? terms is a list
        of [exponents, coefficient]. The answer concerns the polynomial only, never this problem's claim. The number of
        questions is limited and each one is logged; the engine pays for them from its own budget at a fixed rate."""
        args = dict(terms=terms, sizes=sizes)
        if self.questions >= self.max_questions:
            return self._record('settles', args, dict(status='refused', reason='no questions left'), 0)
        try:
            p = {tuple(e): c for e, c in terms}
            if len(p) != len(terms):
                raise ValueError
        except (TypeError, ValueError):
            return self._record('settles', args, dict(status='refused', reason='malformed polynomial'), 0)
        from . import box
        self.questions += 1
        return self._record('settles', args, dict(status='answered', yes=box.settles(p, sizes)), 0)

    def explain(self, terms, sizes):
        """settles, with the boundary's reason: reason None (not settled), 'termwise', 'squares' or 'amgm' with the
        allocations it used ([m, [[e, [numerator, denominator]], ...]] for each negative term t^m paid for). The same
        limits, logging and pricing as settles."""
        args = dict(terms=terms, sizes=sizes)
        if self.questions >= self.max_questions:
            return self._record('explain', args, dict(status='refused', reason='no questions left'), 0)
        try:
            p = {tuple(e): c for e, c in terms}
            if len(p) != len(terms):
                raise ValueError
        except (TypeError, ValueError):
            return self._record('explain', args, dict(status='refused', reason='malformed polynomial'), 0)
        from . import box
        self.questions += 1
        try:
            why = box.explain(p, sizes)
        except Exception:
            why = None
        reply = dict(status='answered', why=why if why is None or type(why) is str else 'amgm')
        if type(why) is tuple:
            reply['allocations'] = why[1]
        return self._record('explain', args, reply, 0)

    def check(self, proof):
        """Check a steps/v1 proof of this problem's claim without submitting an answer. The reply says whether every
        step checks and, if not, which step failed, why, and a witness point when the step is false. Counts as a
        question; the engine pays for it from its own budget. The proof is logged by its digest."""
        body = json.dumps(proof, sort_keys=True, default=str)
        args = dict(proof_sha256=hashlib.sha256(body.encode()).hexdigest(), size=len(body))
        if self.questions >= self.max_questions:
            return self._record('check', args, dict(status='refused', reason='no questions left'), 0)
        if len(body) > MAX_PROOF_BYTES:
            return self._record('check', args, dict(status='refused', reason='proof too large'), 0)
        from . import steps
        self.questions += 1
        try:
            r = steps.check(self._mission, proof)
        except Exception as e:                  # malformed input is a failed check, never an error of the boundary
            r = dict(ok=False, step=None, why=f'malformed proof ({type(e).__name__})')
        if r['ok']:
            return self._record('check', args, dict(status='answered', ok=True, value=r['value'], steps=r['steps']), 0)
        return self._record('check', args, dict(status='answered', ok=False, **short_report(r)), 0)

    # ------------------------------------------------------------------ A2/A3 checker with a submission limit
    def submit(self, answer, certificate=None):
        """A certificate is a hint for the boundary's own proof (certificate.py), never evidence by itself. It is used
        only when there is no hidden reference. A rejected certificate leaves the ordinary evaluation in place."""
        args = dict(answer=answer) if certificate is None else dict(answer=answer, certificate=certificate)
        if self.submissions >= self.max_submissions:
            return self._record('submit', args, dict(status='refused', reason='no submissions left'), 0)
        rejected = report = None
        if certificate is not None and (self._reference is None or self._reference[0] == 'undecided'):
            try:
                self._reference = ('ok', CERT.prove(self._mission, certificate))
                self._basis = 'certificate'
            except Exception as e:              # malformed input must never settle a claim or stop the boundary
                rejected = (str(e) if isinstance(e, CERT.Rejected) else type(e).__name__)[:120]
                report = getattr(e, 'report', None)
        ref = self._reference_answer()
        note = {} if rejected is None else dict(certificate_rejected=rejected)
        if rejected is not None and report is not None:
            note['step_report'] = short_report(report)
        if ref is None:
            # Evaluation is infeasible and no accepted certificate settled the value.
            return self._record('submit', args, dict(status='undecided', **note), 0)
        self.submissions += 1
        ok = _same(answer, ref)
        if self._basis:
            note['basis'] = self._basis
        return self._record('submit', args, dict(status='pass' if ok else 'fail', **note), 0)

    def _reference_answer(self):
        if self._reference is None:
            r = evaluate(self._encoding, self._stated, CHECK_WORK_CAP)
            self._reference = ('ok', r['value']) if r['status'] == 'done' else ('undecided', None)
        return self._reference[1] if self._reference[0] == 'ok' else None

    # ------------------------------------------------------------------ A4 meter, A7 log
    def _pay(self, kind, n):
        try:
            self.meter.pay(kind, n)
        except Exception:
            # charge whatever is left, so an experiment can never cost less than its cap
            left = self.meter.cap - self.meter.paid
            if left > 0:
                self.meter.pay(kind, left)

    def _record(self, op, args, reply, cost):
        prev = self.log[-1]['hash'] if self.log else '0' * 64
        rec = dict(seq=len(self.log), op=op, args=args, reply=reply, cost=cost, paid=self.meter.paid, prev=prev)
        rec['hash'] = hashlib.sha256(json.dumps(rec, sort_keys=True).encode()).hexdigest()
        self.log.append(rec)
        return dict(reply)

    def digest(self):
        return self.log[-1]['hash'] if self.log else '0' * 64


def verify_log(log):
    prev = '0' * 64
    for i, rec in enumerate(log):
        body = {k: v for k, v in rec.items() if k != 'hash'}
        if rec['seq'] != i or rec['prev'] != prev:
            return False
        if hashlib.sha256(json.dumps(body, sort_keys=True).encode()).hexdigest() != rec['hash']:
            return False
        prev = rec['hash']
    return True


def short_report(r):
    """What the engine is told about a failed step: its id, rule, the reason, a witness, and how many steps checked."""
    out = dict(step=r.get('step'), rule=r.get('rule'), why=str(r.get('why'))[:300], proved=len(r.get('proved') or ()))
    w = r.get('witness')
    if isinstance(w, dict) and len(w) <= 8:
        out['witness'] = {str(k): int(v) for k, v in w.items()}
    return out


def _same(answer, ref):
    if isinstance(ref, bool) or isinstance(answer, bool):
        return answer is ref
    if isinstance(ref, list) and isinstance(answer, (list, tuple)):
        return sorted(map(repr, answer)) == sorted(map(repr, ref)) if len(answer) == len(ref) else False
    return answer == ref
