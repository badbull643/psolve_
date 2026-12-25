"""The engine's single entry point (BASELINE C1).

solve(boundary, budget) takes any psolver-v185 mission from the boundary, turns it into a B task, tries every
route in the registry that accepts the task's root, submits a candidate answer to the boundary's checker, and
returns a report. A problem no route can handle comes back "unsolved" with the reason, never "outside".

`boundary` is any object with statement(), experiment(constants, max_work=None), submit(answer) and status().
The engine does not import the boundary package: the caller (../solve.py) supplies the handle.

New capabilities are added as routes in ROUTES. Routes are never removed to make room for others.
"""
import hashlib
import json
import time
from pathlib import Path

from psolve import base_engine as B
from psolve import base_objects as O
from psolve import hypersection_discovery as H
from psolve import scoped_proof as C
from psolve import universal_discovery as U
from psolve.residual_unified import Meter

import small_cases
from shape.kernel import take_certificate
import state as STATE

HERE = Path(__file__).resolve().parent
DEFAULT_BOOK = HERE / 'learned_book.json'
DEFAULT_STATE = HERE.parent / 'harness' / 'integrated' / 'results' / 'combined.json'
FAR = 10 ** 9      # wall deadline far away: budgets are in work units, so results don't depend on machine speed


# ---------------------------------------------------------------------------------------------- routes

def route_cp70(ctx, cap):
    """CP70: hypergraph sections and joint projectors for nested integer existential claims."""
    r = H.run(ctx['mission'], ctx['book'], cap, ctx['record'])
    paid = r['paid']
    if r['status'] == 'certified':
        available = max(0, cap-paid) if ctx.get('policies') is not None or ctx.get('campaign') is not None else 2_000_000
        a = O.Arena(U.Meter(available))
        try:
            replayed = bool(C.replay(a, a.m, a.unpack(r['task']), a.unpack(r['proof'])))
        except U.Exhausted:
            return dict(status='no_candidate', reason='certificate replay budget', paid=cap)
        paid += a.m.paid
        if not replayed:
            return dict(status='no_candidate', reason='certificate failed replay', paid=paid)
        return dict(status='candidate', answer=True, paid=paid, kind='proved',
                    evidence=dict(witness=r['winner']['values'], proof_replayed=True,
                                  inherited_sections=r['winner']['inherited_sections']))
    if r['status'] == 'outside':
        return dict(status='not_applicable', reason=r.get('reason', ''), paid=paid)
    return dict(status='no_candidate', reason=r['status'], paid=paid)


# The registry is data: name, the root term operations it accepts, where it came from, and its function.
# The order routes are tried in comes from the engine state (route_order); the budget rule is a declared seed.
ROUTES = [
    dict(name='cp70-hypersection', accepts=('term/exists',), run=route_cp70,
         origin='old repo 569d923 full_engine/psolve/hypersection_discovery.py (CP70)'),
    dict(name='small-cases', accepts=('term/count', 'term/total', 'term/minimum', 'term/maximum'),
         run=small_cases.route,
         origin='strategy from V105-V114 run.py sweep (F8); describer CP84 b_streams (old repo 80cc62b)'),
]
BUDGET_RULE = 'each applicable route, in the engine state\'s route_order, may use everything left; stop at the first passing answer'


def needs_prover(mission):
    """A claim the cover search cannot state: after its leading run of one quantifier, another quantifier remains
    (other than those a division introduces)."""
    import prover
    return prover.mixed(mission)


# ---------------------------------------------------------------------------------------------- entry

def solve(boundary, budget, book=None, record='task', arm='strict', state=None, *,
          invent=False, prior=(), ablate=False, memory=None, representation='search', observation=None, policies=None, library=None, use_hub=False, campaign=None,
          checks=None):
    """checks: checkers the caller passes in from the boundary (the engine never imports it), such as
    {'induction': boundary.induction.check}."""
    meter = Meter(budget, time.monotonic() + FAR)
    mission = boundary.statement()
    if book is None:
        book = H.import_book(json.loads(DEFAULT_BOOK.read_text()))
    state = state if state is not None else STATE.load(DEFAULT_STATE)
    report = dict(record=record, arm=arm, state=state.summary(), budget=budget, budget_rule=BUDGET_RULE, routes=[],
                  status='unsolved')

    # Turn the whole stated problem into a B task. Any well-formed mission gets this far.
    a = O.Arena(U.Meter(budget))
    try:
        q = B.mission_task(a, mission)
        task = B.freeze_params(a, q.args[0], a.value(q.args[1]))
        read = a.m.paid
        packed = a.pack(task)
    except Exception as e:
        meter.pay('entry/read', a.m.paid)
        report.update(status='unsolved', reason='mission could not be read as a B task: ' + type(e).__name__)
        return _finish(report, meter, boundary)
    # Preserve historical single-job accounting for existing controls.
    meter.pay('entry/read', a.m.paid if policies is not None or campaign is not None else read)
    report['root'] = task.op
    report['task_digest'] = hashlib.sha256(json.dumps(packed, sort_keys=True).encode()).hexdigest()

    named = state.value('route_order')
    ordered = [r for n in named for r in ROUTES if r['name'] == n] + [r for r in ROUTES if r['name'] not in named]
    applicable = [r for r in ordered if task.op in r['accepts']]       # routes the state doesn't name still run, last
    if 'agenda' in state.entries:
        import portfolio
        if task.op in portfolio.SHAPES:
            slot = 1 if task.op == 'term/exists' else 0
            applicable.insert(slot, dict(name='portfolio', run=portfolio.route))
    if (invent or memory is not None) and 'agenda' in state.entries and task.op in ('term/count', 'term/total', 'term/minimum', 'term/maximum'):
        import invention
        applicable.insert(0, dict(name='invention', run=invention.route))
        report['invention'] = 'withheld' if ablate else 'enabled'
    if campaign is not None:
        campaign.register(a, task, report['task_digest'], applicable, mission=mission,
                          prefer_fold=observation is not None)
        import claims
        if claims.applicable(task):
            # CP70 learns from finite existential claims, so it keeps the first turn on those.
            # It cannot refute one and would spend everything trying, so hold back a small share for that.
            if applicable[0]['name'] == 'cp70-hypersection' and not claims.unbounded(task):
                applicable[0] = dict(applicable[0], run=claims.holding_back(applicable[0]['run']))
                applicable.insert(1, dict(name='claims', run=claims.last_look))
            else:
                applicable.insert(0, dict(name='claims', run=claims.route))
        # Claims in the step language that no cover can state go to the step prover (prover.py).
        if task.op in ('term/forall', 'term/exists') and needs_prover(mission):
            import prover
            applicable.insert(0, dict(name='prover', run=prover.route))
        elif task.op in ('term/forall', 'term/exists'):
            # In the hub, the step prover also follows the other routes on claims a cover can state: it is where
            # learned lemmas and the learned tactic program are used, and where the program learns.
            import prover
            applicable.append(dict(name='prover', run=prover.route))
        # Direct evaluation gets a first look (router.py). Controls without a campaign, and explicit experiments
        # (an observation, memory or invention), are unchanged.
        if observation is None and memory is None and not invent:
            import router
            router.register(applicable, task)
    if use_hub:
        import hub
        hub.register(task, applicable)
    if task.op in ('term/count', 'term/total') and isinstance(mission.get('term'), str) and observation is None \
            and memory is None and not invent:
        # Derivation from ground-up definitions (genesis/route.py). Without the hub nothing else answers these at
        # stage-1 sizes, and it is cheap when no learned shape applies, so it goes first. In the hub (and the hub
        # trial), exact
        # computation answers them with stronger evidence than a conjecture, so derivation comes last.
        from genesis import route as derive
        r_ = dict(name='derive', run=derive.route)
        applicable.append(r_) if (campaign is not None or use_hub) else applicable.insert(0, r_)
    if not applicable:
        report['reason'] = 'no route accepts ' + task.op
        return _finish(report, meter, boundary)

    ctx = dict(mission=mission, book=book, record=record, task=task, boundary=boundary, arm=arm, state=state,
               prior=prior, ablate=ablate, memory=memory,
               representation=representation, observation=observation, policies=policies, library=library,
               task_digest=report['task_digest'], checks=checks or {})
    if campaign is not None:
        ctx['campaign'] = campaign
        report['budget_rule'] = campaign.budget_rule
    rejected = set()
    for r in applicable:
        left = meter.cap - meter.paid - boundary.status().get('paid', 0)   # experiments share the budget
        if left <= 0:
            report['routes'].append(dict(name=r['name'], status='skipped', reason='budget spent'))
            continue
        try:
            out = r['run'](ctx, left)
        except Exception as e:  # a route failure is recorded, never fatal
            out = dict(status='error', reason=type(e).__name__ + ': ' + str(e)[:160], paid=left)
        meter.pay('route/' + r['name'], min(out.get('paid', 0), max(0, meter.cap - meter.paid)))
        certificate = take_certificate(out.get('evidence'))
        fallback = out['evidence'].pop('fallback_certificate', None) if type(out.get('evidence')) is dict else None
        rec = dict(name=r['name'], **{k: v for k, v in out.items() if k != 'answer'})
        if out['status'] == 'candidate':
            rec['answer'] = out['answer']
            # Two routes can reach the same answer. A rejected value should
            # never consume another submission from the limited checker.
            key = json.dumps(out['answer'], sort_keys=True)
            if key in rejected:
                rec.update(check='fail', reused_check=True)
            else:
                reply = boundary.submit(out['answer'], **({'certificate': certificate} if certificate else {}))
                if 'certificate_rejected' in reply and fallback is not None and reply.get('status') == 'undecided':
                    # A rejected step proof leaves the claim undecided without using a submission; try the cover.
                    rec['first_certificate'] = {k: reply[k] for k in ('certificate_rejected', 'step_report') if k in reply}
                    reply = boundary.submit(out['answer'], certificate=fallback)
                rec['check'] = reply.get('status')
                rec.update({k: reply[k] for k in ('basis', 'certificate_rejected', 'step_report') if k in reply})
                if r['name'] == 'prover' and rec['check'] == 'pass' and isinstance(certificate, dict):
                    rec['steps_proof'] = certificate      # for the hub's proof templates; taken out after upkeep
                if rec['check'] == 'fail':
                    rejected.add(key)
            report['routes'].append(rec)
            if rec['check'] == 'pass':
                report.update(status='solved', answer=out['answer'], solved_by=r['name'],
                              evidence_kind='certified' if rec.get('basis') == 'certificate'
                              else out.get('kind', 'unlabelled'))
                break
            if rec['check'] == 'fail':
                report.update(status='wrong', answer=out['answer'])
            elif rec['check'] == 'undecided':
                report.update(status='undecided', answer=out['answer'])
            continue
        if r['name'] == 'evaluate-first':
            report['first_look'] = rec          # charged in the ledger; kept apart so routes lists the real routes
            continue
        report['routes'].append(rec)
    if report['status'] == 'unsolved':
        reasons = [f"{x['name']}: {x.get('reason', x['status'])}" for x in report['routes']]
        report['reason'] = '; '.join(reasons) or 'no route produced an answer'
    return _finish(report, meter, boundary)


def _finish(report, meter, boundary):
    st = boundary.status()
    report['boundary'] = {k: st[k] for k in ('paid', 'submissions', 'log_digest') if k in st}
    report['paid'] = meter.paid + st.get('paid', 0)          # engine work plus experiments
    report['ledger'] = dict(sorted(meter.count.items()))
    return report
