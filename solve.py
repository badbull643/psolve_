"""Solve one problem: start its boundary process, hand the engine a handle to it, print the report.

    python3 solve.py rc --help    (integrated release candidate)
    python3 solve.py open --help  (reflective program invention)
    python3 solve.py meta --help  (research program synthesis)
    python3 solve.py research --help  (autonomous discovery)
    python3 solve.py full --help  (release candidate)
    python3 solve.py v2 --help  (persistent named operations)
    python3 solve.py v1 --help  (persistent CPU engine)
    python3 solve.py MISSION.json --budget N [--arm strict|experiments] [--reference JSON] [--max-submissions K]
                     [--state FILE | --integrated | --legacy] [--hub | --no-hub | --hub-trial]
                     [--invent | --discover] [--memory FILE] [--observation FILE] [--operations PRIOR_REPORT.json] [--book BOOK.json] [--save-book BOOK.json] [--log BOUNDARY_LOG.jsonl] [--out REPORT.json]
"""
import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / 'engine'))

from boundary.client import Boundary      # noqa: E402  (the caller wires the boundary; the engine never imports it)
import entry                               # noqa: E402
import state as STATE                      # noqa: E402
from psolve import hypersection_discovery as H  # noqa: E402


ARMS = ('strict', 'experiments')


def run(mission, budget, reference=None, max_submissions=3, book=None, log=None, record=None, arm='strict', state=None,
        *, invent=False, prior=(), ablate=False, memory=None, representation='search', observation=None, policies=None, use_hub=None, hub_trial=False):
    """Coordinate a single job in memory. An explicit state selects a policy control.
    use_hub=True also coordinates explicit states. False selects the prior entry.
    hub_trial=True replays the original one-pass plugin comparison.
    arm='strict': no experiment service, the engine computes small cases itself.
    arm='experiments': the boundary's experiment service is available (a labelled control)."""
    if hub_trial and use_hub is not None:
        raise ValueError('choose one coordination mode')
    if use_hub is None:
        use_hub = state is None and not hub_trial
    if use_hub and budget <= 0:
        raise ValueError('expected a positive budget')
    if observation is not None:
        import observations
        observations.validate(observation)
        if state is not None and 'agenda' not in state.entries:
            raise ValueError('an observation needs a portfolio state')
    if representation not in ('off', 'single', 'average', 'search'):
        raise ValueError('unknown representation mode')
    if arm not in ARMS:
        raise ValueError('arm must be one of ' + ', '.join(ARMS))
    with Boundary(mission, budget=budget, max_submissions=max_submissions, log=log, reference=reference,
                  experiments=arm == 'experiments') as b:
        plan = None
        if use_hub:
            from campaign import Campaign
            plan = Campaign({}, budget, transient=True)
        from boundary import induction as induction_checker      # passed in: the engine never imports the boundary
        report = entry.solve(b, budget, book=book, record=record or Path(mission).stem, arm=arm,
                           state=state, invent=invent, prior=prior, ablate=ablate, memory=memory,
                           representation=representation, observation=observation, policies=policies, use_hub=hub_trial, campaign=plan,
                           checks=dict(induction=induction_checker.check))
        for r in report.get('routes', []):
            r.pop('steps_proof', None)
        if plan is None:
            return report
        if report['status'] == 'unsolved' and report.get('root') in (
                'term/count', 'term/total', 'term/minimum', 'term/maximum'):
            # Reuse the RC exact fallback on the same boundary and remaining credit.
            import full
            full.Session.finish_solve(b, plan.mission, report, plan.state, 'frozen', budget)
        return plan.finish(report, budget)


def main():
    if sys.argv[1:2] == ['rc']:
        import questions_worker
        return questions_worker.main(sys.argv[2:])
    if sys.argv[1:2] == ['rc10']:
        import rc_worker
        rc_worker.Session.command='rc10'
        return rc_worker.main(sys.argv[2:])
    if sys.argv[1:2] == ['open']:
        import open_worker
        return open_worker.main(sys.argv[2:])
    if sys.argv[1:2] == ['meta']:
        import meta_worker
        return meta_worker.main(sys.argv[2:])
    if sys.argv[1:2] == ['research']:
        import research
        return research.main(sys.argv[2:])
    if sys.argv[1:2] == ['full']:
        import full
        return full.main(sys.argv[2:])
    if sys.argv[1:2] == ['v2']:
        import v2
        return v2.main(sys.argv[2:])
    if sys.argv[1:2] == ['v1']:
        import v1
        return v1.main(sys.argv[2:])
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('mission')
    ap.add_argument('--budget', type=int, required=True)
    ap.add_argument('--reference', help='hidden answer as JSON; passed straight to the boundary process')
    ap.add_argument('--max-submissions', type=int, default=3)
    ap.add_argument('--arm', choices=ARMS, default='strict')
    coordination = ap.add_mutually_exclusive_group()
    coordination.add_argument('--hub', action='store_true', default=None,
                              help='coordinate specialists in memory (default unless a policy is selected)')
    coordination.add_argument('--no-hub', action='store_false', dest='hub', default=None,
                              help='run the previous combined solver without coordination')
    coordination.add_argument('--hub-trial', action='store_true', help='replay the original one-pass plugin trial')
    ap.add_argument('--invent', action='store_true', help='try verified B synthesis on a failed probe')
    ap.add_argument('--discover', action='store_true', help='extend invention with finite-set synthesis')
    ap.add_argument('--representation', choices=('off', 'single', 'average', 'search'),
                    help='compare partition searches in discovery mode (default search)')
    ap.add_argument('--memory', type=Path, help='load and update a reusable operation library (implies --discover)')
    ap.add_argument('--observation', type=Path,
                    help='recheck a frozen observation for projected folds and enabled quotient counts')
    ap.add_argument('--operations', type=Path, help='prioritise verified B programs from a previous --out')
    policy = ap.add_mutually_exclusive_group()
    policy.add_argument('--integrated', action='store_true', help='enable the supplied full portfolio')
    policy.add_argument('--legacy', action='store_true', help='use the original Stage 1 seed')
    policy.add_argument('--state', type=Path, help='override the default combined engine state')
    ap.add_argument('--book', type=Path, help='learned book to start from (default engine/learned_book.json)')
    ap.add_argument('--save-book', type=Path, help='write the book after solving')
    ap.add_argument('--log', type=Path)
    ap.add_argument('--out', type=Path)
    a = ap.parse_args()
    if a.budget <= 0:
        ap.error('expected a positive budget')
    if a.legacy and (a.hub or a.hub_trial):
        ap.error('--legacy selects the isolated Stage 1 control')
    book = H.import_book(json.loads(a.book.read_text())) if a.book else None
    if a.save_book and book is None:
        book = H.import_book(json.loads(entry.DEFAULT_BOOK.read_text()))
    state = None
    if a.integrated:
        import portfolio
        state = portfolio.seed(full=True)
    elif a.legacy:
        state = STATE.load()
    elif a.state:
        state = STATE.load(a.state)
    observation = None
    if a.observation:
        import observations
        if any(a.observation.resolve() == p.resolve() for p in (a.log, a.out, a.memory, a.save_book) if p):
            ap.error('use separate paths for the observation and outputs')
        if state is not None and 'agenda' not in state.entries:
            ap.error('an observation needs a portfolio state')
        try:
            observation = observations.load(a.observation)
        except (OSError, ValueError) as exc:
            ap.error(str(exc))
    prior = ()
    if a.operations:
        import invention
        prior = invention.prior_from(json.loads(a.operations.read_text()))
    memory = None
    if a.discover or a.memory or a.representation:
        import mask_programs
        if a.memory and any(a.memory.resolve() == p.resolve() for p in (a.out, a.log, a.save_book) if p):
            ap.error('use separate paths for memory and other outputs')
        memory = mask_programs.memory(a.memory)
    if a.legacy and (a.operations or a.invent or memory is not None):
        ap.error('invention needs a portfolio state')
    report = run(a.mission, a.budget, json.loads(a.reference) if a.reference else None, a.max_submissions, book, a.log,
                 arm=a.arm, state=state, invent=a.invent or bool(a.operations), prior=prior, memory=memory,
                 representation=a.representation or 'search', observation=observation, use_hub=a.hub, hub_trial=a.hub_trial)
    if a.memory:
        def size():
            return len(memory['operations']) + len(memory.get('partitions', []))
        before = size()
        mask_programs.learn(memory, report)
        if size() > before:
            mask_programs.save(a.memory, memory)
    if a.save_book:
        a.save_book.write_text(json.dumps(book.snapshot(), indent=2) + '\n')
    text = json.dumps(report, indent=2)
    if a.out:
        a.out.write_text(text + '\n')
    print(text)


if __name__ == '__main__':
    main()
