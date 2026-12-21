"""PSolver V1. One local writer, independently checked jobs and bounded research."""
import argparse
import json
from pathlib import Path
import sqlite3
import sys
import tempfile
import zlib

import solve  # configure engine imports for API clients
from boundary import convert
from boundary.client import Boundary
import continual
import controller
import entry
import evolution
import search_budget
import invention
import opportunity
from psolve import hypersection_discovery as H

FORMAT = 'psolve/session-1'
MODES = ('live', 'memory', 'frozen', 'recursive', 'fixed-search', *search_budget.SELECTIVE)


def encode(state):
    raw = invention.canonical(state).encode()
    return zlib.compress(raw), invention.digest(state)


def decode(blob, digest):
    state = json.loads(zlib.decompress(blob))
    if invention.digest(state) != digest:
        raise ValueError('state digest mismatch')
    continual.validate(state)
    return state


def inventory(state):
    memory = state['memory']
    machine = state.get('improver', {})
    extra = {}
    if 'vocabulary' in state:
        import vocabulary
        extra['vocabulary'] = vocabulary.describe(state['vocabulary'])
    return dict(**extra, value={k: opportunity.describe(machine[k]) for k in opportunity.TRIALS if k in machine},
                controller=controller.describe(machine['controller_state']) if 'controller_state' in machine else None,
                retry_schedules={k: machine[k] for k in (*search_budget.REVISIT, *controller.MODES) if k in machine},
                promising=machine.get('promising', {}), search_returns=machine.get('returns', {}),
                improver=evolution.describe(state['improver']) if 'improver' in state else None,
                recipes=len(state['prior']), masks=len(memory['operations']),
                partitions=len(memory.get('partitions', [])), book=bool(state['book']),
                policies=state['policies'], samples={k: len(v) for k, v in state['samples'].items()})


class Session:
    """Commit the report summary and state together. Keep one undo slot."""
    modes = MODES
    command = 'v1'
    default_mode = 'live'

    def job_options(self, requested, research):
        return {}

    def solve_job(self, boundary, mission, state, requested, budget, **options):
        report = entry.solve(boundary, budget, **options)
        self.finish_solve(boundary, mission, report, state, requested, budget)
        return report

    def finish_solve(self, boundary, mission, report, state, mode, budget):
        """Optional continuation within this job and its original boundary."""

    def review(self, state, report, study, mode, remaining, bad):
        """Optional post-grading research within the session transaction."""

    def configure(self, state, mode):
        return mode, None

    def __init__(self, path):
        self.db = sqlite3.connect(path, timeout=60)
        with self.db:
            self.db.execute('CREATE TABLE IF NOT EXISTS versions(slot TEXT PRIMARY KEY, '
                            'revision INTEGER, payload BLOB, digest TEXT)')
            self.db.execute('CREATE TABLE IF NOT EXISTS events(id INTEGER PRIMARY KEY, '
                            'event TEXT, paid INTEGER, research INTEGER, summary TEXT)')
            if not self.db.execute('SELECT 1 FROM versions').fetchone():
                self.db.execute('INSERT INTO versions VALUES ("live",0,?,?)', encode(continual.initial()))

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.db.close()

    def read(self, slot='live'):
        row = self.db.execute('SELECT revision,payload,digest FROM versions WHERE slot=?', (slot,)).fetchone()
        if not row:
            raise ValueError('no '+slot+' version')
        return row[0], decode(*row[1:]), row[2]

    def status(self, history=0):
        revision, state, digest = self.read()
        events, paid, research = self.db.execute(
            'SELECT COUNT(*),COALESCE(SUM(paid),0),COALESCE(SUM(research),0) FROM events').fetchone()
        return dict(format=FORMAT, revision=revision, digest=digest, inventory=inventory(state),
                    can_rollback=bool(self.db.execute("SELECT 1 FROM versions WHERE slot='undo'").fetchone()),
                    events=events, paid=paid, research=research,
                    history=[json.loads(r[0]) for r in self.db.execute(
                        'SELECT summary FROM events ORDER BY id DESC LIMIT ?', (history,))])

    def log(self, summary):
        self.db.execute('INSERT INTO events(event,paid,research,summary) VALUES (?,?,?,?)',
                        (summary['event'], summary['paid'], summary['research']['work'],
                         invention.canonical(summary)))

    def rollback(self):
        with self.db:
            self.db.execute('BEGIN IMMEDIATE')
            revision, _, _ = self.read('undo')
            self.db.execute("DELETE FROM versions WHERE slot='live'")
            self.db.execute("UPDATE versions SET slot='live' WHERE slot='undo'")
            self.log(dict(event='rollback', revision=revision, paid=0, research=dict(work=0)))
        return self.status()

    def process(self, path, budget, *, reference=None, record=None, research=0, remaining=0,
                mode=None, details=False, submissions=1):
        mode = self.default_mode if mode is None else mode
        if (budget < 1 or research < 0 or remaining < 0 or submissions < 1
                or mode not in self.modes):
            raise ValueError('invalid job settings')
        path = Path(path).resolve()
        mission = json.loads(path.read_text())
        if not isinstance(mission, dict):
            raise ValueError('expected a mission object')
        convert.to_v114(mission)
        with self.db:
            self.db.execute('BEGIN IMMEDIATE')
            revision, state, digest = self.read()
            book = H.import_book(state['book'] or json.loads(entry.DEFAULT_BOOK.read_text()))
            requested = mode
            mode, library = self.configure(state, mode)
            policies = state['policies'] if mode != 'memory' else {}
            # The caller passes any reference directly to the independent
            # checker. The engine and its research procedure receive no key.
            with Boundary(path, budget, max_submissions=submissions, reference=reference,
                          experiments=False) as boundary:
                if boundary.statement() != mission:
                    raise ValueError('mission changed while opening')
                report = self.solve_job(boundary, mission, state, requested, budget, book=book,
                                        record=record or path.stem, invent=True, memory=state['memory'],
                                        prior=state['prior'], policies=policies, library=library,
                                        **self.job_options(requested,research))
            if not 0 <= report['paid'] <= budget:
                raise RuntimeError('invalid solver charge')
            discovery = report.get('discovery')
            upfront = discovery['work'] if discovery else 0
            if not 0 <= upfront <= research or (discovery and sum(discovery['ledger'].values())!=upfront):
                raise RuntimeError('invalid discovery charge')
            ops = list(continual.operations(report))
            bad = any(r.get('check') == 'fail' or r['status'] == 'error' for r in report['routes'])
            study = dict(work=0, decision='skip', reason='no eligible pass')
            action = 'unchanged'
            naming = None
            if mode == 'frozen':
                study['reason'] = 'frozen'
            elif bad:
                # A rejected or broken route cannot teach. Disable an edit
                # implicated in a failed route without discarding older recipes.
                for route in report['routes']:
                    if route.get('check') == 'fail' or route['status'] == 'error':
                        for op in route.get('evidence', {}).get('operations', []):
                            if op.get('policy') and state['policies'].pop(op['goal'], None):
                                action = 'quarantine'
            elif report['status'] == 'solved':
                continual.remember(state, mission, report, book)
                allowance = research-upfront
                if library is not None and ops and allowance:
                    state['vocabulary'], naming = library.learn(ops, report['task_digest'], allowance)
                    allowance -= naming['work']
                if mode == 'live' and ops:
                    study = continual.investigate(state, allowance, remaining)
                elif mode in ('recursive', 'fixed-search', *search_budget.SELECTIVE) and ops:
                    study = evolution.investigate(state, mission, report, allowance, remaining,
                                                 recursive=mode != 'fixed-search',
                                                 selective=mode if mode in search_budget.SELECTIVE else None)
            # The two paths must see a contiguous stream under one mode.
            # A quarantined policy also invalidates its shadow comparison.
            if mode != 'frozen':
                for key in opportunity.TRIALS:
                    trial = state.get('improver', {}).get(key)
                    if trial and trial['pending'] and (mode != key or action == 'quarantine'):
                        study['abandoned'] = trial['pending']['tasks'][:2]
                        trial['pending'] = None
            if naming is not None:
                study['naming'] = naming
                study['work'] += naming['work']
                if naming['work']:
                    study.setdefault('ledger', {})['naming'] = naming['work']
            if discovery:
                study['work'] += upfront
                study.setdefault('ledger',{})['discovery'] = upfront
                study.update(decision='research',reason='solve-time subgoal',discovery=discovery)
                for k in ('question','question_covered'):
                    if k in discovery:
                        study[k] = discovery[k]
            self.review(state, report, study, requested, research-study['work'], bad)
            if not 0 <= study['work'] <= research:
                raise RuntimeError('invalid research charge')
            if invention.digest(state) != digest:
                continual.validate(state)
                revision += 1
                self.db.execute("DELETE FROM versions WHERE slot='undo'")
                self.db.execute("UPDATE versions SET slot='undo' WHERE slot='live'")
                payload, new_digest = encode(state)
                self.db.execute("INSERT INTO versions VALUES ('live',?,?,?)", (revision, payload, new_digest))
                if action == 'unchanged':
                    action = 'commit'
            summary = dict(event='job', record=report['record'], task=report.get('task_digest'),
                           mode=requested, status=report['status'], route=report.get('solved_by'),
                           evidence=report.get('evidence_kind'), rejected=bad,
                           revision=revision, action=action, solve=report['paid'], research=study,
                           paid=report['paid']+study['work'], boundary=report['boundary'],
                           operations=[{k: o[k] for k in ('goal','id','reused','policy','tested',
                                       'parents','profile','work','library') if k in o} for o in ops],
                           failures=[dict(route=r['name'], reason=r.get('reason', r['status']))
                                     for r in report['routes'] if r['status'] != 'candidate'])
            for route in report['routes']:
                if route['name'] == 'invention':
                    ev = route.get('evidence', {})
                    summary['investigation'] = dict(probe=ev.get('probe_work', 0),
                        attempts=[dict(method=t['repair'], reason=t['reason'],
                                       declined=t.get('declined')) for t in ev.get('triggers', [])])
            if 'hub' in report:
                summary['hub'] = report['hub']
            if 'extension' in report:
                summary['extension'] = report['extension']
            self.log(summary)
            if 'answer' in report:
                summary['answer'] = report['answer']
            if details:
                summary['report'] = report
            return summary


class Budget:
    """Spend one invocation's budget. Reserve future solve shares before research."""
    def __init__(self, total, per_task, research, *, share_research=False):
        if total <= 0 or per_task <= 0 or not 0 <= research <= total:
            raise ValueError('invalid budget')
        self.left = total
        self.per_task = per_task
        self.research = research
        self.share_research = share_research

    def run(self, session, path, remaining, *, forecast=None, **options):
        if self.left <= 0:
            raise ValueError('budget exhausted')
        # Reserve the current and remaining fair shares even when the
        # invocation cannot fund every job at its requested ceiling.
        fair = max(1, self.left//(remaining+1))
        # With no explicit task cap, make discovery possible on the first
        # hub job. Preserve at least half the fair share for the solve.
        reserve = min(fair//2, self.research//(remaining+1)) if self.share_research else 0
        cap = min(self.per_task, fair-reserve)
        allowance = min(self.research, max(0, self.left-cap*(remaining+1)))
        if self.share_research:
            allowance = min(allowance, self.research//(remaining+1))
        row = session.process(path, cap, research=allowance,
                              remaining=remaining if forecast is None else forecast, **options)
        self.left -= row['paid']
        self.research -= row['research']['work']
        return dict(row, budget=cap, remaining_budget=self.left)


def output(data):
    print(json.dumps(data, sort_keys=True), flush=True)


def jobs(args):
    if args.queue:
        with args.queue.open() as f:
            batch = [json.loads(line) for line in f if line.strip()]
        for i, item in enumerate(batch):
            yield item, len(batch)-i-1
    elif args.stream:
        for line in sys.stdin:
            if not line.strip():
                continue
            try:
                item = json.loads(line)
            except json.JSONDecodeError:
                output(dict(event='invalid', reason='expected a JSON object', paid=0))
                continue
            yield item, 0
    else:
        for i, path in enumerate(args.missions):
            yield dict(mission=path, reference=json.loads(args.reference) if args.reference else None), len(args.missions)-i-1


def main(argv, session_type=Session):
    p = argparse.ArgumentParser(prog='solve.py '+session_type.command, description=sys.modules[session_type.__module__].__doc__)
    p.add_argument('--db', type=Path, required=True)
    p.add_argument('missions', nargs='*', type=Path)
    group = p.add_mutually_exclusive_group()
    group.add_argument('--queue', type=Path, help='JSON lines with mission and optional reference and id')
    group.add_argument('--stream', action='store_true', help='read one JSON job per line from stdin')
    group.add_argument('--status', action='store_true')
    group.add_argument('--rollback', action='store_true')
    p.add_argument('--history', type=int, default=0)
    p.add_argument('--budget', type=int, help='total work across jobs and research')
    p.add_argument('--per-task', type=int, help='solve ceiling (default 1000000). An explicit cap reserves solve shares first')
    p.add_argument('--research-budget', type=int, help='ceiling within the total, default 10 percent')
    p.add_argument('--horizon', type=int, help='planning estimate, defaults to queue length or 32 in streaming mode')
    p.add_argument('--mode', choices=session_type.modes, default=session_type.default_mode, help='worker policy (default %(default)s)')
    p.add_argument('--reference', help='JSON reference for one positional mission')
    p.add_argument('--max-submissions', type=int, default=1)
    p.add_argument('--details', action='store_true')
    a = p.parse_args(argv)
    if a.missions and (a.status or a.rollback or a.queue or a.stream):
        p.error('choose one input source or management command')
    if a.reference is not None and len(a.missions) != 1:
        p.error('--reference requires one positional mission')
    if (a.horizon is not None and a.horizon < 0) or a.history < 0 or a.max_submissions < 1:
        p.error('invalid horizon, history or submission count')
    try:
        if a.status or a.rollback:
            if not a.db.is_file():
                p.error('no existing database')
            with session_type(a.db) as session:
                output(session.rollback() if a.rollback else session.status(a.history))
            return
        if not a.budget or not (a.missions or a.queue or a.stream):
            p.error('provide a budget and missions, --queue or --stream')
        budget = Budget(a.budget, 1_000_000 if a.per_task is None else a.per_task,
                        a.budget//10 if a.research_budget is None else a.research_budget,
                        share_research=a.mode=='hub' and a.per_task is None)
        a.db.parent.mkdir(parents=True, exist_ok=True)
        with session_type(a.db) as session, tempfile.TemporaryDirectory() as tmp:
            for i, (job, remaining) in enumerate(jobs(a)):
                forecast = a.horizon if a.horizon is not None else (32 if a.stream else remaining)
                try:
                    if not isinstance(job, dict) or 'mission' not in job:
                        raise ValueError('expected an object with a mission')
                    mission = job['mission']
                    if isinstance(mission, dict):
                        path = Path(tmp)/'mission.json'
                        path.write_text(json.dumps(mission))
                    else:
                        path = Path(mission)
                    # Validate before entering a transaction. Malformed input
                    # on the stream should not bring down the worker.
                    if a.stream:
                        data = json.loads(path.read_text())
                        if not isinstance(data, dict):
                            raise ValueError('expected a mission object')
                        convert.to_v114(data)
                except (ValueError, TypeError, SyntaxError, OSError) as exc:
                    if not a.stream:
                        raise
                    output(dict(event='invalid', reason=type(exc).__name__, paid=0))
                    continue
                row = budget.run(session, path, remaining, forecast=forecast, reference=job.get('reference'),
                                 record=str(job.get('id', i+1)), mode=a.mode, details=a.details,
                                 submissions=a.max_submissions)
                output(row)
                if not budget.left:
                    if remaining and not a.stream:
                        p.error('budget exhausted with queued missions remaining')
                    break
    except (ValueError, TypeError, OSError, SyntaxError, sqlite3.Error, zlib.error) as e:
        p.error(str(e))
