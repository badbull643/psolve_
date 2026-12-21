"""RC integration of metered plugins with the ordinary entry and review cycle."""
from functools import partial

import hub
from goals import Exchange
import hub_state as memory
import represent
from invention import digest
from psolve.universal_discovery import Meter, Exhausted


class Campaign:
    budget_rule = 'shared RC job, at most half for specialists, remainder for inherited routes'

    def __init__(self, state, budget, frozen=False, research=0, *, transient=False):
        self.transient = transient
        if transient:
            self.budget_rule = 'in-memory hub, specialists including discovery share at most half the remaining budget'
        self.state = state
        self.data = state.get('hub', memory.initial())
        self.frozen = frozen
        self.job = hub.Job()
        self.exchange = Exchange(state,frozen,research,self.job)
        self.io = Meter(0 if transient else min(1024, budget//40))
        self.special = None
        self.task = None
        self.hints = []
        self.checked = None
        self.supplied = False
        self.receipt = dict(restored=0, folded=[], decisions=[], frozen=frozen)
        if transient:
            self.receipt['transient'] = True

    def register(self, arena, task, key, routes, *, mission, prefer_fold=False):
        self.mission = mission
        self.job.arena = arena
        self.task = key
        domain = task.args[1].op if len(task.args) > 1 else None
        self.signature = (task.op, domain)
        try:
            if not self.transient:
                self.hints = memory.restore(self.data, key, self.job, self.io)
        except Exhausted:
            self.receipt['load_limit'] = True
        self.receipt['restored'] = len(self.job.witnesses)
        # Native identities matter to learning and quarantine. Do not wrap
        # named routes in a second candidate or consume another submission.
        names = []
        if represent.applicable(task):
            names.append('represent')
        if domain == 'term/dom_integers':
            names.append('shape')
        if domain in ('term/dom_sequences','term/dom_tuples'):
            names.append('meta')
        if any(not r.disabled for r in self.exchange.knowledge.methods('inquiry')):
            names.append('inquiry')
        names.sort(key=lambda name: -self.score(name))
        # Preserve proof replay and interventions explicitly selected by the caller.
        priority = {'cp70-hypersection'}
        if prefer_fold:
            priority.update(('invention','portfolio'))
        slot = max((i+1 for i,r in enumerate(routes) if r['name'] in priority), default=0)
        routes[slot:slot] = [dict(name=name, run=partial(self.attempt, name)) for name in names]

    def channel(self, name):
        return digest([name, self.signature])

    def history(self, name):
        return self.data['returns'].get(self.channel(name), ())

    def score(self, name):
        rows = self.history(name)
        return sum(ok for _,ok in rows)/(1+sum(work for work,_ in rows))

    def attempt(self, name, ctx, cap):
        if self.special is None:
            self.special = cap//2
        history = self.history(name)
        # Limit recent misses without ever eliminating a route. A productive
        # route can use half, a new one a third, a struggling one a sixth.
        divisor = 2 if self.score(name) else 6 if len(history) >= 3 else 3
        allowance = min(self.special, cap//divisor)
        self.receipt['decisions'].append(dict(name=name, cap=allowance, samples=len(history)))
        if not allowance:
            return dict(status='skipped', paid=0, reason='specialist reserve')
        if name=='represent':
            result = represent.attempt(ctx,self.exchange,allowance)
            self.special -= result['paid']
            return result
        plugin = hub.MissionPlugin(name, self.exchange.knowledge.native(name), prepared=(ctx['task'], self.task))
        trial = hub.UnifiedCoordinator([plugin]).solve(ctx['mission'], allowance, 1, job=self.job)
        self.special -= trial['work']
        row = trial['log'][0]
        trace = row['trace']
        result = dict(paid=trial['work'], ledger=trial['ledger'], evidence=trace.get('evidence', {}),
                      new_witnesses=row['new_witnesses'], new_objects=row['new_objects'])
        if trial['status']=='done':
            return dict(result, status='candidate', answer=trial['value'], kind='computed')
        result.update(status='no_candidate',reason=trace.get('reason') or trial['status'])
        if name=='shape':
            used = result['paid']
            room = min(self.special,cap-used)
            if self.transient:
                # Single jobs have no separate research allowance. Reserve at
                # least half the remaining specialist credit for exact replay.
                self.exchange.research = Meter(room//2)
                room -= self.exchange.research.cap
            self.exchange.repair_shape(ctx,result,room)
            if self.transient and self.exchange.research.paid:
                result['ledger']['shape/discovery'] = self.exchange.research.paid
                result['paid'] += self.exchange.research.paid
            self.special -= result['paid']-used
        return result

    def fold(self, ctx, program, cap):
        """Share probes across invention and portfolio without adding a second fold."""
        order = program[1]
        if order == 'forward' and any(o.kind == 'elimination_order' for o in self.job.objects):
            order = 'meta'
        plugin = hub.ProjectionPlugin(order, program[2]=='project', observation=ctx.get('observation'))
        supplied = list(ctx['state'].value('projection_book'))
        rules = self.hints + [rule for rule in supplied if rule not in self.hints]
        coordinator = hub.UnifiedCoordinator([plugin], rules)
        trial = coordinator.solve(ctx['task'], cap, 1, job=self.job)
        row = trial['log'][0]
        trace = row['trace']
        self.receipt['folded'].append(dict(work=trial['work'], status=row['status'],
            shared=trace.get('shared_examples',0), rejected=trace.get('shared_rejections',0),
            reused=trace.get('projection') in self.hints, supplied=trace.get('projection') in supplied,
            new=row['new_witnesses']))
        result = dict(status=row['status'], work=trial['work'], trace=trace)
        if row['status']=='done':
            result['value'] = trial['value']
            if 'projection' in trace:
                self.supplied = trace['projection'] in supplied
                self.checked = next(o for o in self.job.objects if o.kind=='projection_rule'
                                    and list(o.term)==trace['projection'] and o.verified)
        elif 'reason' in trace:
            result['reason'] = trace['reason']
        return result

    def finish(self, report, budget):
        trials = [(self.channel(r['name']),r['paid'],r.get('check')=='pass')
                  for r in report['routes'] if r['name'] in memory.CHANNELS and r.get('paid')]
        failed = any(r.get('check')=='fail' or r['status']=='error' for r in report['routes'])
        if self.task and not self.transient and not self.frozen and not failed and report['status'] != 'undecided':
            passed = next((r for r in report['routes'] if r.get('check')=='pass'), None)
            used = passed and (passed['name']=='portfolio' or
                               (passed['name']=='invention' and passed['evidence'].get('incumbent')))
            try:
                self.state['hub'], self.receipt['rule'] = memory.update(
                    self.data, self.task, self.job, trials, self.checked if used else None, self.io, supplied=self.supplied)
            except Exhausted:
                self.receipt['save_limit'] = True
        self.receipt['goals'] = self.exchange.finish(report,failed,persist=not self.transient)
        self.receipt.update(work=self.io.paid, ledger=dict(self.io.count),
                            witnesses=len(self.job.witnesses), objects=len(self.job.objects))
        report['hub'] = self.receipt
        report['paid'] += self.io.paid
        report['ledger']['hub/workspace'] = self.io.paid
        report['budget'] = budget
        if report['paid'] != sum(report['ledger'].values()) + report['boundary'].get('paid',0) or report['paid'] > budget:
            raise RuntimeError('unbalanced hub bill')
        return report


class StudyPlugin:
    """The native queue owns continuation state. The coordinator owns its slice."""
    def __init__(self,name,run_slice):
        self.name,self.run_slice = name,run_slice

    def run(self,task,arena,witnesses,objects,meter,library):
        receipt = self.run_slice(meter.cap)
        if receipt['work']!=sum(receipt['ledger'].values()) or not 0<=receipt['work']<=meter.cap:
            raise ValueError('invalid research receipt')
        for k,v in receipt['ledger'].items():
            meter.pay(k,v)
        return hub.PluginResult('progress' if receipt['work'] else 'skipped',trace=receipt)


def study_round(state,g,cap):
    """Offer pending queues a share before any single queue can consume the cap."""
    from shape import learn
    from inquiry import lab
    plugins = []
    if any(n['state'] not in ('answered','blocked') for n in g.nodes.values()):
        plugins.append(StudyPlugin('questions',g.run))
    if g.shape['pending']:
        plugins.append(StudyPlugin('shape',lambda limit: learn.study(g.shape,limit)))
    if state.get('research',{}).get('pending'):
        plugins.append(StudyPlugin('inquiry',lambda limit: lab.study(state['research'],limit)))
    if not plugins:
        return None
    report = hub.UnifiedCoordinator(plugins).solve(None,cap,1)
    return dict(work=report['work'],ledger=report['ledger'],queues=report['log'])
