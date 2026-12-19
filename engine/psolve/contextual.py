"""V175 FactContext, linked steps and replay (truth-preserving V116 rules only).
No arithmetic equivalence, bound, domain evaluation, or assumed theorem.
Conditional conclusions are never presented as unconditional worker proofs.
"""
from dataclasses import dataclass
from collections import defaultdict,deque
import json,time
from . import reasoning as R, terms as T
RULES=frozenset(('conjunct','unname','instantiate_one'))

@dataclass(frozen=True, eq=False)
class FactContext:
    """Conditional sequent with explicitly supplied symbolic premises.

    No numeric evaluator decides these assumptions. A proof only establishes
    a consequence under them, even for unbounded universal domains. Optional
    numeric_symbols declares free var/param atoms to range over exact rationals;
    arithmetic replay requires these sort assumptions explicitly.
    """
    premises: tuple
    # Explicit sort assumptions: named free atoms range over exact rationals.
    numeric_symbols: tuple=()

    @property
    def assumptions(self): return self.premises

    def validate(self):
        if type(self.premises) is not tuple:
            raise ValueError('premise tuple required')
        for t in self.premises:
            if not isinstance(t,T.Node) or t.op not in ('and','or','not','eq','ne','lt','le','forall','exists','member','named','const'):
                raise ValueError('requires statement premises')
            if t.op=='const' and type(t.args[0]) is not bool: raise ValueError('non-Boolean premise')
            R.encode(t)
        params={u.args[0] for t in self.premises for u in T.walk(t) if u.op=='param'}
        vs={u.args[0] for t in self.premises for u in T.walk(t) if u.op=='var'}
        if params & vs: raise ValueError('mixed variable/parameter name')
        if type(self.numeric_symbols) is not tuple or any(type(x) is not tuple or len(x)!=2 or x[0] not in ('var','param') or type(x[1]) is not str or not x[1] for x in self.numeric_symbols):
            raise ValueError('invalid exact-rational symbol declaration')
        if len(set(self.numeric_symbols))!=len(self.numeric_symbols): raise ValueError('duplicate sort declaration')
        declared_vars={n for op,n in self.numeric_symbols if op=='var'}
        declared_params={n for op,n in self.numeric_symbols if op=='param'}
        if (vs|declared_vars)&(params|declared_params): raise ValueError('mixed variable/parameter sort declaration')

    def to_data(self):
        data=dict(kind='fact_context',premises=R.encode(self.premises))
        if self.numeric_symbols: data['numeric_symbols']=R.encode(self.numeric_symbols)
        return data

    @classmethod
    def from_data(cls,d):
        if d['kind']!='fact_context': raise ValueError('not a fact context')
        c=cls(R.decode(d['premises']),R.decode(d['numeric_symbols']) if 'numeric_symbols' in d else ()); c.validate(); return c

@dataclass(frozen=True, eq=False)
class Step:
    """A reified rule application; premise indices are part of its proof."""
    operation: str
    source: int | None
    arguments: tuple
    premises: tuple

    def to_data(self):
        return dict(operation=self.operation, source=self.source,
                    arguments=R.encode(self.arguments), premises=list(self.premises))

    @classmethod
    def from_data(cls, d):
        return cls(d['operation'],d['source'],R.decode(d['arguments']),tuple(d['premises']))

def checked_step(obligation,facts,step):
    """The existing kernel check, factored for append-only proof stores."""
    if step.operation not in RULES or type(step.source) is not int or not 0 <= step.source < len(facts):
        raise ValueError('invalid proof step')
    proof = R.apply(step.operation, facts[step.source], *step.arguments)
    if len(proof.premises) != len(step.premises) or not step.premises or step.premises[0] != step.source:
        raise ValueError('missing premise')
    for term, i in zip(proof.premises, step.premises):
        if type(i) is not int or not 0 <= i < len(facts) or not R.same(term, facts[i]):
            raise ValueError('unsupported premise')
    return proof.conclusion

def replay(obligation, steps):
    obligation.validate()
    facts=list(obligation.assumptions)
    for step in steps:facts.append(checked_step(obligation,facts,step))
    return facts

@dataclass(frozen=True, eq=False)
class Program:
    obligation: FactContext
    steps: tuple
    result: int

    def to_data(self):
        return dict(obligation=self.obligation.to_data(), steps=[s.to_data() for s in self.steps], result=self.result)

    @classmethod
    def from_data(cls,d):
        return cls(FactContext.from_data(d['obligation']),tuple(Step.from_data(s) for s in d['steps']),d['result'])

    def run(self):
        facts = replay(self.obligation, self.steps)
        if type(self.result) is not int or not 0 <= self.result < len(facts):
            raise ValueError('bad result index')
        return facts[self.result]


def key(value):
    return json.dumps(R.encode(value), separators=(',', ':'), sort_keys=True)

class ProofSpace:
    """V175 exact forward chaining over explicit facts and linked universal/member premises; no finite carrier evaluation."""
    def __init__(self, obligation, max_facts=512, max_actions=4096, max_nodes=256, deadline=None, enabled=RULES, blocked=()):
        obligation.validate()
        self.obligation = obligation
        self.enabled = frozenset(enabled)
        if not self.enabled <= RULES: raise ValueError('unknown enabled rules')
        blocked_keys = {key(t) for t in blocked}
        self.facts = list(obligation.assumptions)
        if any(key(t) in blocked_keys for t in self.facts):
            raise ValueError('blocking a context assumption is not supported')
        self.steps = []
        self.actions = 0
        self.status = 'saturated_in_grammar'
        self.skipped = 0
        seen = {key(f):i for i,f in enumerate(self.facts)}
        members, universals = defaultdict(list), defaultdict(list)
        q = deque(range(len(self.facts)))

        def add(op, src, args, premises):
            if op not in self.enabled: return
            if self.actions >= max_actions or len(self.facts) >= max_facts:
                self.status = 'budget_exhausted'; return
            if deadline is not None and time.time() > deadline:
                self.status = 'budget_exhausted'; return
            self.actions += 1
            d = R.apply(op,self.facts[src],*args)
            if len(d.premises) != len(premises) or any(not R.same(p,self.facts[i]) for p,i in zip(d.premises,premises)):
                raise ValueError('invalid generated premise')
            if sum(1 for _ in T.walk(d.conclusion)) > max_nodes:
                self.skipped += 1
                return
            k = key(d.conclusion)
            if k in seen or k in blocked_keys: return
            i = len(self.facts); seen[k] = i
            self.facts.append(d.conclusion)
            self.steps.append(Step(op,src,args,premises))
            q.append(i)

        def instantiate(u,m):
            add('instantiate_one',u,(self.facts[m].args[0],),(u,m))

        while q and self.status != 'budget_exhausted':
            if deadline is not None and time.time() > deadline:
                self.status = 'budget_exhausted'; break
            i = q.popleft(); f = self.facts[i]
            if f.op == 'and':
                for j in (0,1): add('conjunct',i,(j,),(i,))
            elif f.op == 'named':
                add('unname',i,(),(i,))
            elif f.op == 'forall':
                k = key(f.args[1]); universals[k].append(i)
                for m in members[k]:
                    instantiate(i,m)
                    if self.status == 'budget_exhausted': break
            elif f.op == 'member':
                k = key(f.args[1]); members[k].append(i)
                for u in universals[k]:
                    instantiate(u,i)
                    if self.status == 'budget_exhausted': break
        self.blocked_universals = sum(len(us) for k,us in universals.items() if not members[k])
        if self.skipped and self.status == 'saturated_in_grammar':
            self.status = 'budget_exhausted'

    def program(self,i):
        """Extract just the dependency DAG of a fact; no irrelevant proof search."""
        n = len(self.obligation.assumptions)
        todo = [i]; needed = set()
        while todo:
            j = todo.pop()
            if j < n or j in needed: continue
            needed.add(j); todo.extend(self.steps[j-n].premises)
        mapping = {j:j for j in range(n)}; steps = []
        for j in sorted(needed):
            st = self.steps[j-n]
            mapping[j] = n+len(steps)
            steps.append(Step(st.operation,mapping[st.source],st.arguments,tuple(mapping[p] for p in st.premises)))
        return Program(self.obligation,tuple(steps),mapping[i])
