"""A bounded, content-addressed AND graph. No Python callbacks in persisted
state. A failed or interrupted computation never releases a dependent node.
"""
from collections import Counter
from fractions import Fraction
from invention import digest, canonical
from openlab.machine import Fault, VM, size
from psolve import elementary as E, base_objects as B
from psolve.program_kernel import Invalid
from psolve.universal_discovery import Meter, Exhausted
from . import challenge, clock, coordinates, decisions, independent, obstructions, stability

LIMIT = 2048
KINDS = ('clock','coordinates','independent','repair','purchase',
         'challenge','conjecture','probe','apply','stability','decision','decide','separate','compute','inspect','cover','design',
         'contrast','experiment','reflect','compare','transfer','audit')
MODES = ('fixed-questions','recursive','adaptive','full','no-elementary')


class Waiting(Exception):
    pass


class Blocked(Exception):
    pass


def initial():
    return dict(version=1, nodes={}, serial=0, clock=0, stats={}, examples=[],
                controller=None, nominee=None, history=[], generation=0,
                audits={}, uses=0)


def check(d):
    if (type(d) is not dict or set(d)!=set(initial()) or d['version']!=1
            or len(d['nodes'])>LIMIT):
        raise ValueError('invalid question inventory')
    for key,n in d['nodes'].items():
        if (digest(n['spec']) != key or n['spec']['kind'] not in KINDS or
                n['state'] not in ('ready','waiting','blocked','answered','paused') or
                type(n['work']) is not int or n['work']<0 or
                any(k not in d['nodes'] for k in n['needs']) or
                (n['state']=='answered' and ('answer' not in n or
                 any(d['nodes'][k]['state']!='answered' for k in n['needs'])))):
            raise ValueError('invalid question or dangling dependency')
    pending={k:len(set(n['needs'])) for k,n in d['nodes'].items()}
    parents={k:[] for k in pending}
    for key,n in d['nodes'].items():
        for k in set(n['needs']):
            parents[k].append(key)
    ready=[k for k,v in pending.items() if not v]
    while ready:
        for k in parents[ready.pop()]:
            pending[k]-=1
            if not pending[k]:
                ready.append(k)
    if any(pending.values()):
        raise ValueError('cyclic question graph')
    try:
        for p in (d['controller'],d['nominee']):
            if p:
                size(p['program'])
    except (Fault,TypeError,KeyError):
        raise ValueError('invalid question policy') from None


def describe(d):
    return dict(states=dict(Counter(n['state'] for n in d['nodes'].values())),
                kinds=dict(Counter(n['spec']['kind'] for n in d['nodes'].values())),
                generation=d['generation'], controller=d['controller'], nominee=d['nominee'],
                history=d['history'], uses=d['uses'], stats=d['stats'], serial=d['serial'])


def b_value(v):
    if type(v) is dict:
        return [[k,b_value(x)] for k,x in sorted(v.items())]
    if type(v) is list:
        return [b_value(x) for x in v]
    if type(v) is bool:
        return int(v)
    return [] if v is None else v


def ask_spec(item):
    """Public requests never grant permission to install a strategy."""
    if type(item) is not dict or 'subject' not in item:
        raise ValueError('expected a question object with a subject')
    kind = item.get('kind')
    subject = item['subject']
    if len(canonical(item))>32000:
        raise ValueError('question too large')
    B.Arena().datum(subject)
    if kind=='repair':
        return obstructions.spec(item)
    if kind=='independent':
        return independent.spec(item)
    if kind=='coordinates':
        coordinates.validate(subject)
        return dict(kind=kind,subject=subject)
    if kind=='clock':
        return clock.spec(item)
    if kind=='challenge':
        return challenge.spec(item)
    if kind=='apply':
        name, args = item.get('name'), item.get('args')
        if type(name) is not str or type(args) is not list or not 1 <= len(args) <= 32:
            raise ValueError('expected a promoted numeric name and argument expressions')
        return dict(kind=kind,subject=subject,name=name,args=args)
    if kind=='stability':
        spec = stability.spec(item)
        if 'allow' in spec:
            spec['elementary'] = item.get('elementary',True) is True
        return spec
    if kind=='decision':
        rows = item.get('rows')
        decisions.validate(rows)
        return dict(kind=kind,subject=subject,rows=rows,elementary=item.get('elementary',True) is True)
    if kind=='compute':
        if 'expr' not in item:
            raise ValueError('missing expr')
        return dict(kind=kind,subject=subject,expr=item['expr'])
    if kind=='inspect':
        size(item.get('program'))
        size(b_value(subject))
        return dict(kind=kind,subject=subject,program=item['program'])
    raise ValueError('use clock, coordinates, independent, repair, challenge, apply, stability, decision, compute or inspect')


def compute(g,node,m):
    """Decompose a typed elementary expression into reusable subquestions."""
    s = node['spec']
    expr, subject = s['expr'], s['subject']
    if type(expr) in (int,bool):
        value = expr
    elif type(expr) is list and expr:
        op,*args = expr
        if op=='get':
            value = subject
            for k in args:
                m.pay('question_read')
                value = value[k]
            if type(value) not in (int,bool):
                raise Blocked('need a numeric or Boolean observation')
        elif op=='answer':
            key, = args
            if key not in g.nodes:
                raise Blocked('unknown question')
            value = g.all(node,[g.nodes[key]['spec']])[0]['value']
        else:
            if op not in E.SIGNATURES or len(args)!=len(E.SIGNATURES[op][0]):
                raise Blocked('unknown elementary expression')
            # Short-circuit only when the first operand settles the entire question.
            def question(x):
                return dict(kind='compute',subject=subject,expr=x)
            if op in ('and','or'):
                a = g.need(node,question(args[0]))['value']
                if type(a) is not bool:
                    raise Blocked('expected a Boolean')
                if a==(op=='or'):
                    return dict(value=a,skipped=1)
            parts = g.all(node,[question(x) for x in args])
            values = [v['value'] for v in parts]
            values = tuple(Fraction(*x) if type(x) is list else x for x in values)
            value = E.step(op,values,m)
    else:
        raise Blocked('malformed expression')
    if type(value) is Fraction:
        value = [value.numerator,value.denominator]
    if any(type(v) is int and v.bit_length()>2048 for v in (value if type(value) is list else [value])):
        raise Blocked('arithmetic size limit')
    return dict(value=value)


def apply_name(g, node, m):
    """Compile promoted V2 definitions only, with the original expansion limits."""
    import vocabulary
    import own_cases
    s = node['spec']
    m.pay('available_names',1+len(g.book['definitions']))
    if s['name'] not in vocabulary.available(g.book):
        raise Blocked('unknown or unpromoted operation')
    answers = g.all(node, [dict(kind='compute',subject=s['subject'],expr=x) for x in s['args']])
    a = B.Arena(m)
    values = [r['value'] for r in answers]
    args = [a.call('term/const',a.atom(Fraction(*v) if isinstance(v,list) else v)) for v in values]
    tree = vocabulary.compile_term(g.book, a, a.call(s['name'],*args), m)
    try:
        value = own_cases.Run(m).value(tree,{})
    except own_cases.Unsupported as err:
        raise Blocked(str(err)) from err
    if type(value) is Fraction:
        value = [value.numerator, value.denominator]
    if any(v.bit_length()>2048 for v in (value if type(value) is list else [value])):
        raise Blocked('arithmetic size limit')
    return dict(value=value, operation=s['name'])


class Graph:
    def __init__(self,d,shape,mode,book=None):
        self.book = book or dict(definitions={},slots={},recall={})
        self.d, self.nodes, self.shape, self.mode = d,d['nodes'],shape,mode
        self.events = []
        self.m = None

    def add(self,spec,root=False):
        token = digest(spec)
        if self.m:
            self.m.pay('question_identity',1+len(canonical(spec))//32)
        if token in self.nodes:
            if root:
                self.nodes[token]['root']=True
            return token
        if len(self.nodes)>=LIMIT:
            raise Blocked('question capacity reached')
        self.d['serial']+=1
        self.nodes[token] = dict(spec=spec,state='ready',serial=self.d['serial'],
                                born=self.d['clock'],root=root,needs=[],work=0,attempts=0)
        return token

    def need(self,node,spec):
        return self.all(node,[spec])[0]

    def all(self,node,specs):
        answers = []
        for spec in specs:
            key = self.add(spec)
            if key not in node['needs']:
                stack, seen = [key],set()
                while stack:
                    k=stack.pop()
                    if k in seen:
                        continue
                    self.m.pay('dependency_check')
                    seen.add(k)
                    if self.nodes[k] is node:
                        raise Blocked('dependency cycle')
                    stack.extend(self.nodes[k]['needs'])
                node['needs'].append(key)
            child = self.nodes[key]
            if child['state']=='blocked':
                raise Blocked('blocked child '+key)
            if child['state']=='answered':
                answers.append(child['answer'])
        if len(answers)!=len(specs):
            raise Waiting
        return answers

    def step(self,node,m):
        spec = node['spec']
        kind = spec['kind']
        if kind in ('repair','purchase'):
            return obstructions.dispatch(self,node,m)
        if kind=='independent':
            return independent.solve(spec['subject'],spec['pruning'],m)
        if kind=='coordinates':
            return coordinates.solve(spec['subject'],m)
        if kind=='clock':
            return clock.dispatch(self,node,m)
        if kind in ('challenge','conjecture','probe'):
            return challenge.dispatch(self,node,m)
        if kind=='apply':
            return apply_name(self,node,m)
        if kind=='stability':
            return stability.dispatch(self,node,m)
        if kind in ('decision','decide','separate'):
            return decisions.dispatch(self,node,m)
        if kind=='compute':
            return compute(self,node,m)
        if kind=='inspect':
            subject = b_value(spec['subject'])
            # A program can emit questions about its own observations and
            # consult their replies. Requests are restricted to the public DSL.
            def request(msg):
                tag,*args = msg
                if tag=='compute':
                    expr,=args
                    item=dict(kind=tag,subject=spec['subject'],expr=expr)
                elif tag=='inspect':
                    data,program=args
                    item=dict(kind=tag,subject=data,program=program)
                elif tag=='decision':
                    data,rows=args
                    item=dict(kind=tag,subject=data,rows=[dict(x=x,allow=a) for x,a in rows],
                              elementary=self.mode!='no-elementary')
                else:
                    raise Fault()
                reply=self.need(node,ask_spec(item))
                if tag=='decision':
                    return reply.get('program',[])
                return b_value(reply['value'])
            value = VM(m,32000,request).run(spec['program'],{'$subject':subject,'$self':spec['program']})
            size(value)
            return dict(value=value)
        from . import scientist
        return scientist.dispatch(self,node,m)

    def choose(self,m,skip):
        self.d['clock']+=1
        clock = self.d['clock']
        choices = []
        demand = Counter()
        for n in self.nodes.values():
            if n['state']=='waiting':
                demand.update(n['needs'])
        m.pay('schedule_graph',1+len(self.nodes)//8)
        for key,n in self.nodes.items():
            if key in skip or n['state'] in ('answered','blocked'):
                continue
            if n['state']=='waiting' and not all(self.nodes[k]['state'] in ('answered','blocked')
                                                 for k in n['needs']):
                continue
            kind=n['spec']['kind']
            stat=self.d['stats'].get(kind, {})
            gain=0
            if self.mode in ('adaptive','full','no-elementary'):
                gain=min(12,(600*stat.get('released',0)+100*stat.get('closed',0))//(1+stat.get('work',0)))
            # Age dominates bounded reward eventually, so isolated work can run.
            score=clock-n['born']+gain+min(8,demand[key]*2)
            if clock%8==0:
                score=0
            choices.append((-score,n['serial'],key))
        return min(choices)[2] if choices else None

    def run(self,cap):
        self.events=[]
        m = self.m = Meter(cap)
        skipped=set()
        try:
            while m.paid<cap:
                key=self.choose(m,skipped)
                if not key:
                    break
                n=self.nodes[key]
                start=m.paid
                kind=n['spec']['kind']
                n['attempts']+=1
                try:
                    m.pay('question_step')
                    answer=self.step(n,m)
                    n.update(state='answered',answer=answer)
                except Waiting:
                    n['state']='waiting'
                except Exhausted:
                    n['state']='paused'
                    skipped.add(key)
                except (Blocked,Fault,Invalid,ValueError,KeyError,TypeError,IndexError,ArithmeticError,RecursionError) as exc:
                    n.update(state='blocked',reason=str(exc)[:160] or type(exc).__name__)
                work=m.paid-start
                n['work']+=work
                s=self.d['stats'].setdefault(kind,dict(work=0,closed=0,released=0))
                s['work']+=work
                s['closed']+=int(n['state']=='answered')
                if n['state']=='answered':
                    s['released']+=sum(1 for parent in self.nodes.values()
                        if parent['state']=='waiting' and key in parent['needs'] and
                        all(self.nodes[k]['state']=='answered' for k in parent['needs']))
                self.events.append(dict(key=key,kind=kind,state=n['state'],work=work))
        except Exhausted:
            pass
        finally:
            self.m=None
        return dict(work=m.paid,ledger=dict(m.count),events=self.events,
                    generation=self.d['generation'])
