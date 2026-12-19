"""V210 lexical/task object plumbing only. No inherited checker."""
from . import base_objects as B, mission as M, reasoning as R
from .program_kernel import Invalid

def req(a,o,*xs):return a.call('task/'+o,*xs)


def proof(a,t,o,*xs):return a.call('proof',t,a.call('proof/'+o,*xs))


def declare(a,vs):return a.datum(tuple(sorted(vs)))


def freeze_params(a,t,ps):
    if t.op=='term/param':
        if len(t.args)!=1 or t.args[0].atom not in ps:raise Invalid('parameter binding')
        return a.call('term/const',a.datum(ps[t.args[0].atom]))
    if t.op=='term/const' or t.op=='term/var':return t
    if t.kind!='apply' or not t.op.startswith('term/'):raise Invalid('term representation')
    return a.call(t.op,*(freeze_params(a,x,ps) for x in t.args))


def mission_task(a,d):
    d=M.normalize(d)
    if d['kind']=='construct':return req(a,'construct',a.datum(d))
    return req(a,'evaluate',a.term(R.decode(d['term'])),a.datum(d['parameters']))


def mission(a,t):
    if t.op=='task/construct':return M.normalize(a.value(B.need(t,t.op,1)[0]))
    x,p=B.need(t,'task/evaluate',2)
    return M.normalize(dict(schema=M.SCHEMA,kind='evaluate',parameters=a.value(p),term=R.encode(a.to_term(x))))

