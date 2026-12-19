"""CP43 evidence-driven revision of actual completion debts.

Profiles concern the next checked register, never a mathematical domain
or the existence of a proof. Alternate proof requests are the existing
scoped checked-return interface, with actual independently checked lifts.
Nonproof debts retain the exact task identity; no fabricated equivalence.
"""
from . import base_objects as O, completion_tasks as CT, dependent_build as DB
from . import scoped_proof as C, information_tasks as I, representation_tasks as RP
from . import construction as GC
from .program_kernel import Invalid

INFO='task/completion-information'
REP='task/completion-representation'
KINDS=(INFO,REP)
MAX_LIFTS=3
MAX_ORIGINS=3

def info_task(a,record):
    q,_,_=O.need(record,'task/result',3)
    return a.call(INFO,O.need(q,CT.KIND,3)[0],record)

def rep_task(a,record):
    q,_,_=O.need(record,'task/result',3)
    return a.call(REP,O.need(q,INFO,2)[0],record)

def parts(a,m,t,memo):
    anchor,r=O.need(t,t.op,2);q,_,p=DB.checked(r,memo)
    if t.op==INFO:
        if info_task(a,r) is not t or CT.checked(a,m,q,r,memo).args[2] is not a.symbol('bounded'):
            raise Invalid('feedback requires checked bounded completion')
    elif t.op==REP:
        if rep_task(a,r) is not t or binding(a,q,p) is not r.args[1]:raise Invalid('feedback representation source')
        parts(a,m,q,memo)
    else:raise Invalid('feedback task kind')
    return anchor,r

def lifts(a,m,anchor,debt,rows):
    # No domain vocabulary, inverse rule or supplied result. The same
    # checked-return contract used by ordinary contextual proof tasks.
    if debt.op!='task/prove':return ()
    g,c=C.goal_context(a,debt);given,_=C.parts(a,c);out=[]
    for r in rows:
        m.pay('feedback_lift_candidate');q=r.args[0]
        if q.op!='task/prove':continue
        h,d=C.goal_context(a,q)
        if d is not c or h is g or h in given or h.op=='term/const' or q is anchor:continue
        alt=C.return_task(a,debt,q)
        if alt not in out:out.append(alt)
        if len(out)>=MAX_LIFTS:break
    return tuple(out)

def information(a,m,t,memo):
    anchor,r=parts(a,m,t,memo);p=r.args[2];rows=p.args[1].args
    debt,_=O.need(p.args[3],'completion/debt',2)
    candidates=(debt,*lifts(a,m,anchor,debt,rows))
    if len(candidates)>I.MAX_BOUNDARY:raise Invalid('feedback coordinate cap')
    # A coordinate is the exact NEXT request, including a distinct
    # context-lift request where its lift is already checked. No future
    # register or claim of sufficiency for the entire service is assumed.
    n=1<<len(candidates);bits=0;routes=[]
    for i,q in enumerate(candidates):
        b=0
        for mask in range(n):
            m.pay('feedback_route_scenario')
            if mask&(1<<i):b|=1<<mask
        routes.append(b);bits|=b
    profile=I.goal_profile(a,m,r.args[0],candidates,bits)
    return a.call('evidence/completion-information',t,a.seq(*candidates),profile,a.seq(*(a.atom(x) for x in routes)))

def representation(a,m,t,memo):
    _,r=parts(a,m,t,memo);p=r.args[2]
    _,coords,profile,routes=O.need(p,'evidence/completion-information',4)
    vs=[]
    for mask in range(1<<len(coords.args)):
        v=0
        for i,b in enumerate(routes.args):
            m.pay('feedback_representation_scenario')
            if b.atom&(1<<mask):v|=1<<(i+1)
        vs.append(v|bool(v))
    return a.call('evidence/completion-representation',t,*RP.analyse(a,m,coords.args,tuple(vs),1))

def binding(a,t,p):
    O.need(p,'evidence/completion-information' if t.op==INFO else 'evidence/completion-representation',4 if t.op==INFO else 6)
    if p.args[0] is not t:raise Invalid('foreign completion profile')
    return a.call('result/completion-information' if t.op==INFO else 'result/completion-representation',p)

def compute(a,m,t,memo):
    return information(a,m,t,memo) if t.op==INFO else representation(a,m,t,memo)

def observed(a,t,edge):
    rule,payload,needs=O.need(edge,'agenda/edge',3)
    if C.goal_context(a,t)[1] is C.empty(a):
        from . import proof_rules as Q
        if rule.atom in Q.HEADS:return a.call('evidence/inference',t.args[0],rule,payload,a.seq(*(x.args[0] for x in needs.args)))
    return a.call('evidence/inference-scoped',t,rule,payload,needs)

def origin(a,m,t,edge,k,memo):
    q=CT.proof_interface(a,m,t,edge,k,memo)
    return a.call('feedback/origin',t,edge,a.atom(k),q)

def origin_parts(a,m,o,memo,frontier):
    t,edge,k,q=O.need(o,'feedback/origin',4)
    if type(k.atom) is not int or observed(a,t,edge) not in frontier.edges or origin(a,m,t,edge,k.atom,memo) is not o:
        raise Invalid('unadmitted feedback origin')
    return t,edge,k,q

def alternatives(a,m,o,source,info,rep,memo):
    t,edge,k,q=O.need(o,'feedback/origin',4);p=CT.checked(a,m,q,source,memo)
    iq,_,ip=DB.checked(info,memo);rq,_,rp=DB.checked(rep,memo)
    if iq is not info_task(a,source) or rq is not rep_task(a,info) or info.args[1] is not binding(a,iq,ip) or rep.args[1] is not binding(a,rq,rp):
        raise Invalid('feedback profile chain')
    rows=p.args[1].args;needs=edge.args[2].args
    k=len(rows)
    if not k<len(needs) or p.args[3].args[0] is not needs[k]:return ()
    # Reuse the exact checked-prefix receipts and all unchanged later
    # requests; revise only a request discriminated by the full vector
    # and belonging to the observed collective avoidance cut.
    questions={x.args[0]:x.args[2].atom for x in rp.args[4].args}
    cuts={x for f in ip.args[2].args[3].args for x in f.args}
    out=[]
    for alt in sorted(ip.args[1].args[1:],key=lambda x:-questions.get(x,0)):
        m.pay('feedback_revised_interface')
        if alt not in questions or alt not in cuts or C.claim_task(a,alt) is not needs[k]:continue
        out.append(CT.vector_interface(a,m,t,(*needs[:k],alt,*needs[k+1:]),rows,memo))
    return tuple(out)

def demand(a,anchor,q):
    return GC.request(a,anchor,(a.call('type/task-request'),),(q,),a.call('synth/type',a.call('type/result-of',q,a.call('type/object'))))

def acquired(a,d,r,memo):
    bound,v,_=DB.checked(r,memo)
    if bound is not d:raise Invalid('feedback foreign synthesis')
    definition,service=O.need(v,'result/synthesis',2)
    if DB.checked(service,memo)[0] is not GC.invocation(a,d,definition):raise Invalid('feedback foreign executor')
    rr,=O.need(service.args[1],'result/checked-service',1)
    GC.matches(a,d,rr,memo);return definition,rr

def close(a,m,o,record,memo):
    t,edge,k,q=O.need(o,'feedback/origin',4)
    bound,_,_=DB.checked(record,memo);p=CT.checked(a,m,bound,record,memo)
    if p.args[2] is not a.symbol('complete'):raise Invalid('feedback incomplete revision')
    rule,payload,needs=O.need(edge,'agenda/edge',3);rows=p.args[1].args
    if len(rows)!=len(needs.args) or rows[:k.atom]!=q.args[2].args:raise Invalid('feedback changed checked prefix')
    proofs=[]
    for want,row in zip(needs.args,rows):
        req,_,proof=DB.checked(row,memo)
        if C.claim_task(a,req) is not want:raise Invalid('feedback foreign returned claim')
        C.replay(a,m,req,proof);proofs.append(proof)
    proof=C.proof(a,t,rule.atom,payload.args,tuple(proofs))
    C.replay(a,m,t,proof);return proof
