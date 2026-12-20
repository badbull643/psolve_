"""Turn a failed cover into executable questions and ask which questions helped.

A position is useful if it falsifies a candidate shift. Success on a probe
never settles a job. Only kernel.attempt can certify an entire partition.
"""
import ast
from invention import digest
from openlab.machine import VM, size
from psolve import elementary as E
from psolve.universal_discovery import Exhausted
from shape import kernel, learn, programs
from .graph import Blocked


def features(r):
    p = r['coefficients']
    return [len(p)-1, int(r['start']==0), int(p[0]==0), int(p[1]==0)]


def observe(r, i, m):
    v = 0
    for c in reversed(r['coefficients']):
        v = E.step('add',(E.step('mul',(v,i),m),c),m)
    m.pay('residue')
    return v % r['d']


def experiment(r, site, m):
    """Find the first shift not distinguished by this measurement."""
    y = observe(r,site,m)
    for k in range(1,min(129,r['length']-site)):
        if y==observe(r,site+k,m):
            return dict(shift=k,site=site,reads=k+1)
    return dict(shift=None,site=site,reads=min(129,r['length']-site))


def contrast(r, k, m):
    """P(t+k)-P(t) has degree at most degree(P)-1. Consecutive zeros
    modulo d imply all further zeros by the finite-difference recurrence.
    The full cover still requires the kernel's stronger coefficient test.
    """
    n = min(r['length']-k, len(r['coefficients'])-1)
    for i in range(n):
        a,b = observe(r,i,m),observe(r,i+k,m)
        if a!=b:
            return dict(witness=i, pair=[i,i+k], values=[a,b])
    return dict(witness=None, checked=n)


def measure(r, first, m, fixed=False):
    """Replay a candidate question order independently, charging all queries.
    Group witnesses accumulate until every smaller shift has a refutation.
    """
    pos = [first]
    evidence = []
    if not 0<=first<len(r['coefficients'])-1:
        first = 0
        pos = [0]
    for k in range(1,min(129,r['length'])):
        if any(i+k>=r['length'] or observe(r,i,m)!=observe(r,i+k,m) for i in pos):
            continue
        counter = contrast(r,k,m)
        if counter['witness'] is None:
            return dict(sites=pos,shift=k,conflicts=evidence)
        if fixed:
            break
        pos.append(counter['witness'])
        evidence.append(dict(shift=k,**counter))
    return dict(sites=pos,shift=None,conflicts=evidence)


def instruction(sites,degree):
    """Try the learned positions first. A positive match may be an alias
    on a new cell, so only then check the remaining difference witnesses.
    A mismatch continues the scan before spending work on any partition.
    """
    order=sites+[i for i in range(degree) if i not in sites]
    mismatch=0
    for i in reversed(order):
        index=['+','$acc',i]
        check=['=',['request',i],['request',index]]
        # In a short overlap, test only positions common to both windows.
        if i:
            check=['if',['<',index,'$length'],check,1]
        mismatch=['if',check,mismatch,1]
    loop=['while',1,['if',['<','$acc',129],mismatch,0],['+','$acc',1]]
    return ['list','stride',['if',['<','$length',129],'$length',loop]]


def pick(controller, r, m):
    if not controller:
        return 0
    result = VM(m,8000).run(controller['program'],{'$x':features(r)})
    return result if type(result) is int and 0<=result<r['degree'] else 0


def plan(g,node,m):
    s=node['spec']
    r=s['residual']
    if 'first' not in node:
        node['first']=pick(s.get('controller'),r,m)
        if s.get('controller'):
            g.d['uses']+=1
    first=node['first']
    # Split a possible alias into a measurement and a continuation question.
    row=g.need(node,dict(kind='experiment',residual=r,site=first))
    k=row['shift']
    if not k:
        return dict(reason='no repeat within the observation window')
    counter=g.need(node,dict(kind='contrast',residual=r,shift=k))
    if counter['witness'] is None:
        return dict(sites=[first],shift=k,conflicts=[])
    if s['fixed']:
        return dict(reason='first repeat refuted',conflict=counter)
    if 'sites' not in node:
        node.update(sites=[first,counter['witness']],conflicts=[dict(shift=k,**counter)])
    k=node.get('cursor',k)
    while k<min(128,r['length']-1):
        node['cursor']=k
        k+=1
        if any(i+k>=r['length'] or observe(r,i,m)!=observe(r,i+k,m) for i in node['sites']):
            continue
        reply=g.need(node,dict(kind='contrast',residual=r,shift=k))
        if reply['witness'] is None:
            return dict(sites=node['sites'],shift=k,conflicts=node['conflicts'])
        node['sites'].append(reply['witness'])
        node['conflicts'].append(dict(shift=k,**reply))
        node['cursor']=k
    return dict(reason='no validated recurrence within the stride cap')


def replay(mission, policy, m):
    available = m.cap-m.paid
    trial=kernel.attempt(mission,policy,min(50000,available),explain=True)
    m.pay('question_replay',trial['paid'])
    if trial.get('reason')=='shape budget' and available<=50000:
        raise Exhausted
    return trial


def retain(g,policy,s,steps):
    d=g.shape
    key=digest(policy)
    if key not in d['methods']:
        if len(d['methods'])>=learn.LIMIT:
            old=min(d['methods'],key=lambda k:(d['methods'][k]['uses'],d['methods'][k]['serial']))
            del d['methods'][old]
        d['serial']+=1
        d['methods'][key]=dict(program=policy,source=s['task'],uses=0,disabled=False,
             serial=d['serial'],scope=sorted({step['op'] for step in steps}),donor=None,
             generator=digest(s.get('controller')),generation=d['generation'],
             question=digest(s),question_generation=s['generation'],
             trigger=[steps[0]['op'],steps[0]['degree']])
    return key


def cover(g,node,m):
    s=node['spec']
    mission=s['mission']
    policy=node.get('policy',programs.DIRECT)
    steps=node.setdefault('steps',[])
    # Resume from a saved failed cell instead of repaying a completed trial.
    while True:
        if 'residual' not in node:
            run=replay(mission,policy,m)
            ev=run['evidence']
            if ev.get('task')!=s['task']:
                raise Blocked('statement identity mismatch')
            if run['status']=='candidate':
                if not steps:
                    return dict(covered=True)
                # Certify before naming. Later use must recompute the cover.
                m.pay('question_name',size(policy))
                name=retain(g,policy,s,steps)
                g.shape['pending'].pop(s['task'],None)
                return dict(method=name,cells=ev['cells'],covered=ev['covered'],steps=steps)
            r=ev.get('residual')
            if not r or not r['d'] or r['degree']==0:
                raise Blocked(run['reason'])
            if any(x['op']==r['op'] and x['degree']==r['degree'] for x in steps):
                raise Blocked('partition did not close this obstruction')
            node['residual']=r
        r=node['residual']
        design=dict(kind='design',residual=r,controller=s.get('controller'),fixed=s['fixed'])
        info=g.need(node,design)
        if not info.get('shift') or info['shift']<2:
            raise Blocked(info.get('reason','degenerate shift'))
        action=instruction(info['sites'],r['degree'])
        match=['if',['=','$op',r['op']],['=','$degree',r['degree']],0]
        updated=['if',match,action,policy]
        m.pay('question_compile',size(updated))
        if s['reflect']:
            g.add(dict(kind='reflect',subject=digest(design),task=s['task'],
                       mission=mission,base=policy,
                       residual=r,sites=info['sites'],elementary=s['elementary']),True)
        steps.append(dict(op=r['op'],degree=r['degree'],design=digest(design),sites=info['sites']))
        node['policy']=policy=updated
        del node['residual']


def compare(g,node,m):
    """Compare measurement generators on a new statement, never a reference."""
    s=node['spec']
    results=[]
    for candidate in (s['parent'],s['child']):
        start=m.paid
        first=pick(candidate,s['residual'],m)
        plan=measure(s['residual'],first,m)
        search=m.paid-start
        row=dict(first=first,measurement=search,shift=plan['shift'],sites=plan['sites'])
        if plan['shift']:
            r=s['residual']
            match=['if',['=','$op',r['op']],['=','$degree',r['degree']],0]
            program=['if',match,instruction(plan['sites'],r['degree']),s['base']]
            trial=replay(s['mission'],program,m)
            row.update(covered=trial['status']=='candidate',application=trial['paid'])
        results.append(dict(row,work=m.paid-start))
    old,new=results
    return dict(parent=old,child=new,prefer=bool(new.get('covered') and
                (not old.get('covered') or (new['shift']==old['shift'] and new['work']<old['work']))))


def reflect(g,node,m):
    """Turn metered alternatives into a question about the researcher.
    Learn a decision tree over structural features. Only deploy prospectively.
    """
    s=node['spec']
    d=g.d
    r=s['residual']
    if 'comparison' not in node:
        child=d['nominee']
        if child and s['task'] not in child['sources'] and digest(r) not in child['residuals']:
            node['comparison']=dict(kind='compare',parent=d['controller'],child=child,residual=r,
                                    mission=s['mission'],base=s['base'])
        else:
            node['comparison']=None
    contest=node['comparison']
    if contest and 'verdict' not in node:
        reply=g.need(node,contest)
        if contest['parent']==d['controller'] and contest['child']==d['nominee']:
            if reply['prefer']:
                d['generation']+=1
                d['controller']=contest['child']
                change=dict(generation=d['generation'],task=s['task'],question=digest(contest),
                            program=d['controller']['program'],**reply)
                d['history']=(d['history']+[change])[-32:]
            d['nominee']=None
        node['verdict']=reply
    if 'examples' not in node:
        choices=[]
        for i in range(r['degree']):
            start=m.paid
            result=measure(r,i,m)
            if result['shift']:
                choices.append((m.paid-start,i))
        if not choices:
            raise Blocked('no comparable measurement')
        best=min(choices)[0]
        row=dict(x=features(r),allow=[i for cost,i in choices if cost==best])
        node['examples']=(d['examples']+[dict(row=row,task=s['task'],residual=digest(r))])[-24:]
        node['costs']=choices
    examples=node['examples']
    decision=g.need(node,dict(kind='decision',subject='first distinguishing observation',
                            rows=[x['row'] for x in examples],elementary=s['elementary']))
    # Merge concurrent observations by identity, never clobber newer rows.
    for ex in examples:
        if ex not in d['examples']:
            d['examples']=(d['examples']+[ex])[-24:]
    out=dict(costs=node['costs'],verdict=node.get('verdict'))
    if 'program' in decision:
        p=decision['program']
        if p!= (d['controller'] or {}).get('program') and p!=['quote',0]:
            d['nominee']=dict(program=p,sources=[x['task'] for x in examples],
                              residuals=[x['residual'] for x in examples])
            out['nominate']=p
    else:
        out['unresolved']=decision
    return out


def dispatch(g,node,m):
    s=node['spec']
    k=s['kind']
    if k=='transfer':
        return transfer(g,node,m)
    if k=='audit':
        return audit(g,node,m)
    if k=='experiment':
        return experiment(s['residual'],s['site'],m)
    if k=='contrast':
        return contrast(s['residual'],s['shift'],m)
    if k=='design':
        return plan(g,node,m)
    if k=='cover':
        return cover(g,node,m)
    if k=='compare':
        return compare(g,node,m)
    if k=='reflect':
        return reflect(g,node,m)
    raise Blocked('unknown question kind')


def goal(g,mission,task):
    reflect = g.mode in ('full','no-elementary')
    return dict(kind='cover',mission=mission,task=task,
                controller=g.d['controller'] if reflect else None,
                generation=g.d['generation'] if reflect else 0,
                fixed=g.mode=='fixed-questions',reflect=reflect,
                elementary=g.mode!='no-elementary')


def transfer(g,node,m):
    """Can all decisions still be made if this observation is hidden?"""
    s=node['spec']
    original=g.nodes[s['subject']]['spec']
    m.pay('mask_feature',len(original['rows']))
    rows=[]
    for r in original['rows']:
        x=r['x'][:]
        x[s['index']]=0
        rows.append(dict(x=x,allow=r['allow']))
    result=g.need(node,dict(kind='decide',rows=rows,elementary=original['elementary']))
    return dict(necessary=bool(result.get('impossible')),result=result)


def audit(g,node,m):
    """Shift an interval and ask whether the discovered method still works."""
    s=node['spec']
    source=g.nodes[s['source']]
    mission=dict(source['spec']['mission'])
    if 'trial' not in node:
        m.pay('challenge',len(mission['term']))
        tree=ast.parse(mission['term'],mode='eval')
        domain=tree.body.args[1]
        if not isinstance(domain,ast.Call) or getattr(domain.func,'id',None)!='integers':
            raise Blocked('no simple domain')
        domain.args[0]=ast.BinOp(domain.args[0],ast.Add(),ast.Constant(s['offset']))
        mission['term']=ast.unparse(tree)
        method=g.shape['methods'].get(s['method'])
        if not method or method['disabled']:
            raise Blocked('retired method')
        row=replay(mission,method['program'],m)
        ev=row['evidence']
        if 'task' not in ev or ev['task']==source['spec']['task']:
            raise Blocked('no distinct case')
        node['trial']=dict(task=ev['task'],covered=row['status']=='candidate',mission=mission)
        if not node['trial']['covered']:
            node['repair']=goal(g,mission,ev['task'])
    if 'repair' in node:
        return dict(node['trial'],repair=g.need(node,node['repair']))
    return node['trial']


def generate(g):
    """One new investigation per idle study round, bounded per source."""
    options=[]
    for key,n in g.nodes.items():
        if n['state']!='answered':
            continue
        s=n['spec']
        a=n['answer']
        count=g.d['audits'].get(key,0)
        if s['kind']=='decision' and 'program' in a and count<len(s['rows'][0]['x']):
            new=dict(kind='transfer',subject=key,index=count)
        elif s['kind']=='cover' and 'method' in a and count<4:
            new=dict(kind='audit',source=key,method=a['method'],offset=count+1)
        else:
            continue
        options.append((count,n['serial'],key,new))
    if options:
        count,_,key,spec=min(options)
        token=g.add(spec,True)
        g.d['audits'][key]=count+1
        return token
