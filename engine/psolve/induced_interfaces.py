"""CP49: source-derived structural projection executables and bounded induction.

The source compiler aligns actual constructor projections to actual checked
forward reduction sites. Dispatch executes learned child-selection programs;
it does not call the CP46 coordinate adapter or CP48 flow/path planner.
A single missing local interface may compete via the existing typed grammar
and observed proof controls; the original checked root decides admission.
The typed existential demand, linear binary projection grammar and unary
proof interpreter are still supplied. Nothing here evaluates arithmetic.
"""
from . import base_objects as O, goal_construction as GD, scoped_proof as C
from . import proof_rules as Q, proof_transfer as PT
from .program_kernel import Invalid

MAX_VISITS=128
MAX_LAYERS=3
MAX_PLANS=16
PROBE_CREDIT=4096
BUNDLE='definition/induced-bundle'
FRAGMENT='definition/induced-fragment'


def sites(m,root,needle):
    todo=[((),root)];hits=[];n=0
    while todo:
        path,node=todo.pop();n+=1;m.pay('induction_site')
        if n>MAX_VISITS or len(path)>GD.MAX_DEPTH:raise Invalid('induction site cap')
        if node is needle:hits.append(path);continue
        if node.kind=='apply':
            todo.extend(((*path,i),x) for i,x in reversed(tuple(enumerate(node.args))) if x.kind=='apply')
    return tuple(hits)


def selector(a,i):
    return a.call('choice/project',a.datum((i+1,)))


def projector(a,node,open_i,closed_i):
    if node.kind!='apply' or len(node.args)!=2 or sorted((open_i,closed_i))!=[0,1]:
        raise Invalid('induction binary projector')
    return a.call('definition/interface-projector',node.children[0],a.atom(len(node.args)),selector(a,open_i),selector(a,closed_i))


def project(a,m,prog,node):
    head,arity,left,right=O.need(prog,'definition/interface-projector',4)
    if node.kind!='apply' or node.children[0] is not head or len(node.args)!=arity.atom or arity.atom!=2:
        raise Invalid('induction projector guard')
    out=[]
    for code in (left,right):
        raw,=O.need(code,'choice/project',1)
        p=a.value(raw)
        if type(p) is not tuple or len(p)!=1 or type(p[0]) is not int or p[0] not in (1,2):raise Invalid('induction selector')
        m.pay('induction_project')
        out.append((p[0]-1,GD.at(node,p)))
    if out[0][0]==out[1][0]:raise Invalid('induction repeated selector')
    return tuple(out)


def admitted_projection(a,seeds,out,path):
    raw=a.datum((3,*(i+1 for i in path)))
    if a.call('goal/source',raw,out) not in seeds:raise Invalid('induction unbound projection')
    return a.call('choice/project',raw)


def production(grammar,out,h):
    return any(p.args[1] is h and p.args[2].args==(out,out) and p.args[3] is out for p in grammar)


def compile_origin(a,m,e):
    if e.op not in ('definition/choice-origin-single','definition/choice-origin-induced'):return None
    rule,program,p,use=O.need(e,e.op,4)
    g,pr,pl,cs=O.need(p,'proof/step',4)
    if pr is not rule or len(pl.args)!=1 or len(cs.args)!=2:raise Invalid('induction source root')
    t=C.task(a,g);base=GD.proof_demand(a,m,t)
    if base is None:return None
    source,seeds,grammar,out=GD.parts(a,m,base);focus,_,body=source.args
    k,children=O.need(program.args[1],'choice/make',2)
    if k is not a.symbol('tuple') or len(children.args)!=1:raise Invalid('induction construction wrapper')
    code=children.args[0];w=pl.args[0]
    if GD.verify_code(a,m,base,code,revision=True) is not w:raise Invalid('induction source witness')
    mr,mo,ml=PT.chain(a,m,cs.args[0]);br,bo,bl=PT.chain(a,m,cs.args[1])
    if () not in br:raise Invalid('induction root reduction')
    member=cs.args[0].args[0];mh=sites(m,member,w);bh=sites(m,cs.args[1].args[0],w)
    fh=sites(m,body,focus)
    if len(mh)!=1 or len(bh)!=1 or fh!=bh:raise Invalid('induction ambiguous source binding')
    hole=fh[0];mp=mh[0];relation=br[()].args[0]
    if not 2<=len(hole)<=MAX_LAYERS+1:raise Invalid('induction source depth')
    if relation.kind!='apply' or member.kind!='apply' or relation.children[0] is not body.children[0]:raise Invalid('induction relation')
    contract=a.call('fragment/contract',rule,relation.children[0],a.atom(len(relation.args)),out,member.children[0],a.datum(mp),ml.args[1],br[()].args[1],bl.args[1])
    # Learn the ordered source sites FROM the checked forward proof, not
    # from a prescribed path decomposition on the problem.
    local=tuple(path for path in bo if path and len(path)<len(hole) and hole[:len(path)]==path)
    if len(local)!=len(hole)-1:raise Invalid('induction incomplete source graph')
    if local!=tuple(hole[:i] for i in range(len(hole)-1,0,-1)):raise Invalid('induction source graph ordering')
    wp=();learned=[]
    for path in local:
        m.pay('induction_align')
        node=Q.at(body,path)
        k,children=O.need(code,'choice/make',2)
        if k is not a.symbol('apply') or len(children.args)!=3:raise Invalid('induction constructor')
        h,=O.need(children.args[0],'choice/head',1)
        if not production(grammar,out,h) or not production(grammar,out,node.children[0]):raise Invalid('induction production')
        # Competing operands: the projected input coordinate and observed
        # checked forward site together determine the local alignment.
        matches=[]
        for i,c in enumerate(children.args[1:]):
            if c.op!='choice/project':continue
            raw=a.value(c.args[0]);prefix=(3,*(j+1 for j in path))
            if raw[:-1]==prefix and raw[-1] in (1,2) and raw[-1]-1!=hole[len(path)]:
                matches.append((i,raw[-1]-1))
        if len(matches)!=1:raise Invalid('induction projection ambiguity')
        closed_pos,closed_i=matches[0];open_i=hole[len(path)]
        pc=projector(a,node,open_i,closed_i)
        ((oi,ov),(ci,cv))=project(a,m,pc,node)
        if children.args[1+closed_pos] is not admitted_projection(a,seeds,out,(*path,ci)):
            raise Invalid('induction projection rehearsal')
        pos=1-closed_pos
        learned.append((path,wp,h,pos,pc))
        code=children.args[1+pos];wp=(*wp,pos)
    if code.op!='choice/project':raise Invalid('induction terminal source projection')
    raw=a.value(code.args[0])
    if len(raw)!=2 or raw[0]!=3 or raw[1] not in (1,2):raise Invalid('induction root projection')
    rp=projector(a,body,hole[0],raw[1]-1)
    if code is not admitted_projection(a,seeds,out,(raw[1]-1,)):raise Invalid('induction root rehearsal')
    learned.reverse()
    construction=tuple(wp for _,wp,_,_,_ in learned)
    if mo!=tuple((*mp,*wp) for wp in construction) or bo!=tuple((*hole,*wp) for wp in construction)+local+((),):
        raise Invalid('induction unsupported proof dependency')
    fragments=[]
    for i,(path,wp,h,pos,pc) in enumerate(learned):
        m.pay('induction_compile')
        fragments.append(a.call(FRAGMENT,e,a.atom(i),contract,pc,h,a.atom(pos),mr[(*mp,*wp)],br[(*hole,*wp)],br[path],ml,br[()],bl,rp))
    return a.call(BUNDLE,e,contract,a.seq(*fragments))


def owned(cat):
    from . import durable_fragments as DF
    pool={}
    for b in DF.catalogue_bundles(cat):
        if b.op!=BUNDLE:raise Invalid('induction refuses supplied fragment catalogue')
        e,c,fs=O.need(b,BUNDLE,3)
        if e not in cat.args[1].args:raise Invalid('induction unowned source')
        pool.setdefault(c,[]).extend(fs.args)
    return pool


def orientations(a,m,prog,node):
    # A permutation of observed projection registers is a hypothesis, not
    # an assertion of relation symmetry. Fresh proof acceptance is decisive.
    h,n,l,r=O.need(prog,'definition/interface-projector',4)
    for p in (prog,a.call(prog.op,h,n,r,l)):
        try:yield p,project(a,m,p,node)
        except Invalid:continue


def candidate_rows(a,m,base,contract,pool,allow_unknown):
    source,seeds,grammar,out=GD.parts(a,m,base);focus,_,body=source.args
    if contract.args[3] is not out:return
    # The learned root projector selects two actual B children; local
    # projectors recursively select a next request. No coordinate adapter.
    root_programs=tuple(dict.fromkeys(f.args[12] for f in pool))
    for rp in root_programs:
        for rprog,((oi,ov),(ci,cv)) in orientations(a,m,rp,body):
            if len(sites(m,ov,focus))!=1 or sites(m,cv,focus):continue
            try:target=admitted_projection(a,seeds,out,(ci,))
            except Invalid:continue
            def walk(node,path,code,rows,unknown):
                if node is focus:
                    if rows and len(rows)>unknown:
                        yield code,a.seq(*rows),a.datum(path),rprog
                    return
                if len(rows)>=MAX_LAYERS or node.kind!='apply' or not production(grammar,out,node.children[0]):return
                options=[]
                for f in pool:
                    try:parts=project(a,m,f.args[3],node)
                    except Invalid:continue
                    options.append((f.args[3],f.args[4],f.args[5],f,True,parts))
                # A previously unobserved local orientation or head may
                # compete only when no learned projector fits the open site.
                matched=any(len(sites(m,p[0][1],focus))==1 and not sites(m,p[1][1],focus) for *_,p in options)
                if not matched and allow_unknown and unknown==0 and len(node.args)==2:
                    for i in range(2):
                        pc=projector(a,node,i,1-i);parts=project(a,m,pc,node)
                        if len(sites(m,parts[0][1],focus))!=1 or sites(m,parts[1][1],focus):continue
                        for prod in grammar:
                            if prod.args[2].args!=(out,out) or prod.args[3] is not out:continue
                            for pos in range(2):
                                options.append((pc,prod.args[1],a.atom(pos),pool[0],False,parts))
                for pc,h,pos,f,known,((di,dv),(si,sv)) in options:
                    if len(sites(m,dv,focus))!=1 or sites(m,sv,focus):continue
                    try:other=admitted_projection(a,seeds,out,(*path,si))
                    except Invalid:continue
                    if pos.atom not in (0,1) or not production(grammar,out,h):continue
                    operands=(code,other) if pos.atom==0 else (other,code)
                    fresh=a.call('choice/make',a.symbol('apply'),a.seq(a.call('choice/head',h),*operands))
                    row=a.call('induction/local-call',a.datum(path),pc,h,pos,f,a.atom(known))
                    m.pay('induction_candidate')
                    yield from walk(dv,(*path,di),fresh,(*rows,row),unknown+int(not known))
            yield from walk(ov,(oi,),target,(),0)


def plans(a,m,t,cat,hypotheses=True):
    if t.op!='task/prove' or t.args[1] is not C.empty(a) or t.args[0].op!='term/exists':return a.seq()
    base=GD.proof_demand(a,m,t)
    if base is None:return a.seq()
    results=[];seen=set()
    for unknown in ((False,True) if hypotheses else (False,)):
        for c,pool in owned(cat).items():
            pool=tuple(f for f in pool if f.args[0].args[2].args[0] is not t.args[0])
            if not pool:continue
            for code,rows,hole,rprog in candidate_rows(a,m,base,c,pool,unknown):
                if code in seen:continue
                try:w=GD.verify_code(a,m,base,code,revision=True)
                except Invalid:continue
                seen.add(code);results.append(a.call('induction/plan',t,base,code,w,c,rows,hole,rprog))
                if len(results)>=MAX_PLANS:return a.seq(*results)
    return a.seq(*results)


def checked_plan(a,m,t,cat,plan):
    bound,base,code,w,contract,rows,hp,rprog=O.need(plan,'induction/plan',8)
    if bound is not t or GD.proof_demand(a,m,t) is not base or rows.kind!='tuple' or not 1<=len(rows.args)<=MAX_LAYERS:
        raise Invalid('induction foreign task')
    source,seeds,grammar,out=GD.parts(a,m,base);focus,_,body=source.args
    pool=tuple(f for f in owned(cat).get(contract,()) if f.args[0].args[2].args[0] is not t.args[0])
    if not pool or contract.args[3] is not out:raise Invalid('induction unowned contract')
    if not any(rprog in (rp,a.call(rp.op,*rp.args[:2],rp.args[3],rp.args[2])) for rp in (f.args[12] for f in pool)):
        raise Invalid('induction unowned root projector')
    ((oi,node),(ci,closed))=project(a,m,rprog,body)
    if len(sites(m,node,focus))!=1 or sites(m,closed,focus):raise Invalid('induction root binding')
    path=(oi,);actual=admitted_projection(a,seeds,out,(ci,));unknown=0
    for row in rows.args:
        rp,pc,h,pos,f,known=O.need(row,'induction/local-call',6)
        if a.value(rp)!=path or f not in pool or type(known.atom) is not bool or type(pos.atom) is not int or pos.atom not in (0,1):
            raise Invalid('induction unowned call')
        if not production(grammar,out,node.children[0]) or not production(grammar,out,h):raise Invalid('induction call grammar')
        if known.atom:
            if f.args[3:6]!=(pc,h,pos):raise Invalid('induction learned call mismatch')
        else:
            unknown+=1
            if unknown>1 or f is not pool[0]:raise Invalid('induction hypothesis cap')
            for z in pool:
                try:((_,dv),(_,sv))=project(a,m,z.args[3],node)
                except Invalid:continue
                if len(sites(m,dv,focus))==1 and not sites(m,sv,focus):raise Invalid('induction hypothesis shadows learned call')
        ((di,dv),(si,sv))=project(a,m,pc,node)
        if len(sites(m,dv,focus))!=1 or sites(m,sv,focus):raise Invalid('induction local binding')
        other=admitted_projection(a,seeds,out,(*path,si))
        operands=(actual,other) if pos.atom==0 else (other,actual)
        actual=a.call('choice/make',a.symbol('apply'),a.seq(a.call('choice/head',h),*operands))
        node=dv;path=(*path,di)
    if node is not focus or path!=a.value(hp) or unknown==len(rows.args) or actual is not code or GD.verify_code(a,m,base,code,revision=True) is not w:
        raise Invalid('induction executable mismatch')
    return plan


def execute(a,m,t,cat,plan):
    checked_plan(a,m,t,cat,plan)
    _,base,code,w,contract,rows,hp,rprog=O.need(plan,'induction/plan',8)
    rule,head,arity,ty,mhead,mp,ml,rr,bl=contract.args
    hole=a.value(hp);member_path=a.value(mp)
    needs=C.checked_premises(a,m,t,rule.atom,(w,))
    if len(needs)!=2 or needs[0].args[0].children[0] is not mhead or Q.at(needs[0].args[0],member_path) is not w or Q.at(needs[1].args[0],hole) is not w:
        raise Invalid('induction actual embedding')
    # The learned call graph carries actual source control names and paths;
    # new witness sites follow the selected constructor operand registers.
    locations=[];wp=()
    for row in reversed(rows.args):
        path,pc,h,pos,f,known=O.need(row,'induction/local-call',6)
        locations.append((a.value(path),wp,f));wp=(*wp,pos.atom)
    locations.reverse()
    mem=[(f.args[6],(*member_path,*wp)) for _,wp,f in locations]
    body=[(f.args[7],(*hole,*wp)) for _,wp,f in locations]
    body.extend((f.args[8],path) for path,_,f in reversed(locations))
    end=locations[0][2];body.append((end.args[10],()))
    p0,r0=PT.instantiate_chain(a,m,needs[0],mem,end.args[9])
    p1,r1=PT.instantiate_chain(a,m,needs[1],body,end.args[11])
    p=C.proof(a,t,rule.atom,(w,),(p0,p1));C.replay(a,m,t,p)
    return a.call('induction/execution',plan,a.seq(r0,r1),p)
