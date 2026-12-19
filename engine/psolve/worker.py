"""Standalone development runner. Only data input, explicit code/config,
checkpoint and append-only log. No old library or reference access."""
import argparse,collections,hashlib,json,os,resource,time
from pathlib import Path
from . import base_objects as O,base_engine as B,mission as M,proof_rules as Q,scoped_proof as C
from . import discovery as D,residual_unified as U,operation_algebra as A
from .program_kernel import Invalid
from .structural_runtime import RuntimeArena

def canon(obj):return json.dumps(obj,sort_keys=True,separators=(',',':')).encode()
def digest(obj):return hashlib.sha256(canon(obj)).hexdigest()
def hashbytes(x):return hashlib.sha256(x).hexdigest()
def source_hash():
    here=Path(__file__).resolve().parent
    return digest({p.name:hashbytes(p.read_bytes()) for p in sorted(here.glob('*.py'))})
def atomic(path,obj):
    p=Path(path);tmp=p.with_suffix(p.suffix+'.tmp')
    with tmp.open('wb') as f:
        f.write(canon(obj)+b'\n');f.flush();os.fsync(f.fileno())
    os.replace(tmp,p)
    fd=os.open(p.parent,os.O_DIRECTORY)
    try:os.fsync(fd)
    finally:os.close(fd)
def log_scan(path):
    h='0'*64;n=0
    if not path.exists():return h,n
    with path.open('rb') as f:
        for raw in f:
            row=json.loads(raw);h0=row.pop('hash')
            if row['prev']!=h or row['index']!=n or digest(row)!=h0:
                raise Invalid('log chain mismatch; retained as interrupted')
            h=h0;n+=1
    return h,n
def append(path,events,h,n):
    if not events:return h,n
    with path.open('ab') as f:
        for event in events:
            row=dict(index=n,prev=h,event=event)
            h=digest(row);n+=1;row['hash']=h
            f.write(canon(row)+b'\n')
        f.flush();os.fsync(f.fileno())
    return h,n

def valid_config(c):
    keys=('paid_cap','wall_seconds','syntax_cost','syntax_terms','proof_steps','frontier_states','checkpoint_every','memory_bytes','library_cap')
    if not set(keys)<=set(c)<=set(keys)|{'construction_search','structural_reasoning','structural_self_optimization','construction_policy_economics','structural_representation_optimization','structural_strategy_composition','strategy_episode_width','strategy_recursive_tasks','structural_handoffs','construction_learning','goal_construction','construction_composition','direct_typed_requests','checked_continuations','construction_revision','unified_completion','completion_proof_routes','completion_feedback','population_feedback','goal_revision','body_feedback','proof_transfer','durable_fragments','induced_interfaces','induced_hypotheses','hypothesis_program','hypothesis_policy','cold_acquisition','cold_policy','cold_composition','cold_purchase','graph_interfaces','cut_interfaces','cut_wide','occurrence_interfaces','occurrence_counts','hypergraph_interfaces','hypergraph_batch','hypergraph_programs','hypergraph_proof_reuse','hypergraph_composition','hypergraph_subprogram_reuse','hypergraph_economics','hypergraph_economic_feedback','hypergraph_capabilities','global_purchases','capability_composition','proof_progress_purchases','parameterized_interfaces','parameterized_proof_composition','structural_views','learned_views'} or any(type(c[k]) is not bool for k in ('construction_search','structural_reasoning','structural_self_optimization','construction_policy_economics','structural_representation_optimization','structural_strategy_composition','strategy_recursive_tasks','structural_handoffs','construction_learning','goal_construction','construction_composition','direct_typed_requests','checked_continuations','construction_revision','unified_completion','completion_proof_routes','completion_feedback','population_feedback','goal_revision','body_feedback','proof_transfer','durable_fragments','induced_interfaces','induced_hypotheses','hypothesis_program','hypothesis_policy','cold_acquisition','cold_policy','cold_composition','cold_purchase','graph_interfaces','cut_interfaces','cut_wide','occurrence_interfaces','occurrence_counts','hypergraph_interfaces','hypergraph_batch','hypergraph_programs','hypergraph_proof_reuse','hypergraph_composition','hypergraph_subprogram_reuse','hypergraph_economics','hypergraph_economic_feedback','hypergraph_capabilities','global_purchases','capability_composition','proof_progress_purchases','parameterized_interfaces','parameterized_proof_composition','structural_views','learned_views') if k in c) or any(type(c[k]) is not int or c[k]<1 for k in keys if k!='syntax_cost') or type(c['syntax_cost']) is not int or c['syntax_cost']<0:
        raise Invalid('configuration')
    if c.get('learned_views',False) and not c.get('structural_views',False):raise Invalid('learned views require structural views')
    if c.get('structural_views',False) and not c.get('parameterized_proof_composition',False):raise Invalid('structural views require full CP63 economics')
    if c.get('parameterized_proof_composition',False) and not c.get('parameterized_interfaces',False):raise Invalid('proof composition requires parameterized interfaces')
    if c.get('parameterized_interfaces',False) and (not c.get('capability_composition',False) or c.get('global_purchases',False) or c.get('proof_progress_purchases',False)):raise Invalid('parameterized interfaces require named composition and fixed purchases')
    if c.get('capability_composition',False) and not c.get('hypergraph_capabilities',False):raise Invalid('named composition requires capabilities')
    if c.get('proof_progress_purchases',False) and (not c.get('capability_composition',False) or c.get('global_purchases',False)):raise Invalid('proof progress purchase mode conflict')
    if c.get('hypergraph_capabilities',False) and not c.get('hypergraph_economics',False):raise Invalid('capabilities require economics')
    if c.get('global_purchases',False) and not c.get('hypergraph_capabilities',False):raise Invalid('global purchases require capabilities')
    if c.get('hypergraph_economic_feedback',False) and not c.get('hypergraph_economics',False):raise Invalid('economic feedback requires economics')
    if c.get('hypergraph_economics',False) and (not c.get('hypergraph_composition',False) or c.get('hypergraph_subprogram_reuse',False)):raise Invalid('economics requires generic composition without previous subtree re-pricing')
    if c.get('hypergraph_subprogram_reuse',False) and not c.get('hypergraph_composition',False):raise Invalid('subprogram reuse requires composition')
    if c.get('hypergraph_composition',False) and (not c.get('hypergraph_programs',False) or c.get('hypergraph_proof_reuse',False)):raise Invalid('composition requires programs without proof reuse')
    if c.get('hypergraph_proof_reuse',False) and not c.get('hypergraph_programs',False):raise Invalid('hypergraph proof reuse requires programs')
    if c.get('hypergraph_programs',False) and not c.get('hypergraph_batch',False):raise Invalid('hypergraph programs require batch mode')
    if c.get('hypergraph_batch',False) and not c.get('hypergraph_interfaces',False):raise Invalid('hypergraph batch requires hypergraph interfaces')
    if c.get('hypergraph_interfaces',False) and (not c.get('occurrence_interfaces',False) or c.get('occurrence_counts',False)):raise Invalid('hypergraph interfaces require occurrence lane and count adapter off')
    if c.get('occurrence_counts',False) and not c.get('occurrence_interfaces',False):raise Invalid('occurrence counts require occurrence interfaces')
    if c.get('occurrence_interfaces',False) and not c.get('cut_wide',False):raise Invalid('occurrence interfaces require wide cut baseline')
    if c.get('cut_interfaces',False) and not c.get('graph_interfaces',False):raise Invalid('cut interfaces require graph interfaces')
    if c.get('cut_wide',False) and not c.get('cut_interfaces',False):raise Invalid('wide cuts require cut interfaces')
    if c.get('graph_interfaces',False) and not c.get('induced_interfaces',False):raise Invalid('graph interfaces require induced interfaces')
    if 'cold_composition' in c and not c.get('cold_acquisition',False):raise Invalid('cold composition requires cold acquisition')
    if 'cold_purchase' in c and not c.get('cold_composition',False):raise Invalid('cold purchase requires cold composition')
    if 'cold_policy' in c and not c.get('cold_acquisition',False):raise Invalid('cold policy requires cold acquisition')
    if c.get('cold_acquisition',False) and not (c.get('goal_construction',False) and c.get('induced_interfaces',False)):raise Invalid('cold acquisition requires goal construction and induced interfaces')
    if c.get('hypothesis_program',False) and not (c.get('induced_interfaces',False) and c.get('induced_hypotheses',True)):raise Invalid('hypothesis program requires induced hypotheses')
    if 'hypothesis_policy' in c and not c.get('hypothesis_program',False):raise Invalid('hypothesis policy requires hypothesis program')
    if 'induced_hypotheses' in c and not c.get('induced_interfaces',False):raise Invalid('induction hypotheses flag requires induced interfaces')
    if c.get('induced_interfaces',False) and (not c.get('durable_fragments',False) or c.get('body_feedback',False) or c.get('goal_revision',False)):raise Invalid('induced interfaces require durable fragments and feedback disabled')
    if c.get('durable_fragments',False) and not (c.get('proof_transfer',False) and c.get('goal_construction',False)):raise Invalid('durable fragments require proof transfer and goal construction')
    if c.get('proof_transfer',False) and not (c.get('construction_learning',False) and (c.get('body_feedback',False) or c.get('durable_fragments',False))):raise Invalid('proof transfer requires body feedback or durable fragments and construction learning')
    if c.get('body_feedback',False) and not c.get('goal_revision',False):raise Invalid('body feedback requires goal revision')
    if c.get('goal_revision',False) and not (c.get('population_feedback',False) and c.get('goal_construction',False)):raise Invalid('goal revision requires population and goal construction')
    if c.get('population_feedback',False) and not c.get('completion_feedback',False):raise Invalid('population requires completion feedback')
    if c.get('completion_feedback',False) and not c.get('unified_completion',False):raise Invalid('feedback requires unified completion')
    if c.get('completion_proof_routes',False) and not c.get('unified_completion',False):raise Invalid('completion proof route requires unified completion')
    if 'strategy_episode_width' in c and (type(c['strategy_episode_width']) is not int or c['strategy_episode_width'] not in (0,1,2)):raise Invalid('strategy episode width')
    return c
def claimable(t):
    return t.op in ('term/eq','term/ne','term/lt','term/le','term/and','term/or','term/not','term/member','term/exists','term/forall') or t.op=='term/const' and t.args[0].kind=='atom' and type(t.args[0].atom)is bool
def replay_claim(a,m,goal,proof):
    # Original closed Boolean claim remains fixed. A generated cut can
    # include conditional premises, but it must discharge them by replay
    # at the exact empty-context root. No evidence-only output accepted.
    if proof.op=='proof/step':return Q.replay(a,m,goal,proof)
    return C.replay(a,m,C.task(a,goal),proof)

def main():
    p=argparse.ArgumentParser()
    for field in ('input','config','directory'):p.add_argument('--'+field,required=True)
    p.add_argument('--resume',action='store_true')
    p.add_argument('--slice-expansions',type=int,default=0,help='pause at this many safe expansions, never reset cumulative budget')
    args=p.parse_args()
    if args.slice_expansions<0:raise Invalid('negative slice')
    raw=json.loads(Path(args.input).read_bytes());d=M.normalize(raw)
    c=valid_config(json.loads(Path(args.config).read_bytes()))
    resource.setrlimit(resource.RLIMIT_AS,(c['memory_bytes'],c['memory_bytes']))
    out=Path(args.directory);out.mkdir(exist_ok=True);cp=out/'checkpoint.json';lp=out/'events.jsonl'
    ids=dict(source=source_hash(),input=digest(d),config=digest(c))
    if args.resume:
        saved=json.loads(cp.read_bytes())
        if saved['identity']!=ids or saved['run_id']!=digest(ids):
            raise Invalid('checkpoint source/input/config mismatch')
        h,n=log_scan(lp)
        if (h,n)!=(saved['log_hash'],saved['log_events']):
            raise Invalid('uncommitted log tail; interruption retained, do not resume')
        if saved['terminal']:raise Invalid('terminal run cannot be resumed')
        previous=saved['elapsed_seconds']
    else:
        if cp.exists() or lp.exists() or (out/'result.json').exists():raise Invalid('nonempty run directory')
        h,n='0'*64,0;previous=0;saved=None
    start=time.monotonic();m=U.Meter(c['paid_cap'],start+max(0,c['wall_seconds']-previous))
    a=RuntimeArena(None if saved else m)
    if d['kind']!='evaluate':
        atomic(out/'result.json',dict(status='outside_format',verified=False,identity=ids));return
    try:
        task=B.mission_task(a,d)
        if saved:
            en=D.Discovery.restore(a,m,task,c,saved['state'])
            m.paid=saved['paid'];m.count=collections.Counter(saved['counts'])
            a.m=m
        else:
            en=D.Discovery(a,m,task,c)
            if not claimable(en.root):
                atomic(out/'result.json',dict(status='outside_format',verified=False,identity=ids,reason='strict prototype proves closed Boolean claims only'));return
    except U.Stop as e:
        # Initialization may exhaust a tiny budget before a search frontier
        # exists. Preserve a terminal ledger instead of a traceback or retry.
        # Resume failures keep the existing checkpoint and log untouched.
        if saved:raise
        reason=str(e)
        h,n=append(lp,[dict(status='terminal_unresolved',stage='task_construction',
                            reason=reason,paid=m.paid,identity=ids)],h,n)
        atomic(out/'result.json',dict(status='unresolved',verified=False,identity=ids,
            reason=reason,stage='task_construction',paid=m.paid,counts=dict(m.count),
            elapsed_seconds=previous+time.monotonic()-start,exactly_resumable=False,
            log_hash=h,log_events=n))
        return
    def elapsed():return previous+time.monotonic()-start
    def flush():
        nonlocal h,n
        h,n=append(lp,en.events,h,n);en.events.clear()
    def snapshot(terminal=False):
        flush()
        a.m=None
        try:state=en.snapshot()
        finally:a.m=m
        atomic(cp,dict(identity=ids,run_id=digest(ids),terminal=terminal,seed=None,
                       log_hash=h,log_events=n,elapsed_seconds=elapsed(),paid=m.paid,
                       counts=dict(m.count),state=state))
    base_exp=en.expansions;reason=None;pause=False
    try:
        if en.status=='ready':
            en.initialize()
            en.log(dict(status='startup',derived_library_size=len(en.library.args),initial_grammar_definitions=len(en.growth.defs),initial_task_fragments=len(en.fragments.names),initial_fragment_sources=len(en.fragments.sources),initial_recursive_programs=len(en.recursive.entries),initial_service_contracts=len(en.services.entries),**(dict(initial_construction_definitions=len(en.choices.entries),initial_construction_examples=len(en.choices.examples)) if en.choices.enabled else {}),**(dict(initial_goal_constructions=0) if en.goal_choices.enabled else {}),initial_prior_knowledge=False,core_structural_operations=list(A.SPECS),host_registry=['proof-local-prepare'],grammar_layers=en.grammar_layers,
                        syntax_programs=len(en.pool.args),paid=m.paid,identity=ids))
            snapshot()
        while en.status=='searching':
            en.expand();flush()
            if en.expansions and en.expansions%c['checkpoint_every']==0:snapshot()
            if args.slice_expansions and en.expansions-base_exp>=args.slice_expansions and en.status=='searching':
                pause=True;break
        if pause:
            snapshot()
            atomic(out/'result.json',dict(status='paused',verified=False,identity=ids,paid=m.paid,**{'search':en.stats()}));return
        if en.status=='certificate_candidate':
            # Separate proof replay ledger; no search and no answer reference.
            wire=en.a.pack(en.certificate)
            verify_meter=U.Meter(c['paid_cap'],time.monotonic()+c['wall_seconds'])
            va=O.Arena(verify_meter);vt=B.mission_task(va,d);x,p0=O.need(vt,'task/evaluate',2)
            vg=B.freeze_params(va,x,va.value(p0));vp=va.unpack(wire)
            replay_claim(va,verify_meter,vg,vp)
            en.log(dict(status='replayed_candidate',paid=m.paid,replay_paid=verify_meter.paid))
            snapshot(True)
            atomic(out/'result.json',dict(status='certified_claim',verified=True,answer=True,
                identity=ids,certificate=wire,paid=m.paid,counts=dict(m.count),replay_paid=verify_meter.paid,
                search=en.stats(),elapsed_seconds=elapsed()));return
        reason='bounded structural agenda exhausted'
    except U.Stop as e:reason=str(e)
    except (Invalid,ValueError,TypeError,KeyError,IndexError,ArithmeticError,RecursionError) as e:
        reason='internal rejection: '+str(e)
    en.log(dict(status='terminal_unresolved',reason=reason,paid=m.paid));flush()
    # A partial expansion may have consumed work. Keep prior durable
    # checkpoint + all appended evidence; never resume an uncommitted tail.
    if en.active is None and en.status!='ready':snapshot(True)
    atomic(out/'result.json',dict(status='unresolved',verified=False,identity=ids,reason=reason,
          paid=m.paid,counts=dict(m.count),search=en.stats(),elapsed_seconds=elapsed(),exactly_resumable=False))
if __name__=='__main__':main()
