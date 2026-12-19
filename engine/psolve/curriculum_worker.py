"""Explicit research-engineering curriculum runner. Primary worker unchanged."""
import argparse,collections,json,resource,time
from pathlib import Path
from . import curriculum as CU,residual_unified as U
from .worker import source_hash,digest,atomic,append,log_scan,valid_config
from .program_kernel import Invalid
from .structural_runtime import RuntimeArena


def main():
    p=argparse.ArgumentParser()
    for field in ('input','config','directory'):p.add_argument('--'+field,required=True)
    p.add_argument('--resume',action='store_true')
    p.add_argument('--recompute-acquisition-regions',action='store_true')
    p.add_argument('--whole-catalogue-activation',action='store_true')
    p.add_argument('--no-portfolio-experiments',action='store_true')
    p.add_argument('--eager-portfolio-experiments',action='store_true')
    p.add_argument('--slice-transitions',type=int,default=0)
    args=p.parse_args()
    if args.slice_transitions<0:raise Invalid('negative curriculum slice')
    data=json.loads(Path(args.input).read_bytes());cfg=valid_config(json.loads(Path(args.config).read_bytes()))
    resource.setrlimit(resource.RLIMIT_AS,(cfg['memory_bytes'],cfg['memory_bytes']))
    out=Path(args.directory);out.mkdir(exist_ok=True);cp=out/'checkpoint.json';lp=out/'events.jsonl'
    ids=dict(source=source_hash(),input=digest(data),config=digest(cfg),acquisition_reuse=not args.recompute_acquisition_regions,selective_activation=not args.whole_catalogue_activation,portfolio_experiments=not (args.whole_catalogue_activation or args.no_portfolio_experiments),economic_experiments=not (args.whole_catalogue_activation or args.no_portfolio_experiments or args.eager_portfolio_experiments))
    if args.resume:
        saved=json.loads(cp.read_bytes());h,n=log_scan(lp)
        if saved['identity']!=ids or saved['terminal'] or (h,n)!=(saved['log_hash'],saved['log_events']):
            raise Invalid('foreign or terminal curriculum checkpoint')
        previous=saved['elapsed_seconds']
    else:
        if cp.exists() or lp.exists() or (out/'result.json').exists():raise Invalid('nonempty curriculum directory')
        saved=None;h,n='0'*64,0;previous=0
    start=time.monotonic();m=U.Meter(cfg['paid_cap'],start+max(0,cfg['wall_seconds']-previous))
    a=RuntimeArena(None if saved else m)
    plan=CU.plan(a,data)
    if saved:
        session=CU.Curriculum.restore(a,m,cfg,plan,a.unpack(saved['state']),reuse=not args.recompute_acquisition_regions,selective=not args.whole_catalogue_activation,portfolio_experiments=not args.no_portfolio_experiments,economic_experiments=not args.eager_portfolio_experiments)
        m.paid=saved['paid'];m.count=collections.Counter(saved['counts']);session.attach_meter()
    else:
        session=CU.Curriculum(a,m,cfg,plan,reuse=not args.recompute_acquisition_regions,selective=not args.whole_catalogue_activation,portfolio_experiments=not args.no_portfolio_experiments,economic_experiments=not args.eager_portfolio_experiments)
        session.emit('curriculum_startup',initial_programs=len(session.catalogue.args[0].args[0].args),
                     initial_grammar=len(session.catalogue.args[1].args[0].args),initial_receipts=len(session.catalogue.args[2].args),
                     initial_policy=session.catalogue.args[3].atom,initial_recursive=0,**(dict(initial_construction_definitions=0,initial_construction_examples=0) if cfg.get('construction_learning',False) else {}),identity=ids)
    def flush():
        nonlocal h,n
        h,n=append(lp,session.events,h,n);session.events.clear()
    def snapshot(terminal=False):
        flush();old=a.m;a.m=None
        try:state=a.pack(session.snapshot())
        finally:a.m=old
        atomic(cp,dict(identity=ids,terminal=terminal,log_hash=h,log_events=n,elapsed_seconds=previous+time.monotonic()-start,
                     paid=m.paid,counts=dict(m.count),state=state))
    base=session.ticks
    try:
        if not saved:snapshot()
        while not session.done:
            session.advance();flush()
            if session.ticks%cfg['checkpoint_every']==0:snapshot()
            if args.slice_transitions and session.ticks-base>=args.slice_transitions and not session.done:
                snapshot();atomic(out/'result.json',dict(status='paused',paid=m.paid,ticks=session.ticks,completed=len(session.history),identity=ids));return
        comparison=a.value(session.selection.args[2])
        snapshot(True)
        atomic(out/'result.json',dict(status='completed',identity=ids,paid=m.paid,counts=dict(m.count),ticks=session.ticks,
            completed=len(session.history),preferred=session.selection.args[1].atom,comparison=comparison,
            programs=len(session.catalogue.args[0].args[0].args),grammar=len(session.catalogue.args[1].args[0].args),
            recursive_programs=0 if CU.recursive_rows(session.catalogue) is None else len(CU.recursive_rows(session.catalogue).args),
            **(dict(construction_definitions=len(CU.choice_catalogue(a,session.catalogue).args[1].args),construction_examples=len(CU.choice_catalogue(a,session.catalogue).args[0].args)) if cfg.get('construction_learning',False) else {}),
            log_hash=h,log_events=n,primary_discovery=False))
    except U.Stop as exc:
        session.emit('curriculum_interrupted',reason=str(exc));flush()
        atomic(out/'result.json',dict(status='interrupted',identity=ids,paid=m.paid,counts=dict(m.count),
             ticks=session.ticks,completed=len(session.history),log_hash=h,log_events=n,reason=str(exc),
             exactly_resumable=False,primary_discovery=False))
if __name__=='__main__':main()
