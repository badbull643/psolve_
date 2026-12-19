"""Heuristic presence check of BASELINE.md items across engines (module names + defining symbols)."""
import os, re, json, sys
import os as _os
from pathlib import Path as _P
_HERE=_P(__file__).resolve().parent
OLD=_P(_os.environ.get('PSOLVER_OLD_REPO','../Psolverproj')).resolve()  # checkout of badbull643/Psolverproj @ psolver-cp86-information
CP103=_P(_os.environ.get('PSOLVER_CP103', OLD/'CP103/PSolver')).resolve()  # extracted CP103/PSolver.zip
CP70=_P(_os.environ.get('PSOLVER_CP70', OLD/'cp70/full_engine')).resolve()  # worktree of commit 569d923
R=str(OLD)+'/'
ENG={'V114':R+'versions/V114/psolve','V185':R+'v185_development/psolve','V188':R+'v188_development/psolve',
 'V205':R+'v205_development/lean_source/psolve','V210':R+'v210_foundation_audit/literal_source/psolve',
 'V211':R+'v211_full_structure/strict_source/psolve','V212':R+'v212_self_application/strict_source/psolve',
 'CP70':str(CP70/'psolve'),'CP84':R+'CP84/full_engine/psolve',
 'CP85':R+'CP85/full_engine/psolve','CP103':str(CP103)}
# feature: list of (filename_regex, code_regex); present if a file matching name contains code regex
F={
'A1 problem envelope':[('mission\\.py','SCHEMA'),('spec\\.py','class Spec')],
'A2 proof kernel':[('reasoning\\.py','class Derivation'),('scoped_proof\\.py','def '),('proof_rules\\.py','HEADS')],
'A4 work meter':[('residual_unified\\.py','class Meter'),('.*\\.py','class Meter\\b')],
'A5 primitive semantics':[('elementary\\.py','SIGNATURES')],
'A7 provenance/isolation':[('worker\\.py','source_hash')],
'B1 B objects':[('base_objects\\.py','class Arena')],
'B3 generic tree ops':[('operation_algebra\\.py','def '),('lab\\.py','def sites'),('termverbs\\.py','def '),('b_relations\\.py','def ')],
'B4 binding/substitution':[('terms\\.py','def substitute'),('reasoning\\.py','class Procedure')],
'B5 metered B interpreter':[('learned_dispatch\\.py','class Dispatch'),('b_rebuild\\.py','def evaluate')],
'B6 enumeration search':[('universal_discovery\\.py','def '),('b_rebuild\\.py','def generate'),('syntax_growth\\.py','class Growth')],
'B7 library with provenance':[('run\\.py','def load_library'),('recursive_programs\\.py','class Book'),('program_learning\\.py','class Programs'),('b_streams\\.py','models')],
'B8 experience record as B':[('psolver\\.py','journal'),('task_runtime\\.py','def restore')],
'B9 self-reference (strategy as B)':[('meta_policy\\.py','def '),('evolve\\.py','def '),('strategy_tasks\\.py','def ')],
'B10 self-modification + rollback':[('router\\.py','def '),('meta_portfolio\\.py','def ')],
'F1 failure->obligation loop':[('witnesses\\.py','OBLIGATIONS'),('proof_frontier\\.py','def '),('typed_repair\\.py','def ')],
'F2 certified elimination':[('general\\.py','RULES'),('proof_frontier\\.py','def ')],
'F3 witness-directed moves':[('general\\.py','RULES'),('witness\\.py','def ')],
'F4 return obligations/bridges':[('dependent_build\\.py','return_plan'),('information_tasks\\.py','transport')],
'F5 recursive obligations':[('agenda\\.py','def '),('worklets\\.py','def '),('task_runtime\\.py','def ')],
'F6 necessary information':[('infolevels\\.py','def '),('support_tasks\\.py','def '),('information_tasks\\.py','def ')],
'F7 representation switching':[('representation_tasks\\.py','def '),('reformulate\\.py','def ')],
'F8 small cases':[('run\\.py','def sweep')],
'F9 separating examples':[('witness\\.py','def '),('b_interventions\\.py','def '),('interventions\\.py','def ')],
'F10 question choice':[('representation_tasks\\.py','question'),('b_inquiry\\.py','def ')],
'F11 naming by relation':[('naming\\.py','def '),('definition_growth\\.py','def ')],
'F12 abstraction/anti-unification':[('induce_core\\.py','unif'),('compare_b\\.py','def compare'),('b_generations\\.py','selector'),('termverbs\\.py','compare')],
'F13 proof mining->programs':[('distill\\.py','def '),('program_learning\\.py','def '),('induce_core\\.py','def ')],
'F14 primitive invention':[('b_language\\.py','def ')],
'F15 composing discoveries':[('b_streams\\.py','def ')],
'F16 self-chosen follow-ups':[('b_inquiry\\.py','def ')],
'F17 payoff time sharing':[('scheduler\\.py','def ')],
'F19 proof-carrying equivalence':[('equivalence_graph\\.py','class EqualityGraph'),('egraph\\.py','def ')],
'F20 paired trials':[('router\\.py','def '),('meta_policy\\.py','TrialMeter')],
'X  CP55-70 discovery modules':[('hypersection_discovery\\.py','def '),('relational_discovery\\.py','def ')],
}
def files(root):
    for d,_,fs in os.walk(root):
        for f in fs:
            if f.endswith('.py'): yield f, os.path.join(d,f)
M={}
for e,root in ENG.items():
    fl=list(files(root)); cache={}
    row={}
    for feat,rules in F.items():
        hit=False
        for fn,code in rules:
            for f,p in fl:
                if re.fullmatch(fn,f):
                    s=cache.get(p) or cache.setdefault(p,open(p,errors='ignore').read())
                    if re.search(code,s): hit=True;break
            if hit:break
        row[feat]=hit
    M[e]=row
json.dump(M,open(str(_HERE/'runs/feature_matrix.json'),'w'),indent=1)
names=list(ENG)
print('feature'.ljust(36)+''.join(n.rjust(6) for n in names))
for feat in F:
    print(feat[:36].ljust(36)+''.join(('  ✔' if M[n][feat] else '  ·').rjust(6) for n in names))
print('total'.ljust(36)+''.join(str(sum(M[n].values())).rjust(6) for n in names))
