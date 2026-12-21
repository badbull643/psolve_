"""Use the question graph to challenge OpenLab programs on smaller instances.

A probe is a fact about one substitution. It can refute a proposed law for
that family. Even a complete pass over the requested sites is not a proof.
"""
from openlab import lab
from openlab.machine import size, VM
from psolve.universal_discovery import Exhausted


def spec(item):
    subject, sites = item['subject'], item.get('sites')
    if (type(subject) is not dict or set(subject) != {'schema','kind','parameters','term'}
            or subject['kind'] != 'evaluate' or type(subject['parameters']) is not dict
            or type(sites) is not list or not 1 <= len(sites) <= 32
            or any(type(i) is not int or not 1 <= i < 2**48 for i in sites)
            or len(set(sites)) != len(sites)):
        raise ValueError('expected an evaluation and 1..32 distinct positive probe sites')
    result = dict(kind='challenge', subject=subject, sites=sites)
    if 'program' in item:
        size(item['program'])
        result['program'] = item['program']
    return result


def propose(mission, m):
    # Use the fixed founding agent so the key is independent of future edits.
    from hub import MissionPlugin, UnifiedCoordinator
    c = UnifiedCoordinator([MissionPlugin('openlab')])
    remaining = m.cap - m.paid
    if not remaining:
        raise Exhausted
    report = c.solve(mission,remaining,max_rounds=1)
    m.pay('openlab_search',report['work'])
    if report['work'] == remaining and not c.objects:
        raise Exhausted
    evidence = report['log'][0]['trace'].get('evidence',{})
    result = dict(witnesses=[list(w.payload) for w in c.witnesses.records()])
    if c.objects:
        result.update(program=c.objects[0].term, seen=sorted(set(evidence.get('checked',[]))
                      | {i for i,y in evidence.get('probes',[])}))
    return result


def dispatch(g,node,m):
    s = node['spec']
    mission = s['subject']
    try:
        if s['kind']=='conjecture':
            return propose(mission,m)
        if s['kind']=='probe':
            return dict(observed=lab.World(mission,m).probe(s['site']))
        if 'program' in s:
            proposal = dict(program=s['program'],seen=[])
        else:
            proposal = g.need(node,dict(kind='conjecture',subject=mission))
            if 'program' not in proposal:
                return dict(outcome='no_candidate',witnesses=proposal['witnesses'])
        # Test in order. A conflict can stop before paying for later sites.
        world = lab.World(mission,m)
        if max(s['sites']) >= world.n:
            raise ValueError('probe sites must be smaller than the original size')
        checked = []
        for i in s['sites']:
            actual = g.need(node,dict(kind='probe',subject=mission,site=i))['observed']
            prediction = VM(m,3000).run(proposal['program'],{'$n':i,'$task':world.tree})
            if type(prediction) is not int or prediction.bit_length()>256:
                raise ValueError('expected an integer prediction')
            if actual != prediction:
                return dict(outcome='refuted',witness=[i,prediction,actual],passed=checked)
            checked.append(i)
        return dict(outcome='survived_probes',passed=checked,
                    already_seen=[i for i in checked if i in proposal['seen']])
    except lab.DECLINE as err:
        raise ValueError(str(err) or 'unsupported OpenLab challenge') from err
