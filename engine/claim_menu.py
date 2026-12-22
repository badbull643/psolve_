"""The engine prunes its own menu of supplied pieces, by trial on practice claims.

The supplied menu is every switchable piece in supplied.py: stages, moves, the
deep search's primitive steps and the engine's copies of the cell arguments.
prune() runs the practice claims with the full menu, then tries leaving out one
more piece at a time, least used first. It keeps a removal only if every practice
claim proved before is still proved, and the trial either proves more or spends
less work. A claim counts as proved when check accepts its certificate, so no
answer key is used. The supplied menu stays available: an empty removal list
restores it, and the hub falls back to it whenever no menu is stored.

All trial work is returned as setup cost.
"""
from inquiry.spaces import UNSUPPORTED, statement
from psolve.base_objects import Arena
from psolve.universal_discovery import Exhausted, Meter
import claim_deep
import claims
import supplied


def mission(term):
    return dict(schema='psolver-v185', kind='evaluate', parameters={}, term=term)


def switches(removed):
    out = set()
    for name in removed:
        out |= supplied.switches(name)
    return out


def trial(terms, removed, cap, check):
    """Run the default deep engine on each claim without the removed pieces.
    check(mission, certificate) returns the proved verdict, or None if it rejects the certificate."""
    off, solved, work, fired = switches(removed), set(), 0, {}
    for term in terms:
        claims.FIRED.clear()
        m = Meter(cap)
        try:
            tree = claims.search(statement(Arena(m), mission(term)), m, {}, claims.default,
                                 deep=claim_deep.settings(None), off=off)[1]
            if check(mission(term), dict(kind=claims.KIND, tree=tree)) is not None:
                solved.add(term)
                for k, n in claims.FIRED.items():
                    fired[k] = fired.get(k, 0)+n
        except (Exhausted, TypeError, *UNSUPPORTED):
            pass
        work += m.paid
    return dict(solved=solved, work=work, fired=fired)


def usage(fired, name):
    return sum(fired.get(label, 0) for label in supplied.labels(supplied.find(name)))


def prune(terms, cap, check, candidates=None):
    """Greedy removal from the supplied menu. Returns the removed pieces, the trials and their total work."""
    candidates = list(supplied.ABLATABLE if candidates is None else candidates)
    removed = []
    best = trial(terms, removed, cap, check)
    log = [dict(removed=[], tried=None, solved=len(best['solved']), work=best['work'], kept=True)]
    setup = best['work']
    order = sorted(candidates, key=lambda c: (usage(best['fired'], c), candidates.index(c)))
    for name in order:
        t = trial(terms, removed+[name], cap, check)
        setup += t['work']
        keep = t['solved'] >= best['solved'] and (len(t['solved']) > len(best['solved']) or t['work'] < best['work'])
        log.append(dict(removed=list(removed), tried=name, solved=len(t['solved']), work=t['work'], kept=keep))
        if keep:
            removed.append(name)
            best = t
    return dict(removed=removed, log=log, setup=setup, solved=len(best['solved']), work=best['work'])


def reader(state):
    """The switches for a stored menu, or none. An invalid entry is ignored. state is state['claims']."""
    names = state.get('menu', {}).get('removed', []) if type(state.get('menu')) is dict else []
    if type(names) is not list or any(n not in supplied.ABLATABLE for n in names):
        return set()
    return switches(names)


# ---------------------------------------------------------------- in the hub
# state['claims']['menu'] = dict(removed=[...], rejected=[...], learn=False)
# With learn on, each hub review that can afford it tries one more removal on the most recent practice claims.

MIN_SAVING = 0.02       # a removal that proves no more claims must save at least this share of the work
TRIAL_CLAIMS = 12       # most recent practice claims used for a trial
TRIAL_CAP = 100_000     # units per claim in a trial


def initial(learn=False):
    return dict(removed=[], rejected=[], learn=learn)


def check(menu):
    if (type(menu) is not dict or set(menu) != {'removed', 'rejected', 'learn'} or type(menu['learn']) is not bool
            or any(type(menu[k]) is not list or any(n not in supplied.ABLATABLE for n in menu[k])
                   for k in ('removed', 'rejected'))
            or set(menu['removed']) & set(menu['rejected'])):
        raise ValueError('invalid claims menu')


def step_cost(terms):
    return 2*len(terms[-TRIAL_CLAIMS:])*TRIAL_CAP


def step(menu, terms):
    """Try removing the next untried piece on recent practice claims. A claim counts as proved when the search
    finishes with a certificate; the boundary is not consulted. Returns the trial record and its work, or None."""
    terms = terms[-TRIAL_CLAIMS:]
    left = [n for n in supplied.ABLATABLE if n not in menu['removed'] and n not in menu['rejected']]
    if not terms or not left:
        return None
    name = left[0]

    def finished(task, certificate):
        return True
    base = trial(terms, menu['removed'], TRIAL_CAP, finished)
    t = trial(terms, menu['removed']+[name], TRIAL_CAP, finished)
    keep = t['solved'] >= base['solved'] and (len(t['solved']) > len(base['solved'])
                                              or t['work'] <= (1-MIN_SAVING)*base['work'])
    menu['removed' if keep else 'rejected'].append(name)
    return dict(tried=name, kept=keep, proved=[len(base['solved']), len(t['solved'])],
                trial_work=[base['work'], t['work']], work=base['work']+t['work'])
