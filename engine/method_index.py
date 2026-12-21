"""Typed access to native libraries. Every entry is a proposal for a named checker."""
from dataclasses import dataclass, asdict

from invention import digest


@dataclass(frozen=True)
class Method:
    kind: str
    id: str
    contract: str
    checker: str
    source: str | None = None
    disabled: bool = False
    uses: int = 0

    def describe(self):
        return asdict(self)


class Knowledge:
    """Read through the owner. Never copy a callable or a checker verdict into another namespace."""
    def __init__(self,state):
        self.state = state

    def native(self,name):
        return self.state.get('research' if name=='inquiry' else name)

    def methods(self,kind=None):
        def include(name):
            return kind is None or name==kind
        for name,contract,checker in (('shape','integer_cover','shape.kernel'),
                                      ('inquiry','structural_model','inquiry.lab')):
            if include(name):
                for key,r in (self.native(name) or {}).get('methods',{}).items():
                    yield Method(name,key,contract,checker,r['source'],r['disabled'],r['uses'])
        if include('quotient'):
            from quotient import CONTRACT
            for channel,r in self.state.get('quotients',{}).items():
                if r['program'] is not None:
                    yield Method('quotient',digest([channel,r['program']]),CONTRACT,
                                 'quotient.project',r['source'],uses=r['uses'])
        if include('relation'):
            for key,r in self.state.get('relations',{}).items():
                yield Method('relation',key,'local_truth_table/v1','relations.conflict',
                             r['source'],uses=r['uses'])
        if include('projection'):
            for key,r in self.state.get('hub',{}).get('rules',{}).items():
                yield Method('projection',key,'minimal_live_set/v1','interfaces.Projection',
                             r['task'],uses=r['transfers'])
        if include('numeric') and 'vocabulary' in self.state:
            import vocabulary
            for key in sorted(vocabulary.available(self.state['vocabulary'])):
                yield Method('numeric',key,'numeric_term','vocabulary.compile_term')
        if include('meta') and self.state.get('meta',{}).get('generator'):
            data = self.state['meta']
            yield Method('meta',digest(data['generator']),'elimination_order',
                         'meta.check.Task',uses=data['uses'])
        if include('bound'):
            slots = self.state.get('obligations',{}).get('slots',{})
            for key in sorted({s['name'] for s in slots.values() if s.get('active')}):
                yield Method('bound',key,'integer_cut','obligations.resolve')

    def find(self,kind,key):
        return next((v for v in self.methods(kind) if v.id==key and not v.disabled),None)

    def resolve(self,method):
        """Look up a currently active program only under its original type."""
        live = self.find(method.kind,method.id)
        if live is None or live.contract!=method.contract or live.checker!=method.checker:
            raise ValueError('inactive or incompatible method')
        key = live.id
        if live.kind in ('shape','inquiry'):
            return self.native(live.kind)['methods'][key]['program']
        if live.kind=='quotient':
            return next(r['program'] for channel,r in self.state['quotients'].items()
                        if digest([channel,r['program']])==key)
        if live.kind=='relation':
            return self.state['relations'][key]['equations']
        if live.kind=='projection':
            return self.state['hub']['rules'][key]['form']
        if live.kind=='meta':
            return self.state['meta']['generator']
        if live.kind=='numeric':
            return self.state['vocabulary']['definitions'][key]
        return self.state['obligations']['methods'][key]
