"""V116: a small inspectable proof-object layer over the existing term language.

Rules are declared, not learned. Derivations are conditional sequents: their
premises are part of the result, never silently asserted. Replaying a rule
checks derivation structure, not the truth of the premises in a problem.
The portable codec intentionally refuses opaque Python and unsupported values.
"""
from dataclasses import dataclass
from fractions import Fraction
import json
from . import terms as TM


def encode(value):
    if isinstance(value, Operation): return ['operation', value.to_data()]
    if isinstance(value, Derivation): return ['derivation', value.to_data()]
    if isinstance(value, Procedure): return ['procedure', value.to_data()]
    if isinstance(value, TM.Node):
        return ['term', value.op, [encode(a) for a in value.args]]
    if value is None: return ['none']
    if type(value) in (bool, int, str): return [type(value).__name__, value]
    if isinstance(value, Fraction): return ['fraction', value.numerator, value.denominator]
    if type(value) is tuple: return ['tuple', [encode(a) for a in value]]
    if type(value) is frozenset:
        return ['frozenset', sorted((encode(a) for a in value), key=lambda a: json.dumps(a, sort_keys=True))]
    raise TypeError(f'not a portable proof value: {type(value).__name__}')


def decode(data):
    kind, *p = data
    if kind == 'operation':
        op = p[0]; return Operation(op['name'], tuple(op['input_types']), op['output_type'], op['definition'])
    if kind == 'derivation': return Derivation.from_data(p[0])
    if kind == 'procedure': return Procedure.from_data(p[0])
    if kind == 'term': return TM.Node(p[0], *[decode(a) for a in p[1]])
    if kind == 'none': return None
    if kind in ('bool', 'int', 'str'):
        if type(p[0]).__name__ != kind: raise ValueError('literal type mismatch')
        return p[0]
    if kind == 'fraction': return Fraction(*p)
    if kind == 'tuple': return tuple(decode(a) for a in p[0])
    if kind == 'frozenset': return frozenset(decode(a) for a in p[0])
    raise ValueError(f'unknown proof value: {kind}')


def same(a, b):
    """Structural equality (not a claim of mathematical equivalence)."""
    return encode(a) == encode(b)


@dataclass(frozen=True)
class Operation:
    name: str
    input_types: tuple
    output_type: str
    definition: str

    def to_data(self):
        return dict(name=self.name, input_types=list(self.input_types), output_type=self.output_type,
                    definition=self.definition)


@dataclass(frozen=True, eq=False)
class Derivation:
    operation: Operation
    source: TM.Node
    arguments: tuple
    premises: tuple
    conclusion: TM.Node

    def to_data(self):
        return dict(operation=self.operation.to_data(), source=encode(self.source),
                    arguments=encode(self.arguments), premises=encode(self.premises),
                    conclusion=encode(self.conclusion))

    @classmethod
    def from_data(cls, data):
        op = data['operation']
        return cls(Operation(op['name'], tuple(op['input_types']), op['output_type'], op['definition']),
                   decode(data['source']), decode(data['arguments']), decode(data['premises']),
                   decode(data['conclusion']))

    def verify(self):
        try:
            expected = apply(self.operation.name, self.source, *self.arguments)
            return self.to_data() == expected.to_data()
        except (ValueError, TypeError, KeyError, IndexError, AttributeError):
            return False


@dataclass(frozen=True, eq=False)
class Procedure:
    """A reified sequence of typed operation calls on the previous result.

    This is inspectable and executable, not yet a learned program. A sequence
    of syntactic transformations is not automatically a logical deduction.
    """
    calls: tuple

    def to_data(self):
        return [dict(operation=encode(op), arguments=encode(args)) for op, args in self.calls]

    @classmethod
    def from_data(cls, data):
        return cls(tuple((decode(step['operation']), decode(step['arguments'])) for step in data))

    def run(self, source):
        trace = []
        for op, args in self.calls:
            if OPERATIONS.get(op.name) != op: raise ValueError('unknown operation definition')
            d = apply(op.name, source, *args)
            trace.append(d)
            source = d.conclusion
        return tuple(trace)


SUBSTITUTE = Operation('substitute', ('Term', 'VariableName', 'Term'), 'Term',
                       'Capture-avoiding substitution; replacement is not itself substituted.')
INSTANTIATE_ONE = Operation('instantiate_one', ('UniversalStatement', 'Term'), 'ConditionalStatement',
                            'Universal elimination, retaining the membership premise.')
INSTANTIATE = Operation('instantiate', ('UniversalStatement', 'Term*'), 'ConditionalStatement',
                        'Compose universal elimination with explicit membership premises.')
CONJUNCT = Operation('conjunct', ('Conjunction', 'Index'), 'Statement',
                     'Conjunction elimination: retain the selected true conjunct.')
UNNAME = Operation('unname', ('NamedStatement',), 'Statement',
                   'Remove a display-only name from a statement.')
OPERATIONS = {o.name: o for o in (SUBSTITUTE, INSTANTIATE_ONE, INSTANTIATE, CONJUNCT, UNNAME)}


def instantiation_procedure(arguments):
    return Procedure(tuple((INSTANTIATE_ONE, (arg,)) for arg in arguments))


def apply(name, source, *arguments):
    op = OPERATIONS[name]
    if not isinstance(source, TM.Node): raise TypeError('source must be a term')
    if name == 'substitute':
        variable, value = arguments
        if not isinstance(variable, str) or not isinstance(value, TM.Node): raise TypeError('bad substitution arguments')
        return Derivation(op, source, arguments, (), TM.substitute(source, variable, value))
    if name == 'conjunct':
        index, = arguments
        if source.op != 'and' or type(index) is not int or index not in (0, 1):
            raise ValueError('not a conjunction projection')
        return Derivation(op, source, arguments, (source,), source.args[index])
    if name == 'unname':
        if arguments or source.op != 'named': raise ValueError('not a named statement')
        return Derivation(op, source, arguments, (source,), source.args[1])
    if name == 'instantiate_one':
        value, = arguments
        if not isinstance(value, TM.Node) or source.op != 'forall': raise ValueError('not a universal instance')
        binder, domain, body = source.args
        return Derivation(op, source, arguments, (source, TM.member(value, domain)),
                          TM.substitute(body, binder.args[0], value))
    if not arguments: raise ValueError('need at least one instance')
    steps = instantiation_procedure(arguments).run(source)
    # Each step's universal premise is the preceding conclusion. Only the
    # original statement and the membership assumptions remain undischarged.
    return Derivation(op, source, arguments, (source, *(d.premises[1] for d in steps)), steps[-1].conclusion)
