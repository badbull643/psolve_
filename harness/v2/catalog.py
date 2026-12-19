"""Read a V2 --status response and print the active numerical vocabulary."""
import json
import sys


def render(status):
    book = status['inventory'].get('vocabulary', {})
    definitions = book.get('definitions', {})
    active = set(book.get('available', []))
    names = sorted(active, key=lambda k: definitions[k]['order'])
    labels = {name: f'f{i}' for i, name in enumerate(names, 1)}
    symbols = dict(add='+', sub='-', mul='*', div='/')

    def show(expr):
        kind, key, *args = expr
        if kind == 'arg':
            return f'x{key}'
        if kind == 'const':
            return str(args[0])
        if kind == 'call':
            return labels[key]+'('+', '.join(map(show, args))+')'
        return '('+show(args[0])+' '+symbols[key]+' '+show(args[1])+')'

    def binding(arg):
        if isinstance(arg, list):
            return f'{arg[0]}(input[{arg[1]}], input[{arg[2]}])'
        return f'input[{arg}]' if isinstance(arg, int) else arg

    yield f"Revision {status['revision']} · {len(names)} callable definitions"
    for name in names:
        row = definitions[name]
        args = ', '.join(f'x{i}' for i in range(len(row['inputs'])))
        yield ''
        yield f"{labels[name]}({args}) = {show(row['body'])}"
        yield '  '+name
        for key, slot in sorted(book['slots'].items()):
            if slot.get('active') and slot['name'] == name:
                actual = ', '.join(map(binding, slot['args']))
                yield f"  {key} uses {labels[name]}({actual})"
                yield f"  {len(slot['sources'])} checked sources · {slot['hits']} subsequent hits"


if __name__ == '__main__':
    print(*render(json.load(sys.stdin)), sep='\n')
