"""Problems from miniF2F (github.com/openai/miniF2F, Lean 3 statements, test and valid splits), translated into the
problem language when they fall inside it, and only then.

A theorem is taken when every binder is an integer (ℤ) or natural (ℕ) variable or a hypothesis, and its hypotheses
and conclusion use only: numerals, the variables, + - * and ^ with a numeral exponent, % by a positive numeral,
divisibility by a positive numeral, = ≠ < ≤ > ≥, ∧ ∨ ¬ → ↔, and ∀ ∃ over ℤ or ℕ. Natural variables range over
0, 1, 2, ...; a theorem with subtraction over naturals is left out (Lean truncates it), and so is any `/`. With no
integer variable, numerals are naturals, so subtraction leaves such a theorem out too. The claim is: for all the variables, the hypotheses imply the conclusion. Every theorem in miniF2F is true, so
the expected answer is True.

    python3 harness/outside/minif2f.py MINIF2F_DIR --out harness/outside/minif2f.json
"""
import argparse
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'engine'))
import steplang as S                                    # noqa: E402


class Out(Exception):
    pass


TOKEN = re.compile(r'\s*(∀|∃|¬|∧|∨|\\/|/\\|→|↔|≠|≤|≥|<|>|=|∣|\(|\)|,|:|\+|-|\*|\^|%|[0-9]+|[A-Za-z_][A-Za-z_0-9₀-₉\']*|ℤ|ℕ|.)')


def tokens(s):
    out, i = [], 0
    s = s.strip()
    while i < len(s):
        m = TOKEN.match(s, i)
        if not m or not m.group(1).strip():
            if m and m.end() > i:
                i = m.end()
                continue
            raise Out('token')
        out.append(m.group(1))
        i = m.end()
    return [{'\\/': '∨', '/\\': '∧'}.get(t, t) for t in out]


def name(t):
    t = t.replace("'", '_p')
    for a, b in zip('₀₁₂₃₄₅₆₇₈₉', '0123456789'):
        t = t.replace(a, b)
    if not re.match(r'[A-Za-z_][A-Za-z_0-9]*$', t) or t in ('and', 'or', 'not', 'integers', 'forall', 'exists'):
        raise Out('name')
    return 'v_'+t


class Parser:
    def __init__(self, toks, types):
        self.t, self.i, self.types = toks, 0, dict(types)

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def take(self, want=None):
        tok = self.peek()
        if tok is None or (want is not None and tok != want):
            raise Out(f'expected {want}')
        self.i += 1
        return tok

    # propositions, loosest first: ↔, →, ∨, ∧, ¬, atoms and quantifiers
    def prop(self):
        a = self.imp()
        if self.peek() == '↔':
            self.take()
            b = self.prop()
            return f'(({a}) and ({b}) or not ({a}) and not ({b}))'
        return a

    def imp(self):
        a = self.disj()
        if self.peek() == '→':
            self.take()
            b = self.imp()
            return f'(not ({a}) or ({b}))'
        return a

    def disj(self):
        a = self.conj()
        while self.peek() == '∨':
            self.take()
            a = f'({a}) or ({self.conj()})'
        return a

    def conj(self):
        a = self.unary()
        while self.peek() == '∧':
            self.take()
            a = f'({a}) and ({self.unary()})'
        return a

    def unary(self):
        tok = self.peek()
        if tok == '¬':
            self.take()
            return f'not ({self.unary()})'
        if tok in ('∀', '∃'):
            self.take()
            names = []
            while self.peek() not in (':', ',', None):
                names.append(self.take())
            typ = 'ℤ'
            if self.peek() == ':':
                self.take()
                typ = self.take()
            self.take(',')
            if typ not in ('ℤ', 'ℕ') or not names:
                raise Out('quantifier type')
            saved = dict(self.types)
            for n in names:
                self.types[n] = typ
            body = self.prop()
            self.types = saved
            for n in reversed(names):
                dom = 'integers(None,None)' if typ == 'ℤ' else 'integers(0,None)'
                body = f"{'forall' if tok == '∀' else 'exists'}({name(n)},{dom},{body})"
            return body
        # a parenthesised proposition, or a comparison
        if tok == '(':
            save = self.i
            try:
                self.take('(')
                p = self.prop()
                self.take(')')
                if self.peek() in ('=', '≠', '<', '>', '≤', '≥', '∣', '+', '-', '*', '^', '%'):
                    raise Out('was an expression')
                return f'({p})'
            except Out:
                self.i = save
        return self.comparison()

    def comparison(self):
        a = self.expr()
        op = self.take()
        b = self.expr()
        if op == '∣':
            if not re.match(r'^\(?[0-9]+\)?$', a) or int(a.strip('()')) <= 0:
                raise Out('divisor')
            return f'(({b}) % {a.strip("()")} == 0)'
        ops = {'=': '==', '≠': '!=', '<': '<', '>': '>', '≤': '<=', '≥': '>='}
        if op not in ops:
            raise Out('comparison')
        if self.peek() in ops:
            raise Out('chained comparison')
        return f'({a} {ops[op]} {b})'

    def expr(self):
        a = self.term()
        while self.peek() in ('+', '-'):
            op = self.take()
            if op == '-' and self.nat:
                raise Out('natural subtraction')
            a = f'{a} {op} {self.term()}'
        return f'({a})'

    def term(self):
        a = self.factor()
        while self.peek() in ('*', '%'):
            op = self.take()
            b = self.factor()
            if op == '%' and not re.match(r'^\(?[0-9]+\)?$', b):
                raise Out('modulus')
            a = f'{a} {op} {b}'
        return a

    def factor(self):
        base = self.atom()
        if self.peek() == '^':
            self.take()
            e = self.atom()
            if not re.match(r'^\(?[0-9]+\)?$', e) or int(e.strip('()')) > 12:
                raise Out('exponent')
            return f'{base}**{e.strip("()")}'
        return base

    def atom(self):
        tok = self.take()
        if tok == '-':
            return f'(-{self.atom()})'
        if tok == '(':
            e = self.expr()
            if self.peek() == ':':                   # a cast (x : ℤ) changes nothing for these types
                self.take()
                if self.take() not in ('ℤ', 'ℕ'):
                    raise Out('cast')
            self.take(')')
            return e
        if re.match(r'[0-9]+$', tok):
            return tok
        if tok in self.types:
            return name(tok)
        raise Out(f'unknown {tok}')

    @property
    def nat(self):
        # Numerals in a statement with no integer variables are natural numbers in Lean.
        return any(t == 'ℕ' for t in self.types.values()) or not any(t == 'ℤ' for t in self.types.values())


def theorem(header):
    """(name, term) for a theorem in the fragment; raises Out otherwise."""
    m = re.match(r'theorem\s+(\S+)\s*(.*)$', header, re.S)
    nm, rest = m.group(1), m.group(2)
    binders, depth, cur, i = [], 0, '', 0
    while i < len(rest):
        ch = rest[i]
        if ch in '({[' and depth == 0:
            depth, cur = 1, ''
        elif ch in '({[':
            depth += 1
            cur += ch
        elif ch in ')}]' and depth == 1:
            depth = 0
            binders.append(cur)
        elif ch in ')}]':
            depth -= 1
            cur += ch
        elif depth:
            cur += ch
        elif ch == ':':
            concl = rest[i+1:]
            break
        i += 1
    else:
        raise Out('no conclusion')
    types, hyps = {}, []
    for b in binders:
        names, _, typ = b.partition(':')
        typ = typ.strip()
        if typ in ('ℤ', 'ℕ'):
            for n in names.split():
                types[n] = typ
        else:
            hyps.append(typ)
    if not types and hyps:
        raise Out('hypotheses with no variables')
    for bad in ('/', '↑', 'nat.', 'int.', 'real', 'finset', '!', 'abs', '|', 'gcd', 'lcm', 'prime', 'sqrt', '∑', '∏',
                'set', '∈', 'even', 'odd', 'ℝ', 'ℚ', 'ℂ', 'mod', '≡'):
        if any(bad in h for h in hyps+[concl]):
            raise Out(bad)
    parts = []
    for h in hyps+[concl]:
        p = Parser(tokens(h), types)
        parts.append(p.prop())
        if p.peek() is not None:
            raise Out('trailing')
    body = parts[-1] if not hyps else f"not ({' and '.join(f'({h})' for h in parts[:-1])}) or ({parts[-1]})"
    for v in reversed(list(types)):
        body = f"forall({name(v)},{'integers(None,None)' if types[v] == 'ℤ' else 'integers(0,None)'},{body})"
    if S.translate(body) is None:
        raise Out('outside the step language')
    return nm, body


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('src')
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    out, skipped = [], {}
    for split in ('test', 'valid'):
        text = (Path(a.src)/'lean'/'src'/f'{split}.lean').read_text()
        for header in re.findall(r'(theorem\s+\S+.*?):=', text, re.S):
            header = ' '.join(header.split())
            try:
                nm, term = theorem(header)
                out.append(dict(name=nm, split=split, lean=header, term=term, expected=True))
            except (Out, AttributeError, IndexError) as e:
                skipped[str(e)] = skipped.get(str(e), 0)+1
    Path(a.out).write_text(json.dumps(dict(source='github.com/openai/miniF2F lean/src/{test,valid}.lean',
                                           problems=out, skipped=skipped), indent=1, ensure_ascii=False))
    print(len(out), 'translated;', sum(skipped.values()), 'left out')


if __name__ == '__main__':
    main()
