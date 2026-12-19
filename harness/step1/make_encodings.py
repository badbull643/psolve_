"""Literal encodings of problems.md. Same term text for both engines; V114 uses & | ~, V188 uses and/or/not.
Only numbers from the statements are parameters. No derived bounds, lemmas or answers."""
import json
P = {
 'A01': ({'n':40,'gap':2}, "count(S, subsets(integers(1, n)), forall(a, S, NOT member(a + gap, S)))"),
 'A02': ({'n':12}, "count(p, permutations(integers(1, n)), forall(i, integers(1, n), p[i - 1] != i))"),
 'A03': ({'n':12}, "count(s, sequences(integers(0, 1), 2 * n), (count(i, integers(0, 2 * n - 1), s[i] == 0) == n) AND forall(k, integers(0, 2 * n), count(i, integers(0, k - 1), s[i] == 1) <= count(i, integers(0, k - 1), s[i] == 0)))"),
 'A04': ({'c':41}, "minimum(n, integers(1, None), n, exists(d, integers(2, n * n + n + c - 1), (n * n + n + c) % d == 0))"),
 'A05': ({'N':2024}, "total(d, integers(1, N), d, N % d == 0)"),
 'A06': ({'N':1000,'p':2,'q':3,'r':5}, "count(k, integers(1, N), (k % p != 0) AND (k % q != 0) AND (k % r != 0))"),
 'A07': ({'n':30}, "maximum(S, subsets(integers(1, n)), card(S), forall(a, S, forall(b, S, (a == b) OR (b % a != 0))))"),
 'A08': ({'k':24}, "minimum(n, integers(1, None), n, count(d, integers(1, n), n % d == 0) == k)"),
 'A09': ({'s':20,'m':9}, "count(t, tuples(integers(1, None), integers(1, None), integers(1, None)), (t[0] + t[1] + t[2] == s) AND (t[0] <= m) AND (t[1] <= m) AND (t[2] <= m))"),
 'A10': ({'n':20,'k':5}, "count(S, subsets(integers(1, n), k), forall(a, S, NOT member(a + 1, S)))"),
 'A11': ({'c':100,'e':10}, "maximum(n, integers(1, None), n, (n ** 3 + c) % (n + e) == 0)"),
 'A12': ({'N':2026,'m':5}, "count(n, integers(1, N), (n ** 2 + 1) % m == 0)"),
 'A13': ({'n':5}, "count(f, functions(integers(1, n), integers(1, n)), forall(x, integers(1, n), f[f[x]] == x))"),
 'A14': ({'n':10,'k':3}, "count(c, colourings(integers(1, n), k), forall(i, integers(1, n - 1), c[i] != c[i + 1]) AND (c[n] != c[1]))"),
 'A15': ({'lo':1}, "minimum(n, integers(lo + 1, None), n, exists(r, integers(0, None), total(i, integers(1, n), i ** 2) == r * r))"),
 'A16': ({'n':30,'m':3}, "count(S, subsets(integers(1, n)), total(a, S, a) % m == 0)"),
}
for pid,(params,text) in P.items():
    t114 = text.replace(' AND ', ' & ').replace(' OR ', ' | ').replace('NOT ', '~')
    names = sorted(set(params))
    head = ', '.join(names) + ' = ' + ', '.join(f'param("{k}")' for k in names) if len(names)>1 else f'{names[0]} = param("{names[0]}")'
    import re
    binders = sorted(set(re.findall(r'(?:count|total|maximum|minimum|exists|forall|setof|image)\((\w+),', text)))
    vline = ', '.join(binders) + ' = ' + ', '.join(f'var("{b}")' for b in binders) if len(binders)>1 else f'{binders[0]} = var("{binders[0]}")'
    open(f'enc_v114/{pid}.py','w').write(f'# Step 1 literal encoding (Claude). {pid}\nPARAMS = {json.dumps(params)}\n{head}\n{vline}\nPROBLEM = {t114}\n')
    t188 = text.replace(' AND ', ' and ').replace(' OR ', ' or ').replace('NOT ', 'not ')
    json.dump(dict(schema='psolver-v185',kind='evaluate',parameters=params,term=t188),open(f'enc_v188/{pid}.json','w'),indent=1)
print('ok')
