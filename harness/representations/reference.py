"""Direct enumeration of original objects. No profile matrices or fitting."""
from itertools import combinations, product


def reference(label, mission):
    p = mission['parameters']
    n, k = p['n'], p['k']
    if label.startswith('blocks') or label == 'practice':
        b = p['b']
        return sum(sum(word[j:j+b] == word[j+b:j+2*b] for j in range(0, 3*b, b)) == k
                   for word in product(range(p['q']), repeat=n))
    count = 0
    for ones in combinations(range(n), k):
        x = [0]*n
        for j in ones:
            x[j] = 1
        if label.startswith('grid'):
            w = p['w']
            rows = [x[j:j+w] for j in range(0, n, w)]
            original = rows
            def images():
                for i in range(len(rows)):
                    for j in range(w):
                        if i or j:
                            yield [v[j:]+v[:j] for v in rows[i:]+rows[:i]]
        else:
            original = x
            def images():
                for seq, start in ((x, 1), (x[::-1], 0)):
                    for j in range(start, n):
                        yield seq[j:]+seq[:j]
        if label.startswith('weak'):
            count += all(original <= other for other in images())
        else:
            count += all(original < other for other in images())
    return count
