"""Two lessons, a new construction, then a transfer. Pipe to solve.py rc --stream."""
import json


def job(label, term, answer):
    return dict(id=label, mission=dict(schema='psolver-v185', kind='evaluate',
                term=term, parameters={}), reference=answer)


def demo():
    n = 100001
    for label, body, fn in (
        ('discover','(43*i)%215',lambda i: (43*i)%215),
        ('compare','(37*i)//259',lambda i: i//7),
        ('compose','((41*i)//205)%7',lambda i: (i//5)%7),
        ('transfer','((41*i)//205)%11',lambda i: (i//5)%11)):
        yield job(label,f'total(i,integers(1,{n}),{body})',sum(map(fn,range(1,n+1))))
    yield job('change','total(i,integers(1,102571),if_(i*i<19*19*19*19,1,2))',204782)


if __name__ == '__main__':
    for data in demo():
        print(json.dumps(data))
