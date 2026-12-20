"""Exposed demonstration. Pipe to solve.py rc --stream."""
import json
for degree,periods in [(2,[7,11,13,17]),(3,[7,13,19,31])]:
    for p in periods:
        term=f'total(i,integers({1-degree},100001),(43*i**{degree})%{43*p})'
        answer=sum(43*(i**degree%p) for i in range(1-degree,100002))
        print(json.dumps(dict(mission=dict(schema='psolver-v185',kind='evaluate',
                                           term=term,parameters={}),reference=answer)))
