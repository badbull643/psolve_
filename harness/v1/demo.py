"""Print four input jobs for solve.py v1 --stream, with directly enumerated answers."""
import json


def main():
    for i, degree in enumerate((2, 3, 4, 4)):
        n = 20000+i
        body = '*'.join(['x']*degree)
        statement = dict(schema='psolver-v185', kind='evaluate', parameters=dict(n=n),
                         term=f'total(x,integers(1,n),{body})')
        print(json.dumps(dict(id=f'power-{i+1}', mission=statement,
                              reference=sum(x**degree for x in range(1, n+1)))))


if __name__ == '__main__':
    main()
