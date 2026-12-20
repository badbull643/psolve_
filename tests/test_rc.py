"""Adversarial regressions, exact fold comparisons and deployment receipts."""
import json
from pathlib import Path
import random
import tempfile
import unittest

import rc_worker
from openlab import evolve, lab
from openlab.seed import bind, q, request, seq
from shape import kernel, learn, programs
from tests.test_full import mission
from tests.test_meta import trial as finite


def total(expr, n=100001):
    return mission('total(i,integers(1,n),'+expr+')',n=n)


def rival():
    # Handwritten two-regime challenger from the earlier selection diagnostic.
    n = q('$n')
    p = ['list','if',['list','<',n,'$split'],['list','*','$a',n],
         ['list','+',['list','*','$b',n],'$c']]
    solve = ['if',['=','$a','$b'],0,
             bind('$split',['//','$c',['-','$a','$b']],request('test',p))]
    solve = bind('$c',['-','$y',['*',512,'$b']],solve)
    solve = bind('$b',['-','$y',request('probe',511)],solve)
    solve = bind('$y',request('probe',512),solve)
    solve = bind('$a',request('probe',1),solve)
    return seq(['map',['range',1,15],request('probe','$it')],solve)


class Cover(unittest.TestCase):
    def answer(self, v, ref, policy=programs.DIRECT):
        r = kernel.attempt(v,policy,300000)
        self.assertEqual(r['paid'],sum(r['ledger'].values()))
        self.assertEqual(r.get('answer'),ref,r)
        self.assertIs(type(r['answer']),type(ref))
        return r['evidence']

    def test_differential_folds(self):
        rng = random.Random(89131)
        for _ in range(35):
            a,b,d,h = rng.randrange(-20,2),rng.randrange(22,60),rng.randrange(2,10),rng.randrange(12,150)
            domain = f'i,integers({a},{b})'
            guard = f'(i*i<{h} or i%{d}==1) and i!=0'
            values = [i for i in range(a,b+1) if (i*i<h or i%d==1) and i!=0]
            self.answer(mission(f'count({domain},{guard})'),len(values))
            self.answer(mission(f'exists({domain},{guard})'),bool(values))
            self.answer(mission(f'forall({domain},{guard})'),len(values)==b-a+1)
            expr = f'if_(i<=2,abs(i*i-7),(i*i-3*i)//{d})'
            xs = [abs(i*i-7) if i<=2 else (i*i-3*i)//d for i in values]
            for kind,fn in [('minimum',min),('maximum',max),('total',sum)]:
                self.answer(mission(f'{kind}({domain},{expr},{guard})'),fn(xs))

    def test_nested_integer_projection(self):
        rng = random.Random(329876)
        for _ in range(50):
            a,b,c,d = [rng.randint(1,8) for _ in range(4)]
            e = rng.randint(-20,20)
            term = (f'total(i,integers(-12,23),count(j,integers(-i-2,i+5),'
                    f'{a}*j>{b}*i+{e} and {c}*j<={d}*i+2))')
            ref = sum(a*j>b*i+e and c*j<=d*i+2
                      for i in range(-12,24) for j in range(-i-2,i+6))
            self.answer(mission(term), ref)
        v=total('count(j,integers(0,i),j*j<i)')
        self.assertNotIn('answer',kernel.attempt(v,programs.DIRECT,10000))

    def test_boundaries(self):
        for op,k in [('<',360),('<=',361)]:
            ev = self.answer(total(f'if_(i*i{op}19*19*19*19,1,2)',102571),205142-k)
            self.assertTrue(ev['questions'])
            self.assertEqual(ev['covered'],102571)
        self.answer(mission('forall(i,integers(4,1),i<0)'),True)
        self.answer(mission('total(i,integers(-4,-4),i*i)'),16)
        self.answer(total('i*i',10**12),sum_squares(10**12))
        # The signal returns to its original value. Guessing a boundary
        # incorrectly must not skip a hidden island.
        self.answer(total('if_((i-71)*(i-71)<4,5,0)',200),15)

    def test_incomplete_cells_and_exhaustion(self):
        for v in (mission('minimum(i,integers(3,2),i)'),total('i//0'),
                  total('i%0'),mission('count(i,integers(1,None),i<2)')):
            self.assertNotIn('answer',kernel.attempt(v,programs.DIRECT,50000))
        for p in (['list','cut',0], ['list','stride',1], ['list','stride',999],
                  ['list','cut',100001], ['while',1,1,1], 36):
            self.assertNotIn('answer',kernel.attempt(total('i%5'),p,30000))
        for cap in (0,1,100,200,400):
            r = kernel.attempt(total('i%43'),programs.DIRECT,cap)
            self.assertLessEqual(r['paid'],cap)
            self.assertEqual(r['paid'],sum(r['ledger'].values()))
            self.assertNotIn('answer',r)

    def test_shared_contest(self):
        x = total('if_(i*i<19*19*19*19,1,2)',102571)
        d = lab.initial()
        parent,_ = lab.attempt(x,d,140000)
        p = rival()
        self.assertEqual(parent['answer'],102571)
        self.assertEqual(lab.attempt(x,d,140000,agent=p)[0]['answer'],204782)
        old = evolve.study(lab.initial(),x,parent,[p],1800000)
        self.assertTrue(old['trials'][0]['results'][0]['survived'])
        new = evolve.study(d,x,parent,[p],1800000,shared=True)
        self.assertIn('conflict',new['trials'][0]['results'][0])
        self.assertEqual(new['work'],sum(new['ledger'].values()))
        self.assertEqual(d['agent'],p)


def sum_squares(n):
    return n*(n+1)*(2*n+1)//6


class Live(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Path(tmp.name)/'rc.db'
        self.path = self.db.with_suffix('.json')

    def job(self,v,ref,mode='full',research=240000,cap=100000):
        self.path.write_text(json.dumps(v))
        with rc_worker.Session(self.db) as s:
            r=s.process(self.path,cap,reference=ref,research=research,details=True,mode=mode)
        self.assertEqual(r['solve'],sum(r['report']['ledger'].values()))
        self.assertLessEqual(r['solve'],cap)
        self.assertEqual(r['paid'],r['solve']+r['research']['work'])
        self.assertLessEqual(r['research']['work'],research)
        self.assertLessEqual(r['boundary']['submissions'],1)
        return r

    def status(self):
        with rc_worker.Session(self.db) as s:
            return s.status()

    def test_researcher_produces_later_method_and_checked_use(self):
        n=100001
        a = self.job(total('(43*i)%215'),sum((43*i)%215 for i in range(1,n+1)))
        self.assertIn('nominate',a['research']['shape'])
        b = self.job(total('(37*i)//259'),sum(i//7 for i in range(1,n+1)))
        result = b['research']['shape']
        self.assertLess(result['adopt']['current'],result['adopt']['previous'])
        self.assertNotEqual(result['adopt']['source'],result['adopt']['validation'])
        c = self.job(total('((41*i)//205)%7'),sum((i//5)%7 for i in range(1,n+1)))
        receipt = c['research']['shape']
        self.assertEqual(receipt['incumbent']['generator'],result['adopt']['child'])
        self.assertEqual(receipt['incumbent']['donor'],result['method'])
        expected = sum((i//5)%11 for i in range(1,n+1))
        job = total('((41*i)//205)%11')
        r = self.job(job,expected)
        self.assertEqual(r['status'],'solved')
        self.assertEqual(r['research']['shape_verified_use'],receipt['method'])
        self.assertEqual(r['report']['routes'][0]['evidence']['generation'],1)
        before = self.status()
        self.assertEqual(self.job(job,expected,'frozen')['status'],'solved')
        self.assertEqual(before['digest'],self.status()['digest'])
        wrong = self.job(job,-1)
        self.assertEqual(wrong['research']['shape_quarantine'],receipt['method'])
        self.assertNotIn('reference',json.dumps(self.status()['inventory']['shape']))

    def test_controls_snapshots_study_and_rollback(self):
        v = total('(43*i)%215')
        ref = sum((43*i)%215 for i in range(1,100002))
        for mode in ('memory','frozen','direct','off'):
            self.job(v,ref,mode)
            self.assertFalse(self.status()['inventory']['shape']['pending'])
        self.job(v,ref,research=0)
        pending = self.status()
        with rc_worker.Session(self.db) as s:
            s.generation('before')
            self.assertLessEqual(s.study(2)['paid'],2)
            self.assertEqual(s.study(200000,fixed=True)['research']['rounds'][0]['decision'],'certified')
            after = s.status()
            self.assertIsNone(after['inventory']['shape']['nominee'])
            s.generation('before',restore=True)
            self.assertEqual(s.status()['digest'],pending['digest'])
            self.assertEqual(s.rollback()['digest'],after['digest'])
            self.assertGreater(s.status()['paid'],pending['paid'])
            with self.assertRaises(ValueError):
                s.generation('../bad')

    def test_inherited_portfolio_and_unsupported_modes(self):
        for mode in ('full','fixed','memory','frozen','direct','off','explore'):
            r = self.job(finite(8),3*2**7,mode,research=20000)
            self.assertIn('meta',[row['name'] for row in r['report']['routes']])
            self.assertIn(r['route'],('meta','invention'))
            self.assertEqual(r['status'],'solved')
        self.job(total('i%5'),0,cap=1)

    def test_resume_malformed_shape(self):
        d=learn.initial()
        d['version']=7
        with self.assertRaises(ValueError):
            learn.check(d)
