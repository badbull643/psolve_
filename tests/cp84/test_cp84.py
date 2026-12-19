import json
import unittest
from cp84_experiment import Campaign,obs,digest
from cp84_worlds import EXAM,TRANSFER
from verify_cp84 import verify_model
from psolve.b_campaign import O,U,Invalid,memory,reduce_search,predict


class CampaignTests(unittest.TestCase):
    def test_state(self):
        m=U.Meter(1000000)
        a=O.Arena(m)
        self.assertIsNone(memory(a,m,obs(EXAM[7],9),1,1))
        p=memory(a,m,obs(EXAM[7],9),2,1)
        self.assertEqual(a.value(p.args[0]),(0,1))
        verify_model(EXAM[7],a.pack(p),'ok',9)
        with self.assertRaises(ValueError):
            verify_model(EXAM[7],a.pack(p),'wrong',9)

    def test_filter(self):
        m=U.Meter(1000000)
        a=O.Arena(m)
        values=obs(EXAM[8],9)
        self.assertIsNone(reduce_search(a,m,values,False))
        p=reduce_search(a,m,values,True)
        verify_model(EXAM[8],a.pack(p),'ok',9)
        self.assertEqual(tuple(predict(a,m,p,41)),obs(EXAM[8],41))

    def test_resume(self):
        s=Campaign([obs(t,9) for t in EXAM])
        for _ in range(31): self.assertTrue(s.step())
        t=Campaign.load(json.loads(json.dumps(s.save())))
        for v in (s,t):
            while v.step(): pass
        self.assertEqual(digest(s.save()),digest(t.save()))
        self.assertEqual(len(t.models),len(EXAM))
        for i,task in enumerate(EXAM):
            verify_model(task,t.models[i],'ok',9)

    def test_transfer(self):
        s=Campaign([obs(EXAM[7],9)])
        while s.step(): pass
        before=digest(s.save())
        child=s.transfer(obs(TRANSFER[0],12),60000)
        self.assertEqual(child.events[-1][1],'reuse')
        verify_model(TRANSFER[0],child.models[0],'ok',12)
        self.assertEqual(before,digest(s.save()))

    def test_revisit(self):
        s=Campaign([obs(EXAM[7],9)])
        # Artificially spend the budget before any model can be built.
        while s.step(cap=1): pass
        self.assertFalse(s.models)
        self.assertTrue(all(e[3]=='cap' for e in s.events))
        s.submit([obs(TRANSFER[0],12)])
        while s.step(): pass
        self.assertEqual(s.events[-1][:2],[0,'reuse'])
        verify_model(EXAM[7],s.models[0],'ok',9)

    def test_stream_dependency(self):
        from psolve.b_streams import Streams,run
        from cp84_streams import independent,probe
        s=Streams([obs(EXAM[8],9)])
        while s.step(): pass
        t=TRANSFER[12]
        self.assertIsNone(probe(s,t,0)['model'])
        rec=probe(s,t)
        self.assertEqual(rec['source'],0)
        a=O.Arena()
        p=a.unpack(rec['model'])
        self.assertEqual(tuple(independent(p,81)),obs(t,81))
        self.assertEqual(tuple(run(a,U.Meter(10**7),p,81)),obs(t,81))

    def test_limits(self):
        with self.assertRaises(Invalid): Campaign([[0]*5])
        with self.assertRaises(Invalid): Campaign([[True]*9])
        s=Campaign([]).transfer(obs(EXAM[8],9),50)
        self.assertEqual(s.cost,50)
        self.assertFalse(s.models)


if __name__=='__main__':
    unittest.main()
