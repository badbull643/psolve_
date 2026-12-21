"""The regular CLI and the Python API must select the same coordinated worker."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import questions_worker
import rc_worker
import solve
from tests.test_entry import ROOT, STEP1, ANSWERS

FIRST = ROOT/'harness/questions/same-job.json'
NEXT = ROOT/'harness/questions/later-job.json'


class Defaults(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)
        self.db = self.folder/'state.db'

    def cli(self, *args, data=''):
        raw = subprocess.check_output([sys.executable, ROOT/'solve.py', *args], cwd=self.folder,
                                      text=True, input=data)
        return [json.loads(row) for row in raw.splitlines()] if args[0]=='rc' else json.loads(raw)

    def rc(self, *args, **kwargs):
        return self.cli('rc','--db',self.db,*args,**kwargs)

    def test_in_memory_repair_is_charged_once(self):
        args = (FIRST,'--budget','20000','--reference','12406779')
        row = self.cli(*args)
        self.assertEqual(row, self.cli(*args,'--hub'))
        self.assertEqual(row, solve.run(FIRST,20000,reference=12406779))
        self.assertTrue(row['hub']['transient'])
        self.assertEqual(row['status'],'solved')
        self.assertFalse(row['hub']['goals'][0]['events'][-1]['published'])
        self.assertGreater(row['discovery']['work'],0)
        self.assertEqual(row['discovery']['work'],row['routes'][0]['ledger']['shape/discovery'])
        self.assertEqual(row['paid'],sum(row['ledger'].values()))
        self.assertLessEqual(row['paid'],20000)
        self.assertEqual(list(self.folder.iterdir()),[])

    def test_policy_controls_and_exclusive_flags(self):
        args = (FIRST,'--budget','20000','--reference','12406779')
        for flag, name in (('--no-hub','combined'),('--legacy','seed'),('--integrated','integrated')):
            r = self.cli(*args,flag)
            self.assertNotIn('hub',r)
            self.assertEqual(r['state']['name'],name)
        with self.assertRaises(subprocess.CalledProcessError):
            subprocess.check_output([sys.executable,ROOT/'solve.py',*args,'--hub','--no-hub'],
                                    stderr=subprocess.PIPE)
        self.assertEqual(rc_worker.Session.default_mode,'full')

    def test_fallback_keeps_the_same_boundary(self):
        path = STEP1/'enc_v188/A09.json'
        old = solve.run(path,200000,reference=ANSWERS['A09'],use_hub=False)
        self.assertEqual(old['status'],'unsolved')
        row = solve.run(path,200000,reference=ANSWERS['A09'],max_submissions=1)
        self.assertEqual((row['solved_by'],row['boundary']['submissions']),('obligations',1))
        self.assertEqual(row['paid'],sum(row['ledger'].values()))
        self.assertLessEqual(row['paid'],200000)

    def test_no_extra_work_on_cutoff_or_rejection(self):
        for cap in (1,31,256,2000,20000):
            r = solve.run(FIRST,cap,reference=-1,max_submissions=1)
            self.assertLessEqual(r['paid'],cap)
            self.assertEqual(r['paid'],sum(r['ledger'].values()))
            self.assertLessEqual(r['boundary']['submissions'],1)
            self.assertNotEqual(r['status'],'solved')
            self.assertFalse(any(t['status']=='error' for t in r['routes']))
        self.assertEqual(r['status'],'wrong')
        self.assertFalse(r['hub']['goals'][0]['events'][-1]['published'])

    def test_cli_default_research_and_frozen_restart(self):
        row, = self.rc(FIRST,'--budget','20000','--reference','12406779')
        self.assertEqual((row['mode'],row['status'],row['budget']),('hub','solved',18000))
        self.assertLessEqual(row['research']['work'],2000)
        self.assertGreater(row['research']['discovery']['work'],0)
        self.assertEqual(row['paid']+row['remaining_budget'],20000)
        before, = self.rc('--status')
        later, = self.rc(NEXT,'--mode','hub-frozen','--budget','20000','--reference','43057616')
        self.assertEqual((later['status'],later['research']['work']),('solved',0))
        after, = self.rc('--status')
        self.assertEqual(before['digest'],after['digest'])

    def test_queue_and_stream(self):
        batch = ''.join(json.dumps(dict(mission=str(path),reference=ref))+'\n'
                        for path,ref in [(FIRST,12406779),(NEXT,43057616)])
        q = self.folder/'queue.jsonl'
        q.write_text(batch)
        jobs = self.rc('--queue',q,'--budget','40000')
        self.assertEqual(len(jobs),2)
        self.assertTrue(all(j['mode']=='hub' and j['status']=='solved' for j in jobs))
        self.assertLessEqual(jobs[0]['research']['work'],2000)
        self.assertEqual(sum(j['paid'] for j in jobs)+jobs[-1]['remaining_budget'],40000)
        job, = self.rc('--stream','--budget','20000','--research-budget','0',data=batch.splitlines()[1])
        self.assertEqual((job['mode'],job['budget'],job['research']['work']),('hub',20000,0))

    def test_worker_study_ask_and_explicit_controls(self):
        item = ROOT/'harness/questions/decision.json'
        asked, = self.rc('--ask',item,'--budget','10000')
        self.assertEqual(asked['mode'],'hub')
        with questions_worker.Session(self.db) as s:
            self.assertEqual(s.process(FIRST,20000,reference=12406779,research=18000)['mode'],'hub')
            self.assertEqual(s.study(1000)['mode'],'hub')
        studied, = self.rc('--study','--budget','1000','--mode','full')
        self.assertEqual(studied['mode'],'full')
        job, = self.rc(FIRST,'--budget','20000','--mode','full','--reference','12406779')
        self.assertNotIn('hub',job)
        self.assertEqual(job['budget'],20000)
        job, = self.rc(FIRST,'--budget','20000','--per-task','20000','--reference','12406779')
        self.assertEqual((job['budget'],job['research']['work']),(20000,0))
