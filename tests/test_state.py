"""The engine state: B data, digests, a parent chain, entries built only from the instruction set, and
behaviour that follows the state rather than constants in code."""
import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import solve                         # noqa: E402  (puts engine/ on the path)
import state as S                    # noqa: E402
import own_cases as OC               # noqa: E402

STEP1 = ROOT / 'harness' / 'step1'
ANSWERS = json.loads((STEP1 / 'answers.json').read_text())


class Seed(unittest.TestCase):
    def test_seed_file_matches_code_and_reproduces_the_old_constants(self):
        s = S.load()
        self.assertEqual(s.digest, S.seed().digest)
        self.assertEqual((s.name, s.parent, s.origin), ('seed', '', 'seed'))
        self.assertEqual(s.value('route_order'), ['cp70-hypersection', 'small-cases'])
        self.assertEqual([s.integer(k) for k in ('sc_max_points', 'sc_min_points', 'sc_holdout', 'sc_min_nonzero')],
                         [12, 8, 2, 4])
        self.assertEqual(s.integer('sc_constant_share', left=1001, remaining=2), 500)
        self.assertEqual(s.integer('sc_constant_share', left=1001, remaining=1), 1001)
        self.assertEqual(s.integer('sc_experiment_share', share=1003), 250)
        self.assertEqual(s.integer('sc_experiment_cap', remaining=9), 4)
        self.assertIs(s.value('sc_eligible', stated=3), True)
        self.assertIs(s.value('sc_eligible', stated=2), False)

    def test_save_and_load_round_trip(self):
        s = S.load()
        with tempfile.TemporaryDirectory() as td:
            s.save(Path(td) / 's.json')
            self.assertEqual(S.load(Path(td) / 's.json').digest, s.digest)


class Validity(unittest.TestCase):
    def test_only_instruction_set_operations(self):
        bad = lambda a: a.call('term/mod', a.call('term/var', a.datum('share')), a.call('term/const', a.datum(4)))
        with self.assertRaises(S.InvalidState):
            S.load().derive('bad', 'test', {'sc_experiment_share': bad})

    def test_unbound_input_and_unknown_entry_rejected(self):
        unbound = lambda a: a.call('term/var', a.datum('nonsense'))
        with self.assertRaises(S.InvalidState):
            S.load().derive('bad', 'test', {'sc_experiment_share': unbound})
        with self.assertRaises(S.InvalidState):
            S.load().derive('bad', 'test', {'no_such_entry': 3})

    def test_tampered_file_rejected(self):
        s = S.load()
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / 's.json'
            s.save(p)
            data = json.loads(p.read_text())
            data['packed']['nodes'][-1] = data['packed']['nodes'][-2]
            p.write_text(json.dumps(data))
            with self.assertRaises(Exception):
                S.load(p)


class Adding(unittest.TestCase):
    def test_add_entry_records_parent_and_rejects_duplicates(self):
        seed = S.load()
        child = seed.derive('add', 'human: add oc_enumeration', {}, add={'oc_enumeration': ('enumerate', ())})
        self.assertEqual(child.value('oc_enumeration'), 'enumerate')
        self.assertEqual(child.parent, seed.digest)
        with self.assertRaises(S.InvalidState):
            child.derive('again', 'test', {}, add={'oc_enumeration': ('grow', ())})


class Behaviour(unittest.TestCase):
    def test_derived_state_records_its_parent_and_changes_behaviour(self):
        seed = S.load()
        child = seed.derive('fewer-points', 'test', {'sc_max_points': 9})
        self.assertEqual(child.parent, seed.digest)
        self.assertNotEqual(child.digest, seed.digest)
        r = solve.run(STEP1 / 'enc_v188' / 'A07.json', 1_000_000, reference=ANSWERS['A07'], record='A07',
                      arm='experiments', state=child)
        self.assertEqual(r['state']['digest'], child.digest)
        self.assertEqual(r['routes'][-1]['evidence']['points'], 9)

    def test_counter_options_keep_the_answer_and_change_the_work(self):
        m = json.loads((STEP1 / 'enc_v188' / 'A16.json').read_text())
        seed = S.load()
        other = seed.derive('options', 'test', {'oc_and_order': 'right-first', 'oc_subsets_order': 'by-inclusion'})
        a = OC.evaluate(m, {'n': 9, 'm': 3}, 10**7, seed)
        b = OC.evaluate(m, {'n': 9, 'm': 3}, 10**7, other)
        self.assertEqual(a['value'], b['value'])
        m14 = json.loads((STEP1 / 'enc_v188' / 'A14.json').read_text())
        c = OC.evaluate(m14, {'n': 6, 'k': 3}, 10**7, seed)
        d = OC.evaluate(m14, {'n': 6, 'k': 3}, 10**7, other)
        self.assertEqual(c['value'], d['value'])
        self.assertNotEqual(c['work'], d['work'])

    def test_routes_the_state_does_not_name_still_run(self):
        st = S.load().derive('only-small', 'test', {'route_order': lambda a: a.call(
            'state/seq', a.call('state/symbol', a.datum('small-cases')))})
        r = solve.run(ROOT / 'harness' / 'entry' / 'E2.json', 300_000, record='E2', state=st)
        self.assertEqual(r['status'], 'solved')
        self.assertEqual(r['solved_by'], 'cp70-hypersection')


if __name__ == '__main__':
    unittest.main()
