"""Self-modification machinery: proposals are valid single edits, deterministic, and the adoption rule is strict."""
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'engine'))
import improve as I     # noqa: E402
import state as S       # noqa: E402


class Proposals(unittest.TestCase):
    def test_every_neighbour_is_a_valid_child_state(self):
        seed = S.load()
        pool = I.neighbours(seed)
        self.assertGreater(len(pool), 20)
        digests = set()
        for desc, replace in pool:
            child = seed.derive('t', 'engine: ' + desc, replace)
            self.assertEqual(child.parent, seed.digest)
            self.assertEqual(len(child.entries), len(seed.entries))
            digests.add(child.digest)
        self.assertEqual(len(digests), len(pool))           # every edit gives a distinct state

    def test_sampling_is_deterministic_and_seeded(self):
        seed = S.load()
        a, n = I.propose(seed, 0)
        b, _ = I.propose(seed, 0)
        c, _ = I.propose(seed, 1)
        self.assertEqual([d for d, _ in a], [d for d, _ in b])
        self.assertNotEqual([d for d, _ in a], [d for d, _ in c])
        self.assertEqual(len(a), min(I.PROPOSALS, n))

    def test_untried_edits_come_first(self):
        seed = S.load()
        first, n = I.propose(seed, 0)
        second, _ = I.propose(seed, 0, tried={d for d, _ in first})
        self.assertFalse({d for d, _ in first} & {d for d, _ in second[:min(I.PROPOSALS, n - I.PROPOSALS)]})

    def test_edits_change_the_value_they_name(self):
        seed = S.load()
        pool = dict(I.neighbours(seed))
        child = seed.derive('t', 'test', pool['sc_max_points: 12 -> 24'])
        self.assertEqual(child.integer('sc_max_points'), 24)
        child = seed.derive('t', 'test', pool['sc_experiment_share[1]: 4 -> 8'])
        self.assertEqual(child.integer('sc_experiment_share', share=800), 100)
        child = seed.derive('t', 'test', pool['oc_and_order: as-written -> right-first'])
        self.assertEqual(child.value('oc_and_order'), 'right-first')


class Adoption(unittest.TestCase):
    def test_more_solved_or_same_solved_with_less_work_never_more_wrong(self):
        p = dict(solved=4, wrong=0, paid=100)
        self.assertTrue(I.adopt(p, dict(solved=5, wrong=0, paid=900)))
        self.assertTrue(I.adopt(p, dict(solved=4, wrong=0, paid=99)))
        self.assertFalse(I.adopt(p, dict(solved=4, wrong=0, paid=100)))
        self.assertFalse(I.adopt(p, dict(solved=3, wrong=0, paid=1)))
        self.assertFalse(I.adopt(p, dict(solved=6, wrong=1, paid=10)))
        self.assertGreater(I.gain(p, dict(solved=5, wrong=0, paid=900)), I.gain(p, dict(solved=4, wrong=0, paid=1)))
        self.assertEqual(min([dict(solved=5, wrong=1, paid=1), dict(solved=5, wrong=0, paid=9)], key=I.key)['wrong'], 0)


class Knowledge(unittest.TestCase):
    def test_state_carries_knowledge_in_its_digest(self):
        import knowledge as K
        seed = S.load()
        self.assertIsNone(seed.knowledge())
        k, work = K.build(None, [[1, 2, 3, 4, 5, 6, 7, 8], [1, 1, 2, 3, 5, 8, 13, 21]])
        self.assertGreater(work, 0)
        self.assertEqual(k, K.build(None, [[1, 2, 3, 4, 5, 6, 7, 8], [1, 1, 2, 3, 5, 8, 13, 21]])[0])
        child = seed.derive('k', 'test', {}, knowledge=k)
        self.assertNotEqual(child.digest, seed.digest)
        self.assertEqual(child.knowledge(), k)
        grandchild = child.derive('k2', 'test', {'sc_max_points': 13})
        self.assertEqual(grandchild.knowledge(), k)          # edits keep the knowledge
        import tempfile, pathlib
        with tempfile.TemporaryDirectory() as td:
            child.save(pathlib.Path(td) / 'k.json')
            self.assertEqual(S.load(pathlib.Path(td) / 'k.json').knowledge(), k)

    def test_learner_starts_from_the_knowledge(self):
        import knowledge as K
        k, _ = K.build(None, [[1, 1, 2, 3, 5, 8, 13, 21, 34, 55]])
        self.assertGreater(len(k['library']), 0)
        s = K.campaign([[2, 1, 3, 4, 7, 11, 18, 29]], k)
        self.assertEqual(s.library, k['library'])
        self.assertEqual(K.campaign([[2, 1, 3, 4, 7, 11, 18, 29]], None).library, [])


if __name__ == '__main__':
    unittest.main()
