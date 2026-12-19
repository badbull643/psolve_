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
    def test_strictly_more_solved_and_no_more_wrong(self):
        p = dict(solved=4, wrong=0, paid=100)
        self.assertTrue(I.adopt(p, dict(solved=5, wrong=0, paid=900)))
        self.assertFalse(I.adopt(p, dict(solved=4, wrong=0, paid=10)))
        self.assertFalse(I.adopt(p, dict(solved=6, wrong=1, paid=10)))
        self.assertEqual(min([dict(solved=5, wrong=1, paid=1), dict(solved=5, wrong=0, paid=9)], key=I.key)['wrong'], 0)


if __name__ == '__main__':
    unittest.main()
