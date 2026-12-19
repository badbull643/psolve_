"""The task generator's references must agree with the boundary's evaluator on small instances, and every
generated mission must enter the boundary and the engine."""
import json
import random
import sys
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'engine'))
sys.path.insert(0, str(ROOT / 'tasks'))

import generator as G                                   # noqa: E402
from boundary.convert import to_v114, validate          # noqa: E402
from boundary.session import evaluate                   # noqa: E402

SMALL = dict(subsets=lambda rng: G.subsets_task(rng, n=rng.randint(5, 10)),
             smallest=lambda rng: G.smallest_task(rng),
             strings=lambda rng: G.strings_task(rng, n=rng.randint(4, 8)),
             arithmetic=lambda rng: G.arithmetic_task(rng, N=rng.randint(30, 300)),
             permutations=lambda rng: G.permutations_task(rng, n=rng.randint(4, 6)))


class ReferencesAgreeWithEvaluator(unittest.TestCase):
    def check(self, family, count):
        rng = random.Random(1000 + len(family))
        kinds = set()
        for _ in range(count):
            m, ref, meta = SMALL[family](rng)
            kinds.update(meta['kinds'])
            r = evaluate(to_v114(m), m['parameters'], 20_000_000)
            self.assertEqual(r.get('status'), 'done', (family, m, r))
            self.assertEqual(r['value'], ref, (family, m))
        return kinds

    def test_subsets(self):
        self.assertEqual(self.check('subsets', 24), {'gap', 'summod', 'card', 'balanced'})

    def test_smallest(self):
        self.assertEqual(self.check('smallest', 16), {'poly', 'divisors', 'triangular', 'order'})

    def test_strings(self):
        self.assertEqual(self.check('strings', 16), {'runs', 'pattern'})

    def test_arithmetic(self):
        self.assertEqual(self.check('arithmetic', 16), {'summod', 'squares', 'floor', 'either'})

    def test_permutations(self):
        self.assertEqual(self.check('permutations', 10), {'adjacent', 'displacement'})


class Batches(unittest.TestCase):
    def test_deterministic_and_seed_dependent(self):
        a = G.generate(7, 3, G.FAMILIES)
        self.assertEqual(a, G.generate(7, 3, G.FAMILIES))
        self.assertNotEqual(a, G.generate(8, 3, G.FAMILIES))
        self.assertNotEqual(G.seed_for('s', 0, 0), G.seed_for('s', 0, 1))
        self.assertNotEqual(G.seed_for('s', 0, 0), G.seed_for('s', 1, 0))
        self.assertNotEqual(G.seed_for('s', 0, 0), G.seed_for('s', 0, 0, held_out=True))

    def test_full_size_batch_is_quick_and_every_mission_enters(self):
        from psolve import base_engine as B, base_objects as O, universal_discovery as U
        t = time.perf_counter()
        tasks = G.generate(G.seed_for('test', 0, 0), 5, G.FAMILIES)
        self.assertLess(time.perf_counter() - t, 60)
        self.assertEqual(len(tasks), 25)
        for task in tasks:
            validate(task['mission'])
            to_v114(task['mission'])
            a = O.Arena(U.Meter(10 ** 7))
            q = B.mission_task(a, task['mission'])
            B.freeze_params(a, q.args[0], a.value(q.args[1]))
            self.assertIsInstance(task['reference'], int)
            json.dumps(task)


if __name__ == '__main__':
    unittest.main()
