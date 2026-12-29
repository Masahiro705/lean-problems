"""Regression checks for the standalone explorer. Run python3 -m unittest."""
import json
import unittest
from fractions import Fraction
from pathlib import Path

from search import branch, compatible, compress, conflicts, decode, local, small, verify


def certificate(n):
    path = Path(__file__).with_name(f"J{n:03}.json")
    return json.loads(path.read_text(encoding="utf-8"))


class TestCertificates(unittest.TestCase):
    def test_scores(self):
        for j, target in [(25, "283/700"), (35, "2599/5600"), (55, "2792641/5405400"),
                          (149, "146258220493877/231282018717750"),
                          (150, "4043305624291/6378352013250")]:
            with self.subTest(j=j):
                blocks = certificate(j)
                self.assertEqual(blocks[-1][0], j)
                self.assertEqual(verify(blocks, expanded=True)[0], Fraction(target))

    def test_rejections(self):
        for blocks in ([], [[0, []]], [[1, []], [1, []]], [[1, [True]]],
                       [[1, [1, 1]]], [[2, [1, 3]]], [[4, [1, 2, 4]]],
                       [[3, [1, 2, 3]], [6, [2, 3, 6]]]):
            with self.assertRaises(ValueError):
                verify(blocks)

    def test_negative_jump(self):
        self.assertEqual(verify([[1, [1]], [2, []]]), (Fraction(-1), {2: -2}))

    def test_small_search(self):
        self.assertEqual(compress(small()), certificate(55))

    def test_hypergraph(self):
        # Compare all 2^n subsets with direct ordered products.
        for n in range(1, 11):
            for parents in ([], [(1, 2, 3)], [(1, 3, 4, 5, 6, 7), (2, 3, 5, 7, 8, 9, 10)]):
                edges = conflicts(n, parents)
                largest = 0
                for mask in range(1 << n):
                    row = decode(mask, n)
                    valid = compatible(row, row) and all(compatible(row, p) for p in parents)
                    self.assertEqual(valid, all(mask & edge != edge for edge in edges))
                    if valid:
                        largest = max(largest, len(row))
                self.assertIsNotNone(next(branch(n, parents, largest), None))
                self.assertIsNone(next(branch(n, parents, largest+1), None))
                for row in local(n, parents, 100, seed=796):
                    self.assertTrue(compatible(row, row) and all(compatible(row, p) for p in parents))


if __name__ == "__main__":
    unittest.main()
