"""固定第七稿的正例与结构拒绝，先于观察器验证。"""
import unittest

from shape_flow import Graph, Node, reconstruct
from shape_graph import flatten_same_site, terminal_site
from shape_expectations import InputGuards
from shape_observation import build_tree, prepare


def graph(spec):
    return Graph([Node(index, kind, site, tuple(parents), target=target)
                  for index, (kind, site, parents, target) in enumerate(spec)])


class StructureTests(unittest.TestCase):
    def test_delivered_leaf_keeps_original_solver_terms(self):
        trace = [
            {"id": 0, "kind": "entry", "pc": 0, "function": "prop", "depth": 0, "parents": [None, None]},
            {"id": 1, "kind": "end", "pc": 1, "function": "prop", "depth": 0, "parents": [0, None]},
        ]
        path = {"control_events": trace, "return_value": "choice",
                "register_values": {"path_x": "x", "R": "other"},
                "guard_smtlib": "(assert (= x #b1))"}
        reached = ((1,),)
        cell = prepare([path], [reached], {(1,): {}}, lambda *_: {})
        guards = InputGuards({"path_x": 1}, [(0,), (1,)])
        leaf, = build_tree(cell, {}, guards, [path], ["R"])
        self.assertEqual([fact.args for fact in leaf.children], [("(= path_x #b1)",), ("choice",), ("R", "other")])
        self.assertEqual(leaf.evidence.smtlib, "(assert (= x #b1))\n(define-fun path_x () (_ BitVec 1) x)")

    def test_diamond(self):
        actual = graph([
            ("entry", "prop:0", (), None),
            ("fork", "prop:1", (0,), None),
            ("join", "prop:5", (1, 1), None),
            ("leaf", "prop:end", (2,), None),
        ])
        self.assertEqual([node["kind"] for node in reconstruct(actual)], ["fork", "join", "leaf"])

    def test_early_return_rejoins_after_normal_continuation(self):
        actual = graph([
            ("entry", "prop:0", (), None),
            ("fork", "pick:40", (0,), None),
            ("fork", "pick:41", (1,), None),
            ("ret", "pick:42", (2,), "pick:end"),
            ("join", "pick:46", (1, 2), None),
            ("join", "pick:end", (3, 4), None),
            ("leaf", "prop:end", (5,), None),
        ])
        self.assertEqual([node["kind"] for node in reconstruct(actual)], ["fork", "join", "join", "leaf"])

    def test_grouped_merge_with_singleton(self):
        actual = graph([
            ("entry", "prop:0", (), None),
            ("fork", "prop:1", (0,), None),
            ("join", "prop:5", (1, 1), None),
            ("arrival", "prop:5", (1,), None),
            ("leaf", "prop:end", (2,), None),
            ("leaf", "prop:end", (3,), None),
        ])
        tree = reconstruct(actual)
        self.assertEqual([node["kind"] for node in tree], ["fork", "join"])
        self.assertEqual(len(tree[1]["groups"]), 2)

    def test_grouped_merge_can_continue_to_distinct_site(self):
        actual = graph([
            ("entry", "prop:0", (), None),
            ("fork", "prop:1", (0,), None),
            ("join", "prop:5", (1, 1), None),
            ("arrival", "prop:5", (1,), None),
            ("join", "prop:9", (2, 3), None),
            ("leaf", "prop:end", (4,), None),
        ])
        self.assertEqual([node["kind"] for node in reconstruct(actual)], ["fork", "join", "join", "leaf"])

    def test_two_sites_are_not_sequential_when_each_uses_a_subset(self):
        actual = graph([
            ("entry", "prop:0", (), None),
            ("fork", "prop:1", (0,), None),
            ("fork", "prop:3", (1,), None),
            ("fork", "prop:4", (1,), None),
            ("join", "prop:5", (2, 3), None),
            ("join", "prop:9", (2, 3), None),
            ("leaf", "prop:end", (4,), None),
            ("leaf", "prop:end", (5,), None),
        ])
        self.assertIsNone(reconstruct(actual))

    def test_throw_must_match_handler(self):
        actual = graph([
            ("entry", "prop:0", (), None),
            ("fork", "prop:1", (0,), None),
            ("fork", "prop:2", (1,), None),
            ("throw", "prop:3", (2,), "prop:9"),
            ("join", "prop:5", (1, 2), None),
            ("join", "prop:9", (3, 4), None),
            ("leaf", "prop:end", (5,), None),
        ])
        self.assertIsNotNone(reconstruct(actual))


class ConsecutiveJoinTests(unittest.TestCase):
    @staticmethod
    def native(index, kind, parents=(), pc=7):
        return {
            "id": index, "kind": kind, "parents": parents, "pc": pc,
            "function": "prop", "depth": 0, "resume": {"pc": pc, "function_end": False},
        }

    def test_all_links_of_same_position_chain_are_coalesced(self):
        nodes = [self.native(index, "step") for index in range(4)] + [
            self.native(4, "join", (0, 1)),
            self.native(5, "join", (4, 2)),
            self.native(6, "join", (5, 3)),
        ]
        raw = {node["id"]: node for node in nodes}
        joins, origins = flatten_same_site(raw)
        self.assertEqual(set(joins), {6})
        self.assertEqual(raw[6]["parents"], (0, 1, 2, 3))
        self.assertEqual(origins[6], [(4, 0), (4, 1), (5, 1), (6, 1)])

    def test_call_between_same_line_joins_preserves_both(self):
        nodes = [self.native(index, "step") for index in range(3)] + [
            self.native(3, "join", (0, 1)),
            self.native(4, "step", (3,)),
            self.native(5, "join", (4, 2)),
        ]
        raw = {node["id"]: node for node in nodes}
        joins, origins = flatten_same_site(raw)
        self.assertEqual(set(joins), {3, 5})
        self.assertEqual(origins, {})

    def test_uncaught_exception_uses_throw_site_across_calls(self):
        nodes = [
            {**self.native(0, "throw"), "function": "step", "location": {"file": 0, "line1": 19}},
            self.native(1, "arbitrary", (0,)),
            self.native(2, "arbitrary", (1,)),
        ]
        self.assertEqual(terminal_site({node["id"]: node for node in nodes}, 2, "uncaught_exception"), nodes[0])


if __name__ == "__main__":
    unittest.main()
