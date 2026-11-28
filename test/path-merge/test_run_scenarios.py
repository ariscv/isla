"""用最小路径 JSON 检查逐输入的事件投影。"""

import tempfile
import tomllib
import unittest
from pathlib import Path
from unittest.mock import patch

from run_scenarios import (CheckError, DEFAULTS, ModeResult, config_text, read_scene,
                           run_profile, semantic_difference, summarize_paths, verify_expected_outcomes)


def memory_read(data, guard, address="#x10"):
    return guard, {
        "operation": "read", "kind": "()", "address": address, "bytes": 1,
        "data": data, "tag": None, "exclusive": False, "ifetch": False,
        "region": "symbolic",
    }


def path(guard="", memory=(), registers=()):
    memory = list(memory)
    return {
        "guard_smtlib": "(declare-const x (_ BitVec 1))\n"
                        "(declare-const byte (_ BitVec 8))\n"
                        "(declare-const free Bool)\n" + guard,
        "return_value": "true",
        "register_values": {"path_x": "x", "out_value": "x"},
        "memory_events": [event for _, event in memory],
        "memory_event_guards": [guard for guard, _ in memory],
        "register_reads": list(registers),
    }


class ProjectEvents(unittest.TestCase):
    scene = {
        "inputs": {"path_x": 1}, "observe": "out_value", "registers": [],
        "ordered_events": False, "ordered_memory_events": True, "register_reads": {},
        "initialized_registers": [], "assertion_failures": [],
    }
    selected = "(= x #b1)"
    bound = "(assert (=> (= x #b1) (= byte #x2a)))"
    baseline = [
        path("(assert (= x #b0))"),
        path("(assert (= x #b1))", [memory_read("#x2a", "true")]),
    ]

    def summarize(self, paths, **overrides):
        return summarize_paths(paths, {**self.scene, **overrides}, 30)[0]

    def test_inactive_memory_value_may_be_unconstrained(self):
        merged = path(self.bound, [memory_read("byte", self.selected)])
        self.assertIsNone(semantic_difference(self.summarize(self.baseline), self.summarize([merged])))

    def test_wrong_read_guard_changes_the_observed_input(self):
        merged = path(self.bound, [memory_read("byte", "false")])
        difference = semantic_difference(self.summarize(self.baseline), self.summarize([merged]))
        self.assertIn("输入 (1,)", difference)

    def test_input_must_determine_the_read_guard(self):
        merged = path("", [memory_read("#x2a", "free")])
        with self.assertRaisesRegex(CheckError, "唯一"):
            self.summarize([merged])

    def test_memory_order_follows_scene(self):
        reads = [memory_read("#x2a", "true"), memory_read("#x7f", "true", "#x20")]
        left, right = [path(memory=reads)], [path(memory=reversed(reads))]
        self.assertIsNotNone(semantic_difference(self.summarize(left), self.summarize(right)))
        self.assertIsNone(semantic_difference(self.summarize(left, ordered_memory_events=False),
                                              self.summarize(right, ordered_memory_events=False)))

    def test_interleaving_differs_even_when_each_event_kind_has_same_sequence(self):
        guard, event = memory_read("#x2a", "true")
        memory = (guard, {**event, "trace_index": 1})
        read = {"register": "R", "accessors": [], "data": "#b1", "guard_smtlib": "true", "trace_index": 0}
        scene = {"register_reads": {"R": 1}, "expected_outcomes": [
            {"input": [x], "values": {"out_value": f"#b{x}"}, "accesses": [
                {"register": "R", "data": "#b1"},
                {"operation": "read", "address": "0x10", "bytes": 1, "data": "0x2a"},
            ]} for x in (0, 1)
        ]}
        correct = self.summarize([path(memory=[memory], registers=[read])], **scene)
        swapped = self.summarize([path(memory=[memory], registers=[{**read, "trace_index": 2}])], **scene)
        verify_expected_outcomes(scene, correct)
        self.assertIsNotNone(semantic_difference(correct, swapped))
        with self.assertRaisesRegex(CheckError, "访问顺序"):
            verify_expected_outcomes(scene, swapped)

    def test_register_read_count_is_checked_for_each_input_in_each_group(self):
        read = {"register": "R", "accessors": [], "data": "x", "guard_smtlib": "true"}
        groups = [path(f"(assert (= x #b{i}))", registers=[read]) for i in (0, 1)]
        self.summarize(groups, register_reads={"R": 1})
        groups[1]["register_reads"] = [{**read, "guard_smtlib": "(= x #b0)"}]
        with self.assertRaisesRegex(CheckError, r"输入 \(1,\).*R.*实际 0"):
            self.summarize(groups, register_reads={"R": 1})

    def test_independent_spec_rejects_shared_missing_input(self):
        scene = {**DEFAULTS, **self.scene, "expected_outcomes": [
            {"input": [0], "values": {"out_value": "#b0"}, "writes": []},
            {"input": [1], "values": {"out_value": "#b1"}, "writes": []},
        ]}
        outcomes = self.summarize(self.baseline[:1])
        with self.assertRaisesRegex(CheckError, "输入域"):
            verify_expected_outcomes(scene, outcomes)

    def test_independent_spec_checks_address_width_data_and_order(self):
        first = {**memory_read("#xaa", "true")[1], "operation": "write"}
        second = {**first, "address": "#x20", "data": "#xbb"}
        outcomes = self.summarize([path(memory=[("true", first), ("true", second)])])
        row = {"input": [0], "values": {"out_value": "#b0"}, "writes": [
            {"address": "0x10", "bytes": 1, "data": "0xaa"},
            {"address": "0x20", "bytes": 1, "data": "0xbb"},
        ]}
        scene = {**DEFAULTS, **self.scene, "expected_outcomes": [
            row, {**row, "input": [1], "values": {"out_value": "#b1"}},
        ]}
        verify_expected_outcomes(scene, outcomes)
        for writes in (list(reversed(row["writes"])), row["writes"][:1],
                       [{**row["writes"][0], "bytes": 2}, row["writes"][1]]):
            with self.subTest(writes=writes), self.assertRaisesRegex(CheckError, "写入序列"):
                verify_expected_outcomes({**scene, "expected_outcomes": [
                    {**row, "writes": writes}, scene["expected_outcomes"][1],
                ]}, outcomes)


class SceneConfiguration(unittest.TestCase):
    def parse(self, header):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "C15-reset.sail"
            source.write_text("// --- TOML\n" + "".join(f"// {line}\n" for line in header.splitlines()) +
                              "// ---\n", encoding="utf-8")
            return read_scene(source)

    def test_long_profile_and_per_option_override(self):
        scene = self.parse('path_merge = { defer_exit_check = false, max_merge_depth = 2 }\n'
                           'const_primops = { "external.name" = "undefined : %bool" }')
        config = tomllib.loads(config_text(scene, "long", "flat"))
        self.assertEqual(Path(config["includes"][-1]).name, "long.toml")
        self.assertEqual(config["execution_limits"]["path_merge"], {
            "enabled": True, "strategy": "flat", "ordered_events": False,
            "defer_exit_check": False, "max_merge_depth": 2,
        })
        self.assertEqual(config["const_primops"], {"external.name": "undefined : %bool"})
        self.assertEqual(len(tomllib.loads(config_text(scene, "default", "off"))["includes"]), 1)

    def test_invalid_primitive_and_mode_override_are_rejected(self):
        for header in ('const_primops = { p = false }', 'path_merge = { strategy = "flat" }'):
            with self.subTest(header=header), self.assertRaises(CheckError):
                self.parse(header)


class ExpectedShapeFailure(unittest.TestCase):
    def results(self, *, errors=(), changed=False):
        baseline = ({(0,): True}, [((0,),)])
        merged = ({(0,): False}, [((0,),)]) if changed else baseline
        with tempfile.TemporaryDirectory() as directory, patch("run_scenarios.run_mode", side_effect=[
            ModeResult(observations=baseline),
            ModeResult(observations=merged, assertions=["形状不符"], errors=list(errors)),
            ModeResult(observations=merged, assertions=["形状不符"]),
        ]):
            return run_profile({**DEFAULTS, "status": "xfail"}, None, "default", None, Path(directory), 30)

    def test_only_shape_difference_is_expected(self):
        self.assertEqual([result.status for result in self.results().values()], ["PASS", "XFAIL", "XFAIL"])
        self.assertEqual(self.results(errors=["执行异常"])["recursive"].status, "FAIL")
        self.assertEqual(self.results(changed=True)["recursive"].status, "FAIL")


if __name__ == "__main__":
    unittest.main()
