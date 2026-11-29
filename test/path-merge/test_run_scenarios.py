"""用最小路径 JSON 检查逐输入的事件投影。"""

import tempfile
import tomllib
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

from run_scenarios import (CheckError, DEFAULTS, ModeResult, config_text, read_scene,
                           run_mode, run_profile, semantic_difference, summarize_paths, verify_expected_outcomes,
                           verify_loop_observations)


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


def parse_scene(header, name="C15-reset.sail"):
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / name
        source.write_text("// --- TOML\n" + "".join(f"// {line}\n" for line in header.splitlines()) +
                          "// ---\n", encoding="utf-8")
        return read_scene(source)


class SceneConfiguration(unittest.TestCase):
    def test_long_profile_and_per_option_override(self):
        scene = parse_scene('path_merge = { defer_exit_check = false, max_merge_depth = 2 }\n'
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
                parse_scene(header)

    def test_loop_metadata_checks_exact_value_types(self):
        self.assertEqual(parse_scene("symbolic_loop_decisions = 0", "L1-loop.sail")["symbolic_loop_decisions"], 0)
        for header in ("symbolic_loop_decisions = true", "decided_read_ite_refs = -1",
                       'loop_entries = [{ function = "step", arg = 0, values = [true] }]',
                       'inputs = { path_cfg = 2 }\nround_guard = { function = "step", arg = 0, '
                       'input = "path_cfg", rounds = [{ value = 0, bits = [2] }] }',
                       'symbolic_loop_report = { function = "spin", line = false, symbol = "repeat" }',
                       'tail_function = "step"\ntail_function_calls = { off = 4, recursive = 2 }'):
            with self.subTest(header=header), self.assertRaises(CheckError):
                parse_scene(header, "L1-loop.sail")

    def test_xfail_selectors_are_validated_per_check(self):
        marker = ('[[capability_xfails]]\nmode = "recursive"\n'
                  'checks = { symbolic_loop_decisions = "R3：仍用符号回边" }\n')
        for header in (marker, "symbolic_loop_decisions = 0\n" + marker + marker,
                       "symbolic_loop_decisions = 0\n" + marker.replace('"recursive"', '"off"'),
                       "symbolic_loop_decisions = 0\n" + marker.replace('"R3：仍用符号回边"', '"缺口未知"')):
            with self.subTest(header=header), self.assertRaises(CheckError):
                parse_scene(header, "L1-loop.sail")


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


class CapabilityFailure(unittest.TestCase):
    def results(self, *, profile="default", bitvector="64", failures=None, errors=(), semantic=False,
                split=False, expect_paths=False):
        observed = ({(0,): "ok", (1,): "ok"}, [((0,), (1,))])
        alternative = ({(0,): "bad", (1,): "ok"} if semantic else observed[0],
                       [((0,),), ((1,),)] if split else observed[1])
        header = ('symbolic_loop_decisions = 0\n[[capability_xfails]]\nmode = "recursive"\n'
                  'profile = "default"\nbitvector = 64\n'
                  'checks = { symbolic_loop_decisions = "R3：回边条件保持符号"'
                  + (', expect_paths = "R5：出口尚未合并"' if expect_paths else '') + ' }')
        scene = parse_scene(header, "L1-loop.sail")
        if failures is None:
            failures = {"symbolic_loop_decisions": "仍有符号回边"}
        with tempfile.TemporaryDirectory() as directory, patch("run_scenarios.run_mode", side_effect=[
            ModeResult(count=2, observations=observed),
            ModeResult(count=2 if split else 1, observations=alternative, capability_failures=failures,
                       errors=list(errors)),
            ModeResult(count=1, observations=observed),
        ]):
            return run_profile(scene, None, profile, None, Path(directory), 30, bitvector=bitvector)

    def test_only_the_declared_matrix_cell_is_expected(self):
        self.assertEqual([r.status for r in self.results().values()], ["PASS", "XFAIL", "PASS"])
        self.assertEqual(self.results(profile="long")["recursive"].status, "FAIL")
        self.assertEqual(self.results(bitvector="129")["recursive"].status, "FAIL")

    def test_unexpected_failure_overrides_xfail_and_partial_pass_is_xpass(self):
        self.assertEqual(self.results(errors=["执行失败"])["recursive"].status, "FAIL")
        self.assertEqual(self.results(semantic=True)["recursive"].status, "FAIL")
        self.assertEqual(self.results(failures={"loop_entry_splits": "出错"})["recursive"].status, "FAIL")
        self.assertEqual(self.results(expect_paths=True)["recursive"].status, "XPASS")

    def test_only_declared_leaf_count_mismatch_allows_different_partition(self):
        self.assertEqual([r.status for r in self.results(split=True).values()], ["PASS", "FAIL", "FAIL"])
        failures = {"symbolic_loop_decisions": "仍符号", "expect_paths": "两条叶"}
        results = self.results(split=True, expect_paths=True, failures=failures)
        self.assertEqual([r.status for r in results.values()], ["PASS", "XFAIL", "PASS"])

    def diagnostic(self, stderr, returncode=0):
        scene = parse_scene('symbolic_loop_report = { function = "spin", line = 14, symbol = "keep_going" }',
                            "L9-spin.sail")
        with tempfile.TemporaryDirectory() as directory, patch("run_scenarios.run", return_value=SimpleNamespace(
                returncode=returncode, stdout="", stderr=stderr)) as process:
            result = run_mode(scene, None, "default", "off", Path("property"), Path(directory), 1)
            args = process.call_args.args[0]
            self.assertEqual(args[args.index("--merge-diagnostics") + 1], "loop-report")
            self.assertEqual(args[args.index("-p") + 1], "spin")
            self.assertNotIn("--expect-paths", args)
            self.assertNotIn("--dump-paths", args)
            return result

    def test_symbolic_report_requires_matching_location_symbol_and_completion(self):
        done = '{"kind":"loop_report_complete","function":"spin"}\n'
        found = ('{"kind":"symbolic_loop_report","function":"spin","classification":"invariant_symbolic_guard",'
                 '"source":"../L9-spin.sail:14","symbol":"keep_going"}\n')
        result = self.diagnostic(found + done)
        self.assertFalse(result.errors or result.capability_failures)
        self.assertIsNone(result.count)
        self.assertIn("symbolic_loop_report", self.diagnostic(done).capability_failures)
        for output in (found, found.replace(":14", ":15") + done, found.replace("keep_going", "other") + done,
                       done + found, found + found + done):
            with self.subTest(output=output):
                self.assertTrue(self.diagnostic(output).errors)
        self.assertTrue(self.diagnostic(found + done, returncode=1).errors)


class LoopObservations(unittest.TestCase):
    def test_zero_symbolic_decisions_requires_verified_loop_site_visits(self):
        scene = parse_scene("symbolic_loop_decisions = 0", "L1-loop.sail")
        site = {"function": "prop", "pc": 2, "in_region": True, "visits": 4, "symbolic": 0}
        observations = {"symbolic_loop_decisions": 0, "loop_decision_sites": [site]}
        result = ModeResult(diagnostics={"loop_observations": observations})
        verify_loop_observations(scene, result)
        self.assertEqual(result.capability_failures, {})
        for sites in ([], [{**site, "visits": 0}], [{**site, "symbolic": 1}]):
            observations["loop_decision_sites"] = sites
            with self.subTest(sites=sites), self.assertRaises(CheckError):
                verify_loop_observations(scene, result)

    def test_loop_entries_preserve_multiplicity_and_symbolic_data(self):
        scene = parse_scene('loop_entries = [{ function = "step", arg = 0, values = [1, 1, "symbolic"] }]',
                            "L1-loop.sail")
        calls = [{"function": "step", "args": [arg]} for arg in (
            {"kind": "integer", "value": "1"}, {"kind": "symbolic", "symbol": 7},
            {"kind": "bits", "value": "0b01", "width": 2})]
        observations = {"calls": calls, "calls_truncated": False}
        result = ModeResult(diagnostics={"loop_observations": observations})
        verify_loop_observations(scene, result)
        self.assertEqual(result.capability_failures, {})
        calls.pop()
        verify_loop_observations(scene, result)
        self.assertIn("loop_entries", result.capability_failures)
        observations["calls_truncated"] = True
        with self.assertRaisesRegex(CheckError, "完整"):
            verify_loop_observations(scene, result)

    def test_guarded_args_fail_concrete_control_check_and_satisfy_symbolic_data_check(self):
        scene = parse_scene('loop_entries = [{ function = "control", arg = 0, values = [1, 2] }, '
                            '{ function = "data", arg = 0, values = ["symbolic"] }]', "L2-loop.sail")
        guarded = {"kind": "guarded", "selector": 7, "choices": 2}
        calls = [{"function": name, "args": [guarded.copy()]} for name in ("control", "data")]
        observations = {"calls": calls, "calls_truncated": False}
        result = ModeResult(diagnostics={"loop_observations": observations})
        verify_loop_observations(scene, result)
        self.assertEqual(result.capability_failures, {
            "loop_entries": "control 的参数 0 期望 [1, 2]，实际 ['guarded']",
        })
        for arg in ({"kind": "other"}, {"kind": "guarded", "choices": 2},
                    {**guarded, "selector": 1 << 32}, {**guarded, "choices": 2.0}):
            calls[0]["args"] = [arg]
            with self.subTest(arg=arg), self.assertRaises(CheckError):
                verify_loop_observations(scene, result)

    def test_round_guards_require_exact_atoms_and_complete_ordered_rounds(self):
        scene = parse_scene('inputs = { path_cfg = 2 }\nround_guard = { function = "step", arg = 0, '
                            'input = "path_cfg", rounds = [{ value = 0, bits = [] }, '
                            '{ value = 1, bits = [0] }] }', "L7-loop.sail")
        predicate = "(= ((_ extract 0 0) k!1) #b1)"
        calls = [
            {"function": "step", "args": [{"kind": "integer", "value": str(round_id)}], "parent_instance": 1,
             "path_assertions": {"atoms": atoms, "inputs": {"path_cfg": {"width": 2, "term": "k!1"}},
                                 "declarations": "(declare-fun k!1 () (_ BitVec 2))\n"}}
            for round_id, atoms in enumerate(([], [predicate]))
        ]
        observations = {"calls": calls, "calls_truncated": False}
        result = ModeResult(diagnostics={"loop_observations": observations})
        verify_loop_observations(scene, result)
        self.assertEqual(result.assertions, [])
        for atoms, check in (([predicate, predicate], "unsat"), ([f"(ite {predicate} true false)"], "unsat"),
                             (["(= ((_ extract 1 1) k!1) #b1)"], "sat")):
            with self.subTest(atoms=atoms):
                calls[1]["path_assertions"]["atoms"] = atoms
                result.assertions.clear()
                verify_loop_observations(scene, result)
                self.assertEqual(len(result.assertions), 1)
                self.assertTrue(result.assertions[0].endswith(f"等价反例检查 {check}"))
        calls.pop()
        result.assertions.clear()
        verify_loop_observations(scene, result)
        self.assertIn("轮次期望", result.assertions[0])

    def test_read_ref_zero_requires_complete_read_observations(self):
        scene = parse_scene("decided_read_ite_refs = 0", "L6-loop.sail")
        observations = {"decided_read_ite_refs": 0, "read_ite_samples": 2, "read_ite_symbolic_samples": 2,
                        "read_ite_explicit_conditions": 1, "read_ite_observed": 0, "read_ite_incomplete_samples": 0}
        result = ModeResult(diagnostics={"loop_observations": observations})
        verify_loop_observations(scene, result)
        self.assertEqual(result.capability_failures, {})
        verify_loop_observations(scene, ModeResult(diagnostics={"loop_observations": {
            **observations, "read_ite_symbolic_samples": 0, "read_ite_explicit_conditions": 0,
        }}))
        for changes in ({"read_ite_samples": 0}, {"read_ite_explicit_conditions": 3},
                        {"read_ite_incomplete_samples": 1}, {"decided_read_ite_refs": None}):
            with self.subTest(changes=changes), self.assertRaises(CheckError):
                verify_loop_observations(scene, ModeResult(diagnostics={"loop_observations": {
                    **observations, **changes,
                }}))


if __name__ == "__main__":
    unittest.main()
