"""用最小路径 JSON 检查逐输入的事件投影。"""

import io
import json
import re
import tempfile
import tomllib
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

from run_scenarios import (CheckError, DEFAULTS, ModeResult, config_text, count_root_rejections, main, read_scene,
                           run, run_mode, run_profile, run_scene, semantic_difference, summarize_paths, verify_expected_outcomes,
                           verify_loop_observations, verify_rejections, merged_expectations, comparable_events, summary)


def memory_read(data, guard, address="#x10"):
    return guard, {
        "operation": "read", "kind": "()", "address": address, "bytes": 1,
        "data": data, "tag": None, "exclusive": False, "ifetch": False,
        "region": "default",
    }


def path(guard="", memory=(), registers=()):
    memory = list(memory)
    return {
        "guard_smtlib": "(declare-const x (_ BitVec 1))\n"
                        "(declare-const byte (_ BitVec 8))\n"
                        "(declare-const free Bool)\n" + guard,
        "return_value": "true",
        "register_values": {"path_x": "x", "out_value": "x"},
        "memory_events": [{"trace_index": index, **event} for index, (_, event) in enumerate(memory)],
        "memory_event_guards": [guard for guard, _ in memory],
        "register_reads": [{"trace_index": index, **event} for index, event in enumerate(registers, len(memory))],
        "register_write_events": [],
        "abstract_calls": [],
    }


class ExactRejections(unittest.TestCase):
    def test_root_zero_requires_evidence_and_nested_attempts_are_not_root_rejections(self):
        started = {"kind": "merge_root_start", "attempt": 1}
        ended = {"kind": "merge_root_end", "attempt": 1, "outcome": "partial_commit_prefix"}
        self.assertEqual(count_root_rejections([], 0), 0)
        self.assertEqual(count_root_rejections([started, ended], 2), 0)
        self.assertEqual(count_root_rejections([started, {**ended, "outcome": "rejected"}], 2), 1)
        for rows, attempts in (([], 1), ([started, ended], 0), ([started], 1), ([ended], 1),
                               ([started, ended, ended], 1), ([started, {**ended, "outcome": "unfinished"}], 1)):
            with self.subTest(rows=rows, attempts=attempts), self.assertRaises(CheckError):
                count_root_rejections(rows, attempts)

    def test_propagation_counts_once_and_subreasons_are_distinct(self):
        site = {"function": "prop", "pc": 7}
        first = {"kind": "merge_value_reject", "at": site, "reason": "RetryOperand",
                 "subreason": "read_width", "rejection_id": 1}
        rows = [first, {"kind": "merge_root_end", "outcome": "rejected", "failure": first},
                {**first, "subreason": "WriteWidth", "rejection_id": 2}]
        spec = {"reason": "RetryOperand", "subreason": "ReadWidth", **site, "count": 1}
        self.assertEqual(verify_rejections(rows, [spec], "default"), [1])
        with self.assertRaisesRegex(CheckError, "实际 1"):
            verify_rejections(rows, [{**spec, "count": 0}], "default")

    def test_long_profile_can_pin_its_own_partition(self):
        source = Path("test.sail")
        scene = {**DEFAULTS, "expect_paths_merged": 1, "expect_paths_unmerged": 3,
                 "long_merged": {"paths": 2}}
        self.assertEqual(merged_expectations(scene, "default", "recursive", source), (1, Path("test.shape")))
        self.assertEqual(merged_expectations(scene, "long", "flat", source), (2, Path("test.long.shape")))
        self.assertEqual(merged_expectations(scene, "long", "off", source), (3, Path("test.off.shape")))

    def test_profile_and_global_absence(self):
        specs = [{"reason": "StateEffect", "profile": "long", "count": 1},
                 {"reason": "StateEffect", "profile": "default", "count": 0}]
        self.assertEqual(verify_rejections([], specs, "default"), [0])
        with self.assertRaisesRegex(CheckError, "诊断被截断"):
            verify_rejections([{"kind": "merge_value_summary", "details_suppressed": 1}], specs, "default")

    def test_reason_only_survives_limited_detail_with_complete_event_evidence(self):
        rejected = {"kind": "merge_value_reject", "reason": "RetryOperand", "subreason": "read_width",
                    "rejection_id": 1}
        other = {"kind": "merge_root_end", "outcome": "rejected",
                 "failure": {"reason": "NoJoin", "subreason": "NoJoin", "rejection_id": 2}}
        summary = {"kind": "merge_value_summary", "trigger": "final", "details_suppressed": 3,
                   "rejection_counts": {"read_width": 1, "NoJoin": 1}}
        specs = [{"reason": "RetryOperand", "count": 0}, {"reason": "NoJoin", "count": 0}]
        rows = [rejected, rejected, other, summary]
        mismatches = {}
        self.assertEqual(verify_rejections(rows, specs, "default", mismatches=mismatches,
                                           recover_truncated=True), [1, 1])
        self.assertEqual(set(mismatches), {"expect_rejections.1", "expect_rejections.2"})
        for incomplete, spec in (
            ([rejected, summary], specs),
            ([rejected, other, {**summary, "rejection_counts": {"read_width": True, "NoJoin": 1}}], specs),
            ([rejected, other, {**summary, "rejection_counts": {"write_width": 1, "NoJoin": 1}}], specs),
            ([rejected, other, {**summary, "trigger": "periodic"}], specs),
            ([rejected, {**rejected, "reason": "StateEffect"}, other, summary], specs),
            (rows, [{**specs[0], "subreason": "ReadWidth"}]),
        ):
            with self.subTest(rows=incomplete, spec=spec), self.assertRaisesRegex(CheckError, "诊断被截断"):
                verify_rejections(incomplete, spec, "default", recover_truncated=True)


class ProjectEvents(unittest.TestCase):
    scene = {
        "inputs": {"path_x": 1}, "observe": "out_value", "registers": [],
        "ordered_events": False, "ordered_primitives": [], "register_reads": {},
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

    def test_explicit_exit_retains_state_and_is_not_a_completion(self):
        normal, stopped = self.baseline
        stopped = {**stopped, "terminal": "exit", "return_value": "()"}
        scene = {**self.scene, "expected_outcomes": [
            {"input": [0], "values": {"out_value": "#b0"}, "accesses": []},
            {"input": [1], "values": {"out_value": "#b1"}, "terminal": "exit", "accesses": [
                {"operation": "read", "address": "0x10", "bytes": 1, "data": "0x2a"}]},
        ]}
        outcomes, partition = summarize_paths([normal, stopped], scene, 30)
        self.assertEqual(partition, [((0,),)])
        verify_expected_outcomes(scene, outcomes)
        with self.assertRaisesRegex(CheckError, "终态"):
            verify_expected_outcomes(scene, self.summarize([normal, self.baseline[1]]))

    def test_identical_error_deliveries_have_the_same_terminal_domain(self):
        stopped = {**path(), "terminal": "exit"}
        self.assertEqual(self.summarize([stopped]), self.summarize([stopped, stopped]))
        with self.assertRaisesRegex(CheckError, "同一输入"):
            self.summarize([stopped, path()])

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
        self.assertIsNone(semantic_difference(self.summarize(left), self.summarize(right)))
        self.assertIsNotNone(semantic_difference(self.summarize(left, ordered_events=True),
                                                 self.summarize(right, ordered_events=True)))

    def test_interleaving_differs_even_when_each_event_kind_has_same_sequence(self):
        guard, event = memory_read("#x2a", "true")
        memory = (guard, {**event, "trace_index": 1})
        read = {"register": "R", "accessors": [], "data": "#b1", "guard_smtlib": "true", "trace_index": 0}
        scene = {**self.scene, "register_reads": {"R": 1}, "expected_outcomes": [
            {"input": [x], "values": {"out_value": f"#b{x}"}, "accesses": [
                {"register": "R", "data": "#b1"},
                {"operation": "read", "address": "0x10", "bytes": 1, "data": "0x2a"},
            ]} for x in (0, 1)
        ]}
        correct = path(memory=[memory], registers=[read])
        swapped = path(memory=[memory], registers=[{**read, "trace_index": 2}])
        self.check_reordering(scene, correct, swapped)

    def test_register_write_order_is_ignored_unless_events_are_ordered(self):
        writes = [{"register": "R", "operation": "write", "data": "#b0"},
                  {"register": "S", "operation": "write", "data": "#b1"}]
        scene = {**self.scene, "expected_outcomes": [
            {"input": [x], "values": {"out_value": f"#b{x}"}, "accesses": writes} for x in (0, 1)]}
        events = [{"register": "S", "data": "#b1", "trace_index": 0, "guard_smtlib": "true"},
                  {"register": "R", "data": "#b0", "trace_index": 1, "guard_smtlib": "true"}]
        correct = {**path(), "register_write_events": [{**event, "trace_index": 1 - event["trace_index"]}
                                                       for event in events]}
        swapped = {**path(), "register_write_events": events}
        self.check_reordering(scene, correct, swapped)

    def check_reordering(self, scene, correct, swapped):
        off = self.summarize([correct], **scene)
        merged = self.summarize([swapped], **scene)
        verify_expected_outcomes(scene, off)
        verify_expected_outcomes(scene, merged)
        self.assertIsNone(semantic_difference(off, merged))
        self.summarize([correct, swapped], **scene)

        ordered = {**scene, "ordered_events": True}
        off = self.summarize([correct], **ordered)
        merged = self.summarize([swapped], **ordered)
        verify_expected_outcomes(ordered, off)
        self.assertIsNotNone(semantic_difference(off, merged))
        with self.assertRaisesRegex(CheckError, "访问顺序"):
            verify_expected_outcomes(ordered, merged)
        with self.assertRaisesRegex(CheckError, "同一输入"):
            self.summarize([correct, swapped], **ordered)

    def test_unordered_memory_keeps_multiplicity_across_abstract_calls(self):
        first = memory_read("#xaa", "true")
        second = memory_read("#xbb", "true", "#x20")
        call = {"primitive": "audit", "args": [], "guard_smtlib": "true", "trace_index": 3}
        spec = [{"operation": "read", "address": "0x10", "bytes": 1, "data": "0xaa"},
                {"operation": "read", "address": "0x20", "bytes": 1, "data": "0xbb"},
                {"primitive": "audit", "args": []},
                {"operation": "read", "address": "0x20", "bytes": 1, "data": "0xbb"}]
        scene = {**self.scene, "expected_outcomes": [
            {"input": [x], "values": {"out_value": f"#b{x}"}, "accesses": [spec[0], *spec]} for x in (0, 1)]}
        last = (second[0], {**second[1], "trace_index": 4})

        def observed(events, abstract=call):
            return self.summarize([{**path(memory=events), "abstract_calls": [abstract]}], **scene)

        off = observed([first, first, second, last])
        reordered = observed([second, first, first, last])
        verify_expected_outcomes(scene, reordered)
        self.assertIsNone(semantic_difference(off, reordered))
        moved_call = observed([first, first, second, last], {**call, "trace_index": 5})
        verify_expected_outcomes(scene, moved_call)
        self.assertIsNone(semantic_difference(off, moved_call))
        missing_read = observed([first, second, last])
        with self.assertRaisesRegex(CheckError, "访问顺序"):
            verify_expected_outcomes(scene, missing_read)
        self.assertIsNotNone(semantic_difference(off, missing_read))

    def test_declared_primitive_checks_its_own_argument_order(self):
        first = {"primitive": "audit", "args": ["#x10"]}
        second = {**first, "args": ["#x20"]}
        unrelated = {"primitive": "notify", "args": ["#x30"]}
        trace = [first, unrelated, second]
        check = comparable_events
        self.assertEqual(check(self.scene, trace), check(self.scene, list(reversed(trace))))
        ordered = {**self.scene, "ordered_primitives": ["audit"]}
        self.assertEqual(check(ordered, trace), check(ordered, [unrelated, first, second]))
        self.assertNotEqual(check(ordered, trace), check(ordered, [second, unrelated, first]))
        self.assertNotEqual(check(self.scene, trace), check(self.scene, [first, unrelated, first]))

    def test_conditional_branch_announcement_checks_guard_multiplicity_and_arguments(self):
        width = "#x" + "0" * 30 + "40"
        target = "#x0000000000001080"
        event = {"primitive": "branch_announce", "args": [width, target],
                 "guard_smtlib": self.selected, "trace_index": 0}
        scene = {**self.scene, "expected_outcomes": [
            {"input": [0], "values": {"out_value": "#b0"}, "accesses": []},
            {"input": [1], "values": {"out_value": "#b1"},
             "accesses": [{"primitive": "branch_announce", "args": [width, target]}]},
        ]}
        for actual, matches in (
            ([event], True), ([], False), ([event, event], False),
            ([{**event, "guard_smtlib": "true"}], False),
            ([{**event, "args": [width, "#x0000000000011080"]}], False),
            ([{**event, "args": [width.replace("40", "20"), target]}], False),
        ):
            with self.subTest(actual=actual):
                observed = self.summarize([{**path(), "abstract_calls": actual}], **scene)
                if matches:
                    verify_expected_outcomes(scene, observed)
                else:
                    with self.assertRaisesRegex(CheckError, "访问顺序"):
                        verify_expected_outcomes(scene, observed)

    def test_default_ram_kind_and_flags_are_checked_against_sail(self):
        guard, read = memory_read("#xaa", "true")
        scene = {**self.scene, "expected_outcomes": [
            {"input": [x], "values": {"out_value": f"#b{x}"}, "accesses": [
                {"operation": "read", "address": "0x10", "bytes": 1, "data": "0xaa"}]} for x in (0, 1)]}
        for change in ({"kind": "device"}, {"tag": "#b0"}, {"exclusive": True}, {"ifetch": True}):
            observed = self.summarize([path(memory=[(guard, {**read, **change})])], **scene)
            with self.subTest(change=change), self.assertRaises(CheckError):
                verify_expected_outcomes(scene, observed)

    def test_empty_writes_spec_detects_an_extra_read(self):
        scene = {**self.scene, "expected_outcomes": [
            {"input": [x], "values": {"out_value": f"#b{x}"}, "writes": []} for x in (0, 1)]}
        with self.assertRaises(CheckError):
            verify_expected_outcomes(scene, self.summarize([path(memory=[memory_read("#xaa", "true")])]))

    def test_extra_memory_write_fails_spec_and_mode_comparison(self):
        read = memory_read("#xaa", "true")
        write = (read[0], {**read[1], "operation": "write"})
        for accesses in ([{"operation": "read", "address": "0x10", "bytes": 1, "data": "0xaa"}], []):
            with self.subTest(accesses=accesses):
                scene = {**DEFAULTS, **self.scene, "expected_outcomes": [
                    {"input": [x], "values": {"out_value": f"#b{x}"}, "accesses": accesses} for x in (0, 1)]}
                baseline = summarize_paths([path(memory=[read])], scene, 30)
                merged = summarize_paths([path(memory=[read, write])], scene, 30)
                with self.assertRaisesRegex(CheckError, "访问顺序"):
                    verify_expected_outcomes(scene, merged[0])
                with tempfile.TemporaryDirectory() as directory, patch("run_scenarios.run_mode", side_effect=[
                    ModeResult(observations=baseline), ModeResult(observations=merged), ModeResult(observations=baseline),
                ]):
                    results = run_profile(scene, None, "default", None, Path(directory), 30)
                self.assertTrue(any("语义不同" in error for error in results["recursive"].errors))

    def test_register_read_count_is_checked_for_each_input_in_each_group(self):
        read = {"register": "R", "accessors": [], "data": "x", "guard_smtlib": "true"}
        groups = [path(f"(assert (= x #b{i}))", registers=[read]) for i in (0, 1)]
        self.summarize(groups, register_reads={"R": 1})
        groups[1]["register_reads"] = [{**read, "guard_smtlib": "(= x #b0)"}]
        with self.assertRaisesRegex(CheckError, r"输入 \(1,\).*R.*实际 0"):
            self.summarize(groups, register_reads={"R": 1})

    def test_accesses_check_selected_writes_calls_and_reads_in_trace_order(self):
        spec = [{"register": "R", "operation": "write", "data": "#b1"},
                {"primitive": "audit", "args": ["#b", "#b000000001"]},
                {"operation": "read", "address": "0x10", "bytes": 1, "data": "0x2a"},
                {"operation": "write", "address": "0x10", "bytes": 1, "data": "0x2a"}]
        scene = {**self.scene, "ordered_events": True, "expected_outcomes": [
            {"input": [x], "values": {"out_value": f"#b{x}"}, "accesses": spec if x else spec[1:]}
            for x in (0, 1)]}
        read = {**memory_read("#x2a", "true")[1], "trace_index": 3}
        other = {**read, "operation": "write", "trace_index": 5}
        observed = {**path(memory=[("true", read), ("true", other)]),
                    "register_write_events": [
                        {"register": "R", "data": "#b1", "trace_index": 0, "guard_smtlib": self.selected},
                        {"register": "S", "data": "#b0", "trace_index": 1, "guard_smtlib": "true"}],
                    "abstract_calls": [
                        {"primitive": "audit", "args": ["#b", "#b000000001"],
                         "trace_index": 2, "guard_smtlib": "true"}]}
        verify_expected_outcomes(scene, self.summarize([observed], **scene))
        abstract = observed["abstract_calls"][0]
        for change in ({"args": ["#b", "#x01"]}, {"trace_index": 4}, {"guard_smtlib": "false"}):
            with self.subTest(change=change), self.assertRaisesRegex(CheckError, "访问顺序"):
                observed["abstract_calls"] = [{**abstract, **change}]
                verify_expected_outcomes(scene, self.summarize([observed], **scene))

    def test_per_input_register_initialization(self):
        scene = {**self.scene, "initialized_registers": ["R"], "expected_outcomes": [
            {"input": [x], "values": {"out_value": f"#b{x}"}, "accesses": [], "initialized": {"R": x == 0}}
            for x in (0, 1)]}
        observed = {**path("(define-fun init_R () Bool (= x #b0))"), "register_initialized": {"R": "init_R"}}
        verify_expected_outcomes(scene, self.summarize([observed], **scene))
        with self.assertRaisesRegex(CheckError, "R 的初始化状态"):
            verify_expected_outcomes(scene, self.summarize([{**observed, "register_initialized": {"R": "true"}}],
                                                           **scene))

    def test_independent_spec_rejects_shared_missing_input(self):
        scene = {**DEFAULTS, **self.scene, "expected_outcomes": [
            {"input": [0], "values": {"out_value": "#b0"}, "writes": []},
            {"input": [1], "values": {"out_value": "#b1"}, "writes": []},
        ]}
        outcomes = self.summarize(self.baseline[:1])
        with self.assertRaisesRegex(CheckError, "输入域"):
            verify_expected_outcomes(scene, outcomes)

    def test_distinct_write_addresses_can_be_reordered(self):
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
        for writes in (row["writes"][:1],
                       [{**row["writes"][0], "bytes": 2}, row["writes"][1]]):
            with self.subTest(writes=writes), self.assertRaisesRegex(CheckError, "写入序列"):
                verify_expected_outcomes({**scene, "expected_outcomes": [
                    {**row, "writes": writes}, scene["expected_outcomes"][1],
                ]}, outcomes)
        unordered = {**scene, "expected_outcomes": [
            {**row, "writes": list(reversed(row["writes"]))}, scene["expected_outcomes"][1],
        ]}
        verify_expected_outcomes(unordered, outcomes)
        swapped = self.summarize([path(memory=[("true", second), ("true", first)])])
        self.assertIsNone(semantic_difference(outcomes, swapped))

    def test_same_address_write_order_differs(self):
        first = {**memory_read("#xaa", "true")[1], "operation": "write"}
        second = {**first, "data": "#xbb"}
        left = self.summarize([path(memory=[("true", first), ("true", second)])])
        right = self.summarize([path(memory=[("true", second), ("true", first)])])
        self.assertIsNotNone(semantic_difference(left, right))
        writes = [{"address": "0x10", "bytes": 1, "data": data} for data in ("0xaa", "0xbb")]
        scene = {**self.scene, "expected_outcomes": [
            {"input": [x], "values": {"out_value": f"#b{x}"}, "writes": writes} for x in (0, 1)]}
        verify_expected_outcomes(scene, left)
        with self.assertRaisesRegex(CheckError, "写入序列"):
            verify_expected_outcomes(scene, right)

    def test_overlapping_ram_read_cannot_move_across_a_write(self):
        scene = {**self.scene, "sequential_ram": True}
        write = {"operation": "write", "address": "0x10", "bytes": 2, "data": "0xbbaa"}
        read = {"operation": "read", "address": "0x11", "bytes": 1, "data": "0xbb"}
        other = {**read, "address": "0x12"}
        compare = lambda events: comparable_events(scene, events)
        self.assertNotEqual(compare([write, read]), compare([read, write]))
        self.assertEqual(compare([write, other]), compare([other, write]))
        self.assertEqual(compare([write, other, read]), compare([write, read, other]))

    def test_overlapping_writes_preserve_tag_order_at_equal_byte_value(self):
        first = {"operation": "write", "address": "#x10", "bytes": 1, "data": "#xaa", "tag": "#b0"}
        second = {**first, "tag": "#b1"}
        for detailed in (False, True):
            self.assertNotEqual(comparable_events(self.scene, [first, second], detailed=detailed),
                                comparable_events(self.scene, [second, first], detailed=detailed))

    def test_overlapping_writes_use_little_endian_bytes(self):
        wide = {"operation": "write", "address": "0x10", "bytes": 2, "data": "0xbbaa"}
        high = {**wide, "address": "0x11", "bytes": 1, "data": "0xbb"}
        different = {**high, "data": "0xcc"}
        compare = comparable_events
        self.assertEqual(compare(self.scene, [wide, high]), compare(self.scene, [high, wide]))
        self.assertNotEqual(compare(self.scene, [wide, different]), compare(self.scene, [different, wide]))
        self.assertNotEqual(compare(self.scene, [wide, high]), compare(self.scene, [high, high]))


def parse_scene(header, scenario="state-events/unreachable-reset", *, add_counts=True, shapes=()):
    if add_counts and "symbolic_loop_report" not in header:
        header = "expect_paths_unmerged = 2\nexpect_paths_merged = 1\n" + header
    with tempfile.TemporaryDirectory() as directory:
        source = (Path(directory) / scenario).with_suffix(".sail")
        source.parent.mkdir()
        source.write_text("// --- TOML\n" + "".join(f"// {line}\n" for line in header.splitlines()) +
                          "// ---\n", encoding="utf-8")
        for suffix in shapes:
            source.with_suffix(suffix).write_text("(declare-const x (_ BitVec 2))\ntrue\n", encoding="utf-8")
        return read_scene(source)


class SceneConfiguration(unittest.TestCase):
    def test_group_and_id_come_from_the_scenario_path(self):
        scene = parse_scene('id = "unreachable-reset"\ngroup = "state-events"')
        self.assertEqual((scene["id"], scene["group"]), ("unreachable-reset", "state-events"))
        for header in ('id = "other"', 'group = "loops"'):
            with self.subTest(header=header), self.assertRaisesRegex(CheckError, "id、group"):
                parse_scene(header)
        with self.assertRaisesRegex(CheckError, "循环.*场景"):
            parse_scene("symbolic_loop_decisions = 0", "control/call")

    def test_discovers_grouped_scenarios_and_filters_by_name(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name in ("control/early-return.sail", "loops/fixed-count.sail"):
                source = root / "scenarios" / name
                source.parent.mkdir(parents=True)
                source.write_text('// --- TOML\n// status = "todo"\n// reason = "仅测试场景发现"\n'
                                  '// expect_paths_unmerged = 1\n// expect_paths_merged = 1\n// ---\n',
                                  encoding="utf-8")
            args = ["run_scenarios.py", "--scenarios-dir", str(root / "scenarios"),
                    "--output-dir", str(root / "output"), "--path-merge-filter", "^early-return$"]
            with patch("sys.argv", args), redirect_stdout(io.StringIO()):
                self.assertEqual(main(), 0)
            results = json.loads((root / "output/results.json").read_text(encoding="utf-8"))
            self.assertEqual({row["scenario"] for row in results}, {"early-return"})

            (root / "scenarios/loops/early-return.sail").write_text(
                (root / "scenarios/control/early-return.sail").read_text(encoding="utf-8"), encoding="utf-8")
            with patch("sys.argv", args), redirect_stderr(io.StringIO()) as errors:
                self.assertEqual(main(), 2)
            self.assertIn("场景名重复", errors.getvalue())

    def test_path_counts_are_optional_diagnostics(self):
        self.assertIsNone(merged_expectations(parse_scene("", add_counts=False), "default", "off", Path("x.sail"))[0])
        with self.assertRaisesRegex(CheckError, "expect_paths_merged"):
            parse_scene("expect_paths_merged = -1", add_counts=False)

    def test_retired_scene_fields_are_rejected(self):
        for key in ("ordered_memory_events", "expect_native_checks", "tail_function", "tail_function_calls"):
            with self.subTest(key=key), self.assertRaisesRegex(CheckError, key):
                parse_scene(f"{key} = false")

    def test_primitive_order_selectors_are_validated(self):
        self.assertEqual(parse_scene('ordered_primitives = ["audit"]')["ordered_primitives"], ["audit"])
        for value in ('"audit"', '["audit", "audit"]', '[1]', '["!"]'):
            with self.subTest(value=value), self.assertRaisesRegex(CheckError, "ordered_primitives"):
                parse_scene(f"ordered_primitives = {value}")

    def test_nested_ordered_events_controls_config_and_expected_outcomes(self):
        scene = parse_scene('path_merge = { ordered_events = true }\n'
                            'inputs = { path_x = 1 }\nexpected_outcomes = [\n'
                            + ",\n".join(f'{{ input = [{x}], values = {{ out_value = "#b{x}" }}, accesses = '
                                          '[{ register = "R", data = "#b1" }, '
                                          '{ operation = "read", address = "0x10", bytes = 1, data = "0xaa" }] }'
                                          for x in (0, 1)) + '\n]')
        for mode in ("off", "recursive", "flat"):
            self.assertIs(tomllib.loads(config_text(scene, "default", mode))
                          ["execution_limits"]["path_merge"]["ordered_events"], True)
        read = {"register": "R", "accessors": [], "data": "#b1", "guard_smtlib": "true"}
        observed, _ = summarize_paths([path(memory=[memory_read("#xaa", "true")], registers=[read])], scene, 30)
        with self.assertRaisesRegex(CheckError, "访问顺序"):
            verify_expected_outcomes(scene, observed)
        scene = parse_scene('ordered_events = true\npath_merge = { ordered_events = false }')
        self.assertIs(scene["ordered_events"], False)
        with self.assertRaisesRegex(CheckError, "ordered_events"):
            parse_scene('path_merge = { ordered_events = 1 }')

    def test_probe_groups_must_have_valid_unique_inputs(self):
        common = 'inputs = { path_x = 1 }\n'
        for groups in ('[[[2]]]', '[[[0], [0]]]', '[[]]', '[["*", [0]]]'):
            with self.subTest(groups=groups), self.assertRaises(CheckError):
                parse_scene(common + 'join_probes = [{ probe = "after_join", off = [["*"]], merged = '
                            + groups + ' }]')

    def test_native_query_counts_are_diagnostic_even_when_missing_or_changed(self):
        scene = parse_scene('report_native_checks = { line = 1, count = 0 }')
        event = '{"kind":"probe_query_event","event":{"type":"check","source":{"file":0,"line1":1}}}\n'
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            directory = root / "B64-default"
            directory.mkdir()
            source = root / "unreachable-reset.sail"
            (root / "model.ir").write_text(f'files "{source.name}"\n')
            process = SimpleNamespace(returncode=0, stdout="ok\n", stderr=event)
            for stderr, count in ((event, 1), ("", None)):
                with self.subTest(stderr=stderr):
                    process.stderr = stderr

                    def property_run(*args, **kwargs):
                        (directory / "recursive.paths.json").write_text('[{}]')
                        (directory / "recursive.stats.json").write_text(
                            '{"region_attempts": 0, "native_z3_checks": 0}')
                        return process

                    with patch("run_scenarios.run", side_effect=property_run), patch(
                            "run_scenarios.summarize_paths", return_value=({}, [((),)])):
                        result = run_mode(scene, source, "default", "recursive", Path("property"), directory, 30)
                    self.assertEqual(result.errors, [])
                    self.assertEqual(result.assertions, [])
                    report = result.diagnostics["reported_native_checks"]
                    self.assertEqual((report["reference"], report["count"]), (0, count))

    def test_initialization_spec_registers_are_collected_from_rows(self):
        header = ('expected_outcomes = [{ input = [], values = { out_value = "true" }, '
                  'accesses = [], initialized = { R = false } }]')
        self.assertEqual(parse_scene(header)["initialized_registers"], ["R"])
        with self.assertRaisesRegex(CheckError, "initialized"):
            parse_scene(header.replace("R = false", "R = 0"))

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
        self.assertEqual(parse_scene("symbolic_loop_decisions = 0", "loops/fixed-loop-body-merge")["symbolic_loop_decisions"], 0)
        for header in ("symbolic_loop_decisions = true", "decided_read_ite_refs = -1",
                       'loop_entries = [{ function = "step", arg = 0, values = [true] }]',
                       'inputs = { path_cfg = 2 }\nround_guard = { function = "step", arg = 0, '
                       'input = "path_cfg", rounds = [{ value = 0, bits = [2] }] }',
                       'symbolic_loop_report = { function = "spin", line = false, symbol = "repeat" }',
                       'tail_function = "step"\ntail_function_calls = { off = 4, recursive = 2 }'):
            with self.subTest(header=header), self.assertRaises(CheckError):
                parse_scene(header, "loops/fixed-loop-body-merge")

    def test_xfail_selectors_are_validated_per_check(self):
        marker = ('[[capability_xfails]]\nmode = "recursive"\n'
                  'checks = { symbolic_loop_decisions = "仍用符号回边" }\n')
        for header in (marker, "symbolic_loop_decisions = 0\n" + marker + marker,
                       "symbolic_loop_decisions = 0\n" + marker.replace('"recursive"', '"off"'),
                       "symbolic_loop_decisions = 0\n" + marker.replace('"仍用符号回边"', '" "')):
            with self.subTest(header=header), self.assertRaises(CheckError):
                parse_scene(header, "loops/fixed-loop-body-merge")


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


class MergeCapabilityFailure(unittest.TestCase):
    header = ('inputs = { path_x = 1 }\n'
              'expected_outcomes = [\n'
              '  { input = [0], values = { out_value = "#b0" }, accesses = [] },\n'
              '  { input = [1], values = { out_value = "#b1" }, accesses = [] },\n'
              ']\n'
              'join_probes = [{ probe = "finish", off = [[[0]], [[1]]], merged = [["*"]] }]\n'
              'expect_root_rejections = 0\n'
              'expect_rejections = [{ reason = "NoJoin", count = 0 },\n'
              '                     { reason = "NoJoin", count = 0, profile = "long" }]\n')
    marker = ('[[capability_xfails]]\nmode = "recursive"\nprofile = "default"\nbitvector = 64\n'
              'checks = { '
              '"join_probes.finish" = { reason = "续接仍有两组", groups = [[[0]], [[1]]] } }\n')
    scenario = "merge-everything/early-return"

    def test_selector_requires_a_full_semantic_spec_and_an_applicable_check(self):
        scene = parse_scene(self.header + self.marker, self.scenario, shapes=(".shape",))
        self.assertEqual(set(scene["capability_xfails"]), {("64", "default", "recursive")})
        self.assertIn("join_probes.finish", scene["capability_xfails"][("64", "default", "recursive")])
        for header, marker, shapes in (
            (self.header.split("expected_outcomes")[0], self.marker, (".shape",)),
            (self.header, self.marker.replace("join_probes.finish", "join_probes.other"), (".shape",)),
            (self.header, self.marker.replace('"join_probes.finish"', 'expect_root_rejections'), (".shape",)),
            (self.header, self.marker.replace("join_probes.finish", "expect_paths"), (".shape",)),
        ):
            with self.subTest(marker=marker, shapes=shapes), self.assertRaises(CheckError):
                parse_scene(header + marker, self.scenario, shapes=shapes)

    def execute(self, *, repaired=False, error=None, extra=False, off_error=False, off_split=False):
        header = self.header + self.marker
        if off_split:
            header = ('expect_paths_merged = 1\nexpect_paths_unmerged = 1\n'
                      + header.replace("off = [[[0]], [[1]]]", 'off = [["*"]]')
                      + '[[capability_xfails]]\nmode = "off"\n'
                      'checks = { "join_probes.finish" = { reason = "逐值运行续接", groups = [[[0]], [[1]]] } }\n')
        scene = parse_scene(header, self.scenario, shapes=(".shape",), add_counts=not off_split)
        started = {"kind": "merge_root_start", "attempt": 1}
        censused = {"kind": "call_census_enter", "function": "finish"}
        failure = {"kind": "merge_value_reject", "reason": "NoJoin", "rejection_id": 1}
        summary = {"kind": "merge_value_summary", "trigger": "final", "details_suppressed": 0}
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            source = directory / "early-return.sail"
            source.with_suffix(".shape").touch()
            source.with_suffix(".off.shape").touch()

            def run_check(command, seconds, *, cwd=None, **kwargs):
                if command[0] == "ruby":
                    if error == "shape-tool" and Path(command[2]).stem.startswith("recursive."):
                        return SimpleNamespace(returncode=2, stdout="", stderr="Z3 重放失败")
                    split = not repaired and Path(command[2]).stem.startswith("recursive.")
                    return SimpleNamespace(returncode=2 if split else 0, stdout="",
                                           stderr="形状不符" if split else "")
                if command[0] != "property":
                    return run(command, seconds, cwd=cwd, **kwargs)
                target = Path(command[command.index("--dump-paths") + 1])
                mode = target.name.split(".")[0]
                broken = mode == "recursive" and not repaired
                if mode == "recursive" and error == "timeout":
                    raise CheckError("property 执行超时")
                logs = [censused, started, {"kind": "merge_root_end", "attempt": 1,
                                           "outcome": "rejected" if broken else "success"}, summary]
                if broken:
                    logs.extend((censused, failure))
                elif mode == "off":
                    logs.append(censused)
                actual = [path(f"(assert (= x #b{i}))") for i in (0, 1)] if mode == "off" or broken else [path()]
                for occurrence, observed in enumerate(actual):
                    if error != "missing-probe" or mode != "recursive":
                        observed["join_probes"] = [{"probe": "finish", "occurrence": occurrence, "guard_smtlib": "true"}]
                code = 0
                if mode == "off" and off_error:
                    actual = actual[:1]
                if mode == "recursive":
                    if error == "value":
                        actual[1]["register_values"]["out_value"] = "#b0"
                    if error == "terminal":
                        actual[1]["terminal"] = "exit"
                    if error in ("crash", "execution"):
                        code = -6 if error == "crash" else 3
                    if error == "root":
                        logs = [row for row in logs if row["kind"] != "merge_root_end"]
                    if error == "census":
                        logs = [row for row in logs if row["kind"] != "call_census_enter"]
                    if error == "summary":
                        logs = [row for row in logs if row["kind"] != "merge_value_summary"]
                    if error == "truncated":
                        logs.append({**summary, "trigger": "signal", "details_suppressed": 1})
                if mode == "flat" and extra:
                    logs.append(failure)
                target.write_text(json.dumps(actual))
                stats = Path(command[command.index("--scenario-stats") + 1])
                stats.write_text(json.dumps({"region_attempts": 1, "native_z3_checks": 0}))
                return SimpleNamespace(returncode=code, stdout="ok\n",
                                       stderr="\n".join(map(json.dumps, logs)) + ('\n{"invalid"' if error == "json" else ""))

            with patch("run_scenarios.run", side_effect=run_check):
                return run_profile(scene, source, "default", Path("property"), directory, 30)

    def test_only_verified_marked_differences_are_xfail_and_fix_passes(self):
        results = self.execute()
        self.assertEqual([item.status for item in results.values()], ["PASS", "XFAIL", "PASS"])
        self.assertEqual(set(results["recursive"].capability_failures), set(results["recursive"].expected_failures))
        self.assertEqual(results["recursive"].diagnostics["rejection_counts"], [1])
        self.assertEqual(results["recursive"].diagnostics["root_rejections"], 1)
        repaired = self.execute(repaired=True)
        self.assertEqual([item.status for item in repaired.values()], ["PASS", "PASS", "PASS"])
        report = summary([({"id": "early-return"}, "B64", "default", repaired)])
        self.assertIn("应删除的登记", report)
        self.assertIn("XPASS", report)
        self.assertIn("early-return / B64 / default / recursive", report)
        self.assertNotIn("应删除的登记", summary([({"id": "early-return"}, "B64", "default", results)]))
        self.assertEqual([item.status for item in self.execute(extra=True).values()], ["PASS", "XFAIL", "PASS"])
        self.assertEqual([item.status for item in self.execute(off_split=True).values()], ["XFAIL", "XFAIL", "PASS"])

    def test_process_semantics_and_missing_evidence_override_markers(self):
        for error in ("crash", "execution", "timeout", "value", "terminal", "missing-probe"):
            with self.subTest(error=error):
                results = self.execute(error=error)
                self.assertEqual([item.status for item in results.values()], ["PASS", "FAIL", "PASS"])
                self.assertTrue(results["recursive"].errors)
        self.assertEqual([item.status for item in self.execute(off_error=True).values()], ["FAIL", "FAIL", "FAIL"])
        for diagnostic in ("root", "census", "summary", "truncated", "shape-tool", "json"):
            with self.subTest(diagnostic=diagnostic):
                self.assertEqual(self.execute(error=diagnostic)["recursive"].status, "XFAIL")

    def test_sail_compile_failure_is_reported_in_every_cell(self):
        scene = parse_scene(self.header + self.marker, self.scenario, shapes=(".shape",))
        with tempfile.TemporaryDirectory() as directory, patch("run_scenarios.run", return_value=SimpleNamespace(
                returncode=1, stdout="", stderr="Sail type error")):
            rows = list(run_scene(scene, Path("scenario.sail"), {"64": "property", "129": "property129"},
                                  Path("plugin"), Path(directory), 1))
        self.assertEqual(len(rows), 4)
        for _, _, _, results in rows:
            for result in results.values():
                self.assertEqual(result.status, "FAIL")
                self.assertIn("Sail 编译失败", result.errors[0])

    def test_shared_unexpected_ram_read_fails_the_independent_spec(self):
        scene = parse_scene(self.header, self.scenario, shapes=(".shape",))
        observed, _ = summarize_paths([path(memory=[memory_read("#x2a", "true")])], scene, 30)
        with self.assertRaisesRegex(CheckError, "访问顺序与次数"):
            verify_expected_outcomes(scene, observed)


class CapabilityFailure(unittest.TestCase):
    def results(self, *, profile="default", bitvector="64", failures=None, errors=(), semantic=False,
                split=False, extra_probe=False):
        observed = ({(0,): "ok", (1,): "ok"}, [((0,), (1,))])
        alternative = ({(0,): "bad", (1,): "ok"} if semantic else observed[0],
                       [((0,),), ((1,),)] if split else observed[1])
        header = ('inputs = { path_x = 1 }\njoin_probes = [{ probe = "finish", off = [["*"]], merged = [["*"]] }]\n'
                  '[[capability_xfails]]\nmode = "recursive"\n'
                  'profile = "default"\nbitvector = 64\n'
                  'checks = { "join_probes.finish" = { reason = "共同续接进了两次", groups = [[[0]], [[1]]] }'
                  + (', "join_probes.after" = { reason = "调用方未汇合", groups = [[[0]], [[1]]] }' if extra_probe else '') + ' }')
        scene = parse_scene(header.replace('merged = [["*"]] }]', 'merged = [["*"]] }, { probe = "after", off = [["*"]], merged = [["*"]] }]'), "loops/fixed-loop-body-merge")
        if failures is None:
            failures = {"join_probes.finish": "仍有两组"}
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
        self.assertEqual(self.results(extra_probe=True)["recursive"].status, "XPASS")

    def test_delivery_partition_alone_cannot_fail_the_cell(self):
        self.assertEqual([r.status for r in self.results(split=True).values()], ["PASS", "XFAIL", "PASS"])

    def diagnostic(self, stderr, returncode=0):
        scene = parse_scene('symbolic_loop_report = { function = "spin", line = 14, symbol = "keep_going" }',
                            "loops/unbounded-symbolic-count")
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
        filename = "unbounded-symbolic-count.sail"
        found = ('{"kind":"symbolic_loop_report","function":"spin","classification":"invariant_symbolic_guard",'
                 f'"source":"../{filename}:14","symbol":"keep_going"}}\n')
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
        scene = parse_scene("symbolic_loop_decisions = 0", "loops/fixed-loop-body-merge")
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
                            "loops/fixed-loop-body-merge")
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

    def test_general_call_observations_check_counts_and_concrete_values(self):
        scene = parse_scene('loop_entries = [{ function = "step", arg = 0, values = [32, "symbolic"] }]',
                            "width/vpn-index")
        concrete = {"kind": "integer", "value": "32"}
        guarded = {"kind": "guarded", "selector": 7, "choices": 2}
        symbolic = {"kind": "symbolic", "symbol": 8}
        for arg in (guarded, symbolic):
            with self.subTest(arg=arg):
                calls = [{"function": "step", "args": [arg]}, {"function": "step", "args": [concrete]}]
                result = ModeResult(diagnostics={"loop_observations": {"calls": calls, "calls_truncated": False}})
                verify_loop_observations(scene, result)
                self.assertFalse(result.errors or result.capability_failures)
                calls.append(calls[0])
                verify_loop_observations(scene, result)
                self.assertIn("期望 [32, 'symbolic']", result.errors[0])

    def test_round_guards_require_exact_atoms_and_complete_ordered_rounds(self):
        scene = parse_scene('inputs = { path_cfg = 2 }\nround_guard = { function = "step", arg = 0, '
                            'input = "path_cfg", rounds = [{ value = 0, bits = [] }, '
                            '{ value = 1, bits = [0] }] }', "loops/round-guard-no-growth", shapes=(".off.shape",))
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
        scene = parse_scene("decided_read_ite_refs = 0", "loops/decided-merge-condition")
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


class JoinProbes(unittest.TestCase):
    scene = {**DEFAULTS, "inputs": {"path_x": 1}, "join_probes": [
        {"probe": "before", "off": [[[0]], [[1]]], "merged": [[[0]], [[1]]]},
        {"probe": "after", "off": [[[0]], [[1]]], "merged": [["*"]]},
    ]}

    def probe(self, name, occurrence, predicate="true"):
        return {"probe": name, "occurrence": occurrence, "guard_smtlib": predicate}

    def check(self, paths):
        from run_scenarios import join_probe_differences
        return join_probe_differences(paths, self.scene, "recursive", 10)[1]

    def test_multiple_probes_and_unordered_equivalent_guards(self):
        self.assertEqual(self.check([{**path(), "join_probes": [
            self.probe("before", 10, "(not (= x #b0))"),
            self.probe("after", 12, "(or (= x #b0) (= x #b1))"),
            self.probe("before", 11, "(= x #b0)"),
        ]}]), {})

    def test_missing_and_duplicate_input(self):
        before = [self.probe("before", 1, "(= x #b0)"), self.probe("before", 2, "(= x #b1)")]
        for after in (
            [self.probe("after", 3, "(= x #b0)")],
            [self.probe("after", 3), self.probe("after", 4, "(= x #b0)")],
        ):
            with self.subTest(after=after):
                self.assertEqual(set(self.check([{**path(), "join_probes": before + after}])), {"join_probes.after"})

    def test_early_and_late_join(self):
        self.assertEqual(set(self.check([{**path(), "join_probes": [
            self.probe("before", 1),
            self.probe("after", 2, "(= x #b0)"),
            self.probe("after", 3, "(= x #b1)"),
        ]}])), {"join_probes.before", "join_probes.after"})

    def test_shared_prefix_counts_as_one_execution(self):
        self.assertEqual(self.check([
            {**path("(assert (= x #b0))"), "join_probes": [self.probe("before", 1), self.probe("after", 3)]},
            {**path("(assert (= x #b1))"), "join_probes": [self.probe("before", 2), self.probe("after", 3)]},
        ]), {})

    def test_same_multiplicity_different_known_partition_is_a_failure(self):
        from run_scenarios import join_probe_differences
        scene = {**self.scene, "inputs": {"path_x": 2}, "join_probes": [
            {"probe": "finish", "off": [], "merged": [["*"]]}]}
        split = {**path(), "guard_smtlib": "(declare-const x (_ BitVec 2))", "join_probes": [
            self.probe("finish", 1, "(bvult x #b10)"), self.probe("finish", 2, "(bvuge x #b10)")]}
        known = {"join_probes.finish": {"reason": "按低位分组", "groups": [[[0], [2]], [[1], [3]]]}}
        with self.assertRaisesRegex(CheckError, "已登记差距"):
            join_probe_differences([split], scene, "flat", 5, expected_failures=known)

    def test_same_occurrence_cannot_be_delivered_twice_for_one_input_on_one_trace(self):
        event = self.probe("after", 3)
        with self.assertRaisesRegex(CheckError, "重复"):
            self.check([{**path(), "join_probes": [event, event]}])

    def test_shared_first_iteration_cannot_be_swapped_with_private_second_iteration(self):
        from run_scenarios import join_probe_differences
        scene = {**self.scene, "join_probes": [{"probe": "step", "off": [], "merged": [["*"], [[1]]]}]}
        shared, private = self.probe("step", 1), self.probe("step", 2, "(= x #b1)")
        self.assertFalse(join_probe_differences([{**path(), "join_probes": [shared, private]}], scene, "flat", 5)[1])
        with self.assertRaisesRegex(CheckError, "轮次"):
            join_probe_differences([{**path(), "join_probes": [private, shared]}], scene, "flat", 5)

    def test_probe_guard_must_be_decided_by_input(self):
        with self.assertRaisesRegex(CheckError, "唯一"):
            self.check([{**path(), "join_probes": [self.probe("after", 3, "free")]}])


if __name__ == "__main__":
    unittest.main()
