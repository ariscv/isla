//! 独立外部行为测试驱动：加载极简纯抽象场景 JSON，直接驱动 `isla::isarch::fuzz`
//! 真实生产引擎，输出结构化轨迹日志与“期望 vs 实际”核对报告。

#[path = "scenarios_runner/mod.rs"]
mod scenarios_runner;

use scenarios_runner::{
    antistarvation_and_scope::{
        run_antistarvation, run_target_scope, AntistarvationScenario, TargetScopeScenario,
    },
    dag_jump_and_prior::{
        run_dag_path_jump_plan, run_semantic_prior, DagJumpPlanScenario, SemanticPriorScenario,
    },
    diversity_and_feedback::{
        run_data_diversity, run_vector_feedback, DataDiversityScenario, VectorFeedbackScenario,
    },
    journal_and_corpus::{
        run_compact_journal, run_corpus_dedup, CompactJournalScenario, CorpusDedupScenario,
    },
    oracle_and_lifecycle::{
        run_round_and_stop, run_three_way_oracle, RoundAndStopScenario, ThreeWayOracleScenario,
    },
    seed_and_balance::{
        run_autobalance_and_gates, run_lazy_seed_ordering, AutobalanceScenario, LazySeedScenario,
    },
};
use serde::Deserialize;
use std::{
    path::{Path, PathBuf},
    process::ExitCode,
};

#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ScenarioSpec {
    Antistarvation(AntistarvationScenario),
    TargetScope(TargetScopeScenario),
    DagPathJumpPlan(DagJumpPlanScenario),
    SemanticPriorSlidingWindow(SemanticPriorScenario),
    DataDiversityFeedback(DataDiversityScenario),
    VectorFeedbackAndCycleDelta(VectorFeedbackScenario),
    CompactJournalRecovery(CompactJournalScenario),
    CorpusDedupAndReconfirm(CorpusDedupScenario),
    LazySeedFairOrdering(LazySeedScenario),
    AutobalanceAndGates(AutobalanceScenario),
    ThreeWayOracleAndPolicy(ThreeWayOracleScenario),
    RoundAndStopInvariants(RoundAndStopScenario),
}

#[derive(Debug)]
pub struct CheckRow {
    pub rule: String,
    pub expected: String,
    pub actual: String,
    pub passed: bool,
}

#[derive(Debug)]
pub struct ScenarioReport {
    pub name: String,
    pub mode: &'static str,
    pub trace_lines: Vec<String>,
    pub checks: Vec<CheckRow>,
}

impl ScenarioReport {
    pub fn passed(&self) -> bool {
        self.checks.iter().all(|c| c.passed)
    }

    pub fn violations(&self) -> Vec<&CheckRow> {
        self.checks.iter().filter(|c| !c.passed).collect()
    }

    pub fn render(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!(
            "==================== SCENARIO: {} [mode={}] ====================\n",
            self.name, self.mode
        ));
        for line in &self.trace_lines {
            out.push_str(line);
            out.push('\n');
        }
        out.push_str("\n--- Expected vs Actual ---\n");
        out.push_str(&format!("{:<42} | {:<32} | {:<32} | {}\n", "check", "expected", "actual", "status"));
        out.push_str(&format!("{:-<42}-+-{:-<32}-+-{:-<32}-+-------\n", "", "", ""));
        for c in &self.checks {
            let status = if c.passed { "PASS" } else { "FAIL" };
            out.push_str(&format!("{:<42} | {:<32} | {:<32} | {}\n", c.rule, c.expected, c.actual, status));
        }
        let violations = self.violations();
        if violations.is_empty() {
            out.push_str(&format!("\nVERDICT: PASS ({}/{} checks passed)\n", self.checks.len(), self.checks.len()));
        } else {
            out.push_str(&format!("\nVERDICT: FAIL ({} violation(s)):\n", violations.len()));
            for v in violations {
                out.push_str(&format!("  [VIOLATION] {}: expected {}, got {}\n", v.rule, v.expected, v.actual));
            }
        }
        out
    }
}

pub fn run_scenario_file(path: &Path, simulate_broken: bool) -> Result<ScenarioReport, String> {
    let raw = std::fs::read_to_string(path).map_err(|e| format!("读取场景文件 {} 失败：{e}", path.display()))?;
    let spec: ScenarioSpec =
        serde_json::from_str(&raw).map_err(|e| format!("解析场景文件 {} 失败：{e}", path.display()))?;
    Ok(match spec {
        ScenarioSpec::Antistarvation(s) => run_antistarvation(&s, simulate_broken),
        ScenarioSpec::TargetScope(s) => run_target_scope(&s, simulate_broken),
        ScenarioSpec::DagPathJumpPlan(s) => run_dag_path_jump_plan(&s, simulate_broken),
        ScenarioSpec::SemanticPriorSlidingWindow(s) => run_semantic_prior(&s, simulate_broken),
        ScenarioSpec::DataDiversityFeedback(s) => run_data_diversity(&s, simulate_broken),
        ScenarioSpec::VectorFeedbackAndCycleDelta(s) => run_vector_feedback(&s, simulate_broken),
        ScenarioSpec::CompactJournalRecovery(s) => run_compact_journal(&s, simulate_broken),
        ScenarioSpec::CorpusDedupAndReconfirm(s) => run_corpus_dedup(&s, simulate_broken),
        ScenarioSpec::LazySeedFairOrdering(s) => run_lazy_seed_ordering(&s, simulate_broken),
        ScenarioSpec::AutobalanceAndGates(s) => run_autobalance_and_gates(&s, simulate_broken),
        ScenarioSpec::ThreeWayOracleAndPolicy(s) => run_three_way_oracle(&s, simulate_broken),
        ScenarioSpec::RoundAndStopInvariants(s) => run_round_and_stop(&s, simulate_broken),
    })
}

fn default_scenarios_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("test/fuzz/scenarios")
}

#[allow(dead_code)]
fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut simulate_broken = false;
    let mut scenario_paths: Vec<PathBuf> = Vec::new();
    let mut run_all = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--simulate-broken" => simulate_broken = true,
            "--all" => run_all = true,
            "--scenario" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("用法：fuzz-behavioral [--all | --scenario <file.json>...] [--simulate-broken]");
                    return ExitCode::from(2);
                }
                scenario_paths.push(PathBuf::from(&args[i]));
            }
            other => {
                eprintln!("未知参数：{other}");
                eprintln!("用法：fuzz-behavioral [--all | --scenario <file.json>...] [--simulate-broken]");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }

    if run_all || scenario_paths.is_empty() {
        let dir = default_scenarios_dir();
        let mut entries: Vec<PathBuf> = std::fs::read_dir(&dir)
            .unwrap_or_else(|e| panic!("无法读取场景目录 {}：{e}", dir.display()))
            .filter_map(|e| e.ok().map(|de| de.path()))
            .filter(|p| p.extension().and_then(|ext| ext.to_str()) == Some("json"))
            .collect();
        entries.sort();
        scenario_paths = entries;
    }

    let mut all_passed = true;
    for path in &scenario_paths {
        match run_scenario_file(path, simulate_broken) {
            Ok(report) => {
                print!("{}", report.render());
                if !report.passed() {
                    all_passed = false;
                }
            }
            Err(err) => {
                eprintln!("[ERROR] {err}");
                all_passed = false;
            }
        }
    }

    if all_passed {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
