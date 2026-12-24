//! 解析 DUT 反馈产物，解析错误与差分结果分别记录。
use regex::Regex;
use std::collections::BTreeMap;
use std::sync::LazyLock;

pub(super) fn parse_dat(text: &str) -> Result<BTreeMap<String, u64>, String> {
    if !text.ends_with('\n') {
        return Err("覆盖文件末行不完整".into());
    }
    let mut lines = text.lines();
    if !matches!(lines.next(), Some("COVERAGE-3" | "# SystemC::Coverage-3")) {
        return Err("覆盖文件头不受支持".into());
    }
    let mut points = BTreeMap::<String, u64>::new();
    for (index, line) in lines.enumerate() {
        let Some((point, hits)) = line.strip_prefix("C '").and_then(|line| line.rsplit_once("' ")) else {
            return Err(format!("覆盖文件第 {} 行缺少覆盖点或计数", index + 2));
        };
        if point.is_empty() {
            return Err(format!("覆盖文件第 {} 行的覆盖点为空", index + 2));
        }
        let hits: u64 = hits.trim().parse().map_err(|_| format!("覆盖文件第 {} 行的计数无效", index + 2))?;
        if hits != 0 {
            let count = points.entry(point.into()).or_default();
            *count = count.checked_add(hits).ok_or("覆盖点计数溢出")?;
        }
    }
    Ok(points)
}

pub(in crate::isarch::fuzz) fn read_dat(path: &std::path::Path) -> Result<BTreeMap<String, u64>, String> {
    let data = std::fs::read_to_string(path).map_err(|error| error.to_string());
    let removed = std::fs::remove_file(path);
    match removed {
        Err(error) if error.kind() != std::io::ErrorKind::NotFound => Err(format!("清理覆盖文件失败：{error}")),
        _ => parse_dat(&data?),
    }
}

pub(in crate::isarch::fuzz) fn read_dat_keep(path: &std::path::Path) -> Result<BTreeMap<String, u64>, String> {
    let data = std::fs::read_to_string(path).map_err(|error| error.to_string())?;
    parse_dat(&data)
}

pub(super) fn parse_perf(log: &str) -> (BTreeMap<String, u64>, BTreeMap<String, Vec<f64>>) {
    static COUNTER: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"\[PERF\s*\]\s*(?:\[[^\]]*\]\s*)*([\w.$/\[\]-]+)\s*:\s*([\w.$/\[\]-]+)\s*[,=:]\s*([0-9][0-9.,]*(?:[eE][+-]?[0-9]+)?)").unwrap()
    });
    static SUMMARY: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(
            r"\b(instrCnt|minstret|cycleCnt|mcycle|Executed cycles|simulation cycles|Guest cycle spent|simCycles|sim_cycles|cycles|IPC)\s*[:=]\s*([0-9][0-9.,]*)",
        )
        .unwrap()
    });
    static LINE_SUMMARY: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"(?m)^[ \t]*(Cycles|Instructions Retired)[ \t]*:[ \t]*([0-9][0-9,]*)[ \t]*\r?$").unwrap()
    });
    static COMPLETED_CYCLES: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(
            r"(?:Completed|Simulation terminated|\*\*\*\s*(?:PASSED|SUCCESS|FAILED)\s*\*\*\*[^\r\n]*?)\s+after\s+([0-9][0-9,]*)\s+(simulation\s+)?cycles\b",
        )
        .unwrap()
    });
    static TSI_ASSERTION_CYCLES: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(
            r"(?m)^\[([0-9]+)\]\s+%Error:\s+TestHarness\.sv:\d+:\s+Assertion failed in TestDriver\.testHarness:\s+Assertion failed:\s+\*\*\*\s+FAILED\s+\*\*\*\s+\(exit code = +73\)",
        )
        .unwrap()
    });
    let mut counters = BTreeMap::<String, u64>::new();
    let mut gauges = BTreeMap::<String, Vec<f64>>::new();
    for captures in COUNTER.captures_iter(log) {
        let name = &captures[2];
        let mut value = captures[3].trim_end_matches(',').replace(',', "");
        if value.ends_with('.') {
            value.pop();
        }
        let key = format!("{}.{}", &captures[1], name);
        let metric = name.to_ascii_lowercase();
        if ["max", "min", "avg", "ratio", "rate", "latency", "ipc"].iter().any(|kind| metric.contains(kind))
            || value.contains(['.', 'e', 'E'])
        {
            if let Ok(value) = value.parse::<f64>() {
                if value.is_finite() {
                    gauges.entry(key).or_default().push(value);
                }
            }
        } else if let Ok(value) = value.parse() {
            let total = counters.entry(key).or_default();
            *total = total.saturating_add(value);
        }
    }
    for captures in SUMMARY.captures_iter(log) {
        let name = &captures[1];
        let value = captures[2].trim_end_matches(',').replace(',', "");
        if name == "IPC" {
            if let Ok(value) = value.parse::<f64>() {
                if value.is_finite() {
                    gauges.entry(name.into()).or_default().push(value);
                }
            }
        } else if let Ok(value) = value.parse() {
            let key = match name {
                "instrCnt" | "minstret" => "instrCnt",
                "cycleCnt" | "mcycle" | "cycles" => "hardware_cycles",
                _ => "simulation_cycles",
            };
            counters.insert(key.into(), value);
        }
    }
    for captures in LINE_SUMMARY.captures_iter(log) {
        let value = captures[2].replace(',', "");
        if let Ok(value) = value.parse::<u64>() {
            let key = match &captures[1] {
                "Cycles" => "hardware_cycles",
                "Instructions Retired" => "instrCnt",
                _ => unreachable!(),
            };
            counters.entry(key.into()).or_insert(value);
        }
    }
    for captures in COMPLETED_CYCLES.captures_iter(log) {
        let value = captures[1].replace(',', "");
        if let Ok(value) = value.parse::<u64>() {
            if captures.get(2).is_some() {
                counters.entry("simulation_cycles".into()).or_insert(value);
            } else {
                counters.entry("hardware_cycles".into()).or_insert(value);
            }
        }
    }
    if !counters.contains_key("simulation_cycles") {
        if let Some(captures) = TSI_ASSERTION_CYCLES.captures(log) {
            if let Ok(value) = captures[1].parse::<u64>() {
                counters.insert("simulation_cycles".into(), value);
            }
        }
    }
    (counters, gauges)
}

#[cfg(test)]
mod tests;
