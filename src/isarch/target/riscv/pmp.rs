//! RISC-V 保护区与本地中断控制器的配置。
use isla_lib::config::{allowed_table_keys, parse_u64_value};
use std::str::FromStr;
use toml::Value;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PmpMode {
    Tor,
    Na4,
    Napot,
}

impl FromStr for PmpMode {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s {
            "tor" => Ok(PmpMode::Tor),
            "na4" => Ok(PmpMode::Na4),
            "napot" => Ok(PmpMode::Napot),
            _ => Err(format!("Unknown PMP mode {}", s)),
        }
    }
}

#[derive(Debug, Clone)]
pub struct PmpRule {
    pub index: u32,
    pub mode: PmpMode,
    pub base: u64,
    pub size: Option<u64>,
    pub permissions: String,
    pub locked: bool,
}

#[derive(Debug, Clone)]
pub struct PmpConfig {
    pub rules: Vec<PmpRule>,
    pub symbolic: bool,
}

pub(super) fn get_pmp_config(config: &Value) -> Result<Option<PmpConfig>, String> {
    let Some(pmp_config) = config.get("pmp") else { return Ok(None) };
    let Some(pmp_config) = pmp_config.as_table() else {
        return Err("pmp should be a table".to_string());
    };

    allowed_table_keys(pmp_config, "[pmp]", &["symbolic", "rules"])?;

    let symbolic = match pmp_config.get("symbolic") {
        Some(Value::Boolean(b)) => *b,
        Some(_) => return Err("pmp.symbolic should be a boolean".to_string()),
        None => false,
    };

    let rules = match pmp_config.get("rules") {
        None => Vec::new(),
        Some(value) => {
            let Some(rules) = value.as_array() else {
                return Err("pmp.rules should be an array of tables".to_string());
            };

            rules
                .iter()
                .map(|rule| {
                    let Some(rule) = rule.as_table() else {
                        return Err("pmp.rules should be an array of tables".to_string());
                    };

                    allowed_table_keys(
                        rule,
                        "[[pmp.rules]]",
                        &["index", "mode", "base", "size", "permissions", "locked"],
                    )?;

                    let index = rule
                        .get("index")
                        .and_then(Value::as_integer)
                        .ok_or_else(|| "pmp.rules.index should be an integer".to_string())
                        .and_then(|i| {
                            u32::try_from(i).map_err(|e| format!("failed to parse integer in pmp.rules.index: {}", e))
                        })?;
                    if index >= 64 {
                        return Err(format!("pmp.rules.index must be < 64, got {}", index));
                    }
                    let mode = rule
                        .get("mode")
                        .and_then(Value::as_str)
                        .ok_or_else(|| "pmp.rules.mode should be a string".to_string())?
                        .parse::<PmpMode>()?;
                    let base = rule
                        .get("base")
                        .ok_or_else(|| format!("No pmp.rules.base found for index {}", index))
                        .and_then(|value| parse_u64_value(value, &format!("pmp.rules[{}].base", index)))?;
                    let size = match rule.get("size") {
                        Some(value) => Some(parse_u64_value(value, &format!("pmp.rules[{}].size", index))?),
                        None => None,
                    };
                    if matches!(mode, PmpMode::Napot) && size.is_none() {
                        return Err(format!("pmp.rules[{}].size is required for napot mode", index));
                    }
                    if matches!(mode, PmpMode::Napot) {
                        if let Some(size) = size {
                            if size < 8 {
                                return Err(format!("pmp.rules[{}].size must be >= 8 for NAPOT, got {}", index, size));
                            }
                            if !size.is_power_of_two() {
                                return Err(format!(
                                    "pmp.rules[{}].size must be a power of 2 for NAPOT, got {}",
                                    index, size
                                ));
                            }
                            if base % size != 0 {
                                return Err(format!(
                                    "pmp.rules[{}].base 0x{:x} must be aligned to size 0x{:x}",
                                    index, base, size
                                ));
                            }
                        }
                    }
                    let permissions = rule
                        .get("permissions")
                        .and_then(Value::as_str)
                        .ok_or_else(|| "pmp.rules.permissions should be a string".to_string())?
                        .to_string();
                    if permissions.contains('w') && !permissions.contains('r') {
                        return Err(format!(
                            "pmp.rules[{}].permissions 'w' requires 'r' (W=1,R=0 is reserved in RISC-V)",
                            index
                        ));
                    }
                    let locked = match rule.get("locked") {
                        Some(Value::Boolean(b)) => *b,
                        Some(_) => return Err("pmp.rules.locked should be a boolean".to_string()),
                        None => false,
                    };

                    Ok(PmpRule { index, mode, base, size, permissions, locked })
                })
                .collect::<Result<Vec<_>, _>>()?
        }
    };

    Ok(Some(PmpConfig { rules, symbolic }))
}

pub(super) fn get_clint_enabled(config: &Value) -> Result<Option<bool>, String> {
    match config.get("clint_enabled") {
        Some(value) => value.as_bool().map(Some).ok_or_else(|| "clint_enabled should be a boolean".to_string()),
        None => Ok(None),
    }
}
