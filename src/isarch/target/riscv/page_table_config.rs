//! RISC-V 页表布局与 TOML 配置。
use isla_lib::config::parse_u64_value;
use std::str::FromStr;
use toml::Value;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PageTableMode {
    SV39,
    SV48,
}

impl FromStr for PageTableMode {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s {
            "sv39" => Ok(PageTableMode::SV39),
            "sv48" => Ok(PageTableMode::SV48),
            _ => Err(format!("Unknown page table mode {}", s)),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PageTablePreset {
    Identity,
    Offset,
    ProtectedLinear,
    SymbolicMapping,
}

impl FromStr for PageTablePreset {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s {
            "identity" => Ok(PageTablePreset::Identity),
            "offset" => Ok(PageTablePreset::Offset),
            "protected" => Ok(PageTablePreset::ProtectedLinear),
            "symbolic" => Ok(PageTablePreset::SymbolicMapping),
            _ => Err(format!("Unknown page table preset {}", s)),
        }
    }
}

#[derive(Debug, Clone)]
pub struct ProtectedRange {
    pub base: u64,
    pub size: u64,
    pub flags: String,
}

#[derive(Debug, Clone)]
pub struct PageTableConfig {
    pub mode: PageTableMode,
    pub preset: PageTablePreset,
    pub base: u64,
    pub page_size: u64,
    pub offset: Option<i64>,
    pub protected_ranges: Option<Vec<ProtectedRange>>,
}

fn parse_i64_value(s: &str) -> Result<i64, String> {
    if let Some(hex) = s.strip_prefix("0x") { i64::from_str_radix(hex, 16) } else { s.parse::<i64>() }
        .map_err(|e| format!("Could not parse '{}' as i64: {}", s, e))
}

fn parse_aligned_u64_value(value: &Value, context: &str) -> Result<u64, String> {
    let parsed = parse_u64_value(value, context)?;
    require_page_aligned(parsed, context)?;
    Ok(parsed)
}

pub(super) fn require_page_aligned(value: u64, context: &str) -> Result<(), String> {
    if value % 4096 != 0 {
        Err(format!("{} must be page-aligned", context))
    } else {
        Ok(())
    }
}

pub(super) fn get_page_table_config(config: &Value) -> Result<Option<PageTableConfig>, String> {
    let Some(page_table_config) = config.get("page_table_config") else { return Ok(None) };
    let Some(page_table_config) = page_table_config.as_table() else {
        return Err("page_table_config should be a table".to_string());
    };

    let mode = page_table_config
        .get("mode")
        .and_then(Value::as_str)
        .ok_or_else(|| "page_table_config.mode should be a string".to_string())?
        .parse::<PageTableMode>()?;
    let preset = page_table_config
        .get("preset")
        .and_then(Value::as_str)
        .ok_or_else(|| "page_table_config.preset should be a string".to_string())?
        .parse::<PageTablePreset>()?;
    let base = page_table_config
        .get("base")
        .ok_or_else(|| "No page_table_config.base found in config".to_string())
        .and_then(|value| parse_aligned_u64_value(value, "page_table_config.base"))?;
    let page_size = page_table_config
        .get("page_size")
        .ok_or_else(|| "No page_table_config.page_size found in config".to_string())
        .and_then(|value| parse_aligned_u64_value(value, "page_table_config.page_size"))?;
    if page_size != 4096 {
        return Err(format!("page_table_config.page_size must be 4096, got {}", page_size));
    }
    let offset = match page_table_config.get("offset") {
        Some(Value::Integer(i)) => Some(*i),
        Some(Value::String(s)) => Some(parse_i64_value(s)?),
        Some(_) => return Err("page_table_config.offset should be an integer or string".to_string()),
        None => None,
    };
    let protected_ranges = match page_table_config.get("protected_ranges") {
        None => None,
        Some(value) => {
            let Some(ranges) = value.as_array() else {
                return Err("page_table_config.protected_ranges should be an array of tables".to_string());
            };
            Some(
                ranges
                    .iter()
                    .map(|range| {
                        let Some(range) = range.as_table() else {
                            return Err("page_table_config.protected_ranges should be an array of tables".to_string());
                        };
                        let base = range
                            .get("base")
                            .ok_or_else(|| "No page_table_config.protected_ranges.base found in config".to_string())
                            .and_then(|value| {
                                parse_aligned_u64_value(value, "page_table_config.protected_ranges.base")
                            })?;
                        let size = range
                            .get("size")
                            .ok_or_else(|| "No page_table_config.protected_ranges.size found in config".to_string())
                            .and_then(|value| {
                                parse_aligned_u64_value(value, "page_table_config.protected_ranges.size")
                            })?;
                        if size == 0 {
                            return Err("page_table_config.protected_ranges.size must be greater than 0".to_string());
                        }
                        let flags = range
                            .get("flags")
                            .and_then(Value::as_str)
                            .ok_or_else(|| "page_table_config.protected_ranges.flags should be a string".to_string())?
                            .to_string();
                        Ok(ProtectedRange { base, size, flags })
                    })
                    .collect::<Result<Vec<_>, _>>()?,
            )
        }
    };

    Ok(Some(PageTableConfig { mode, preset, base, page_size, offset, protected_ranges }))
}
