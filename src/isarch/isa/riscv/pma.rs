use isla_lib::config::{allowed_table_keys, parse_u64_value};
use std::str::FromStr;
use toml::Value;

/// `zmisaligned_fault` 枚举（IR rv64d.ir:671）的配置镜像。模型字段语义见
/// zpmaCheck：NoFault 不因未对齐 trap；AccessFault/AlignmentFault 在地址
/// 未对齐时分别转 access/alignment fault。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PmaMisalignedFault {
    NoFault,
    AccessFault,
    AlignmentFault,
}

impl FromStr for PmaMisalignedFault {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s {
            "no_fault" => Ok(PmaMisalignedFault::NoFault),
            "access_fault" => Ok(PmaMisalignedFault::AccessFault),
            "alignment_fault" => Ok(PmaMisalignedFault::AlignmentFault),
            _ => Err(format!("Unknown PMA misaligned policy {}", s)),
        }
    }
}

/// `zReservability` 枚举（IR rv64d.ir:3161）的配置镜像。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PmaReservability {
    None,
    NonEventual,
    Eventual,
}

impl FromStr for PmaReservability {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s {
            "none" => Ok(PmaReservability::None),
            "non_eventual" => Ok(PmaReservability::NonEventual),
            "eventual" => Ok(PmaReservability::Eventual),
            _ => Err(format!("Unknown PMA reservability {}", s)),
        }
    }
}

/// PMA 支持的 AMO 等级；CAS 等级包含经典 AMO，并分别限定 CAS 最大宽度。
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PmaAtomicSupport {
    None,
    Swap,
    Logical,
    Arithmetic,
    CasW,
    CasD,
    CasQ,
}

impl FromStr for PmaAtomicSupport {
    type Err = String;
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s {
            "none" => Ok(Self::None),
            "swap" => Ok(Self::Swap),
            "logical" => Ok(Self::Logical),
            "arithmetic" => Ok(Self::Arithmetic),
            "cas_w" => Ok(Self::CasW),
            "cas_d" => Ok(Self::CasD),
            "cas_q" => Ok(Self::CasQ),
            _ => Err(format!("未知 PMA atomic_support {}", s)),
        }
    }
}

/// `zPMA` record（IR rv64d.ir:3295）的配置镜像：别名（ram/rom/mmio/hole）
/// 与明细字段都解析到这个结构。字段语义由模型 zpmaCheck 消费。
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PmaAttributes {
    pub readable: bool,
    pub writable: bool,
    pub executable: bool,
    pub cacheable: bool,
    pub coherent: bool,
    pub read_idempotent: bool,
    pub write_idempotent: bool,
    pub supports_cbo_zzero: bool,
    pub misaligned_fault: PmaMisalignedFault,
    pub reservability: PmaReservability,
    pub atomic_support: PmaAtomicSupport,
    pub include_in_device_tree: bool,
}

impl PmaAttributes {
    pub(super) fn supports_amo(&self, operation: u8, width: u64) -> bool {
        use PmaAtomicSupport::*;
        let required = match (operation, width) {
            (2 | 3, 4 | 8) => return self.reservability != PmaReservability::None,
            (1, 4 | 8) => Swap,
            (4 | 8 | 12, 4 | 8) => Logical,
            (0 | 16 | 20 | 24 | 28, 4 | 8) => Arithmetic,
            (5, 4) => CasW,
            (5, 8) => CasD,
            (5, 16) => CasQ,
            _ => return false,
        };
        self.atomic_support >= required
    }

    /// `forbidden`/`excluded`（以及 `backing = "denied"`）写入 `zpma_regions` 时使用的全放行属性：
    /// 确保 Sail 的 `zpmaCheck` 不因权限、非对齐、AMO 或 `cbo.zero` 抢先 trap，让访存抵达
    /// `SeqMemory` 时立即由 `Region::Excluded` 判死为 UNSAT。
    pub fn permissive_for_excluded() -> PmaAttributes {
        PmaAttributes {
            readable: true,
            writable: true,
            executable: true,
            cacheable: true,
            coherent: true,
            read_idempotent: true,
            write_idempotent: true,
            supports_cbo_zzero: true,
            misaligned_fault: PmaMisalignedFault::NoFault,
            reservability: PmaReservability::Eventual,
            atomic_support: PmaAtomicSupport::CasQ,
            include_in_device_tree: false,
        }
    }

    /// attr 别名底座。ram/mmio 镜像 IR 固化 zpma_regions 默认 region 的属性，
    /// rom/hole 取最保守值（rom 只读；hole 全 false）。
    fn from_alias(alias: &str) -> Option<PmaAttributes> {
        let attributes = match alias {
            "ram" => PmaAttributes {
                readable: true,
                writable: true,
                executable: true,
                cacheable: true,
                coherent: true,
                read_idempotent: true,
                write_idempotent: true,
                supports_cbo_zzero: true,
                misaligned_fault: PmaMisalignedFault::NoFault,
                reservability: PmaReservability::Eventual,
                atomic_support: PmaAtomicSupport::CasQ,
                include_in_device_tree: true,
            },
            "rom" => PmaAttributes {
                readable: true,
                writable: false,
                executable: false,
                cacheable: true,
                coherent: true,
                read_idempotent: true,
                write_idempotent: true,
                supports_cbo_zzero: false,
                misaligned_fault: PmaMisalignedFault::NoFault,
                reservability: PmaReservability::None,
                atomic_support: PmaAtomicSupport::CasQ,
                include_in_device_tree: false,
            },
            "mmio" => PmaAttributes {
                readable: true,
                writable: true,
                executable: false,
                cacheable: false,
                coherent: true,
                read_idempotent: false,
                write_idempotent: false,
                supports_cbo_zzero: false,
                misaligned_fault: PmaMisalignedFault::AlignmentFault,
                reservability: PmaReservability::None,
                atomic_support: PmaAtomicSupport::CasQ,
                include_in_device_tree: false,
            },
            "code" => PmaAttributes {
                readable: true,
                writable: false,
                executable: true,
                cacheable: true,
                coherent: true,
                read_idempotent: true,
                write_idempotent: false,
                supports_cbo_zzero: false,
                misaligned_fault: PmaMisalignedFault::NoFault,
                reservability: PmaReservability::None,
                atomic_support: PmaAtomicSupport::None,
                include_in_device_tree: true,
            },
            // forbidden/excluded 语义为“在 SMT 求解空间直接排除（UNSAT），不产生任何行为（包括 Access Fault）”。
            // 因为 Sail 的 zpmaCheck 先于内存访问（Region::Excluded）执行，这里在 zpma_regions 侧放行权限，
            // 让访存抵达 SeqMemory 时立即由 Region::Excluded 判死为 UNSAT，避免 zpmaCheck 抢先产出 Access Fault 路径。
            "forbidden" | "excluded" => Self::permissive_for_excluded(),
            "hole" => PmaAttributes {
                readable: false,
                writable: false,
                executable: false,
                cacheable: false,
                coherent: false,
                read_idempotent: false,
                write_idempotent: false,
                supports_cbo_zzero: false,
                misaligned_fault: PmaMisalignedFault::NoFault,
                reservability: PmaReservability::None,
                atomic_support: PmaAtomicSupport::CasQ,
                include_in_device_tree: false,
            },
            _ => return None,
        };
        Some(attributes)
    }

    /// 无 attr 明细模式的基线：布尔位除 include_in_device_tree=true 外全 false，AMO 等级保持旧平台范围。
    fn detailed_default() -> PmaAttributes {
        PmaAttributes {
            readable: false,
            writable: false,
            executable: false,
            cacheable: false,
            coherent: false,
            read_idempotent: false,
            write_idempotent: false,
            supports_cbo_zzero: false,
            misaligned_fault: PmaMisalignedFault::NoFault,
            reservability: PmaReservability::None,
            atomic_support: PmaAtomicSupport::CasQ,
            include_in_device_tree: true,
        }
    }
}

/// `zPMA_Region` record（IR rv64d.ir:3309）的配置镜像：base+size 布局
/// （非 base+end），属性见 [PmaAttributes]。
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PmaRegionConfig {
    pub name: String,
    pub base: u64,
    pub size: PmaSize,
    pub attributes: PmaAttributes,
    /// 平台 atomic 位；声明后映射到 AMO 权限和 LR/SC 权限。
    pub atomic: Option<bool>,
    pub backing: Option<PmaBacking>,
    /// 引擎级禁探标记：`attr = "forbidden"/"excluded"` 或 `backing = "denied"` 时为 `true`。
    pub forbidden: bool,
}

/// [[pma_regions]] 的 size 字段。`Concrete` 为固定值；
/// `Symbolic` 把 IR 字段 zsizze 声明为 64 位符号常量，并在注入时附加闭区间
/// 取值域约束 [min, max]（bvule）——默认域防全 64 位空间稀释求解。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PmaSize {
    Concrete(u64),
    Symbolic { min: u64, max: u64 },
}

impl PmaSize {
    /// 取值域上界（具体 size 即自身）：重叠自校验用符号域上界做保守检查，
    /// 保证任意模型取值下相邻 region 都不重叠。
    fn upper_bound(&self) -> u64 {
        match self {
            PmaSize::Concrete(size) => *size,
            PmaSize::Symbolic { max, .. } => *max,
        }
    }
}

/// 未声明 size_bounds 时，下界取最小页粒度，上界取 base + size 可表示的最大大小。
const SYMBOLIC_SIZE_DEFAULT_MIN: u64 = 0x1000;

/// 区域实际接线的元数据；本阶段不据此改变模型或 testcase 接纳。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PmaBacking {
    Memory,
    DeviceBus,
    Denied,
}

/// 解析 `[[pma_regions]]`。返回的列表按 base 降序
/// （与 IR 固化 zpma_regions 列表次序一致），并完成 size/溢出/重叠自校验——
/// isarch 不经过模型的 zcheck_mem_layout，排序与重叠检查必须在配置解析做。
pub fn get_pma_regions(config: &Value) -> Result<Option<Vec<PmaRegionConfig>>, String> {
    let Some(pma_regions) = config.get("pma_regions") else { return Ok(None) };
    let Some(pma_regions) = pma_regions.as_array() else {
        return Err("pma_regions should be an array of tables".to_string());
    };

    let mut regions = Vec::with_capacity(pma_regions.len());
    for (index, region) in pma_regions.iter().enumerate() {
        let Some(region) = region.as_table() else {
            return Err("pma_regions should be an array of tables".to_string());
        };

        allowed_table_keys(
            region,
            "[[pma_regions]]",
            &[
                "atomic",
                "atomic_support",
                "backing",
                "name",
                "base",
                "size",
                "size_bounds",
                "attr",
                "readable",
                "writable",
                "executable",
                "cacheable",
                "coherent",
                "read_idempotent",
                "write_idempotent",
                "supports_cbo_zero",
                "misaligned",
                "reservability",
                "include_in_device_tree",
            ],
        )?;

        let name =
            region.get("name").and_then(Value::as_str).map(str::to_string).unwrap_or_else(|| format!("pma{}", index));
        let context = format!("pma_regions.{}", name);
        let base = region
            .get("base")
            .ok_or_else(|| format!("No {}.base found", context))
            .and_then(|value| parse_u64_value(value, &format!("{}.base", context)))?;
        // size = "symbolic" 声明符号边界（可选 size_bounds = [下界, 上界]
        // 闭区间），其余写法仍使用具体十六进制。
        let size = match region.get("size") {
            Some(Value::String(text)) if text == "symbolic" => {
                let (min, max) = match region.get("size_bounds") {
                    None => (SYMBOLIC_SIZE_DEFAULT_MIN, u64::MAX - base),
                    Some(Value::Array(bounds)) if bounds.len() == 2 => {
                        let min = parse_u64_value(&bounds[0], &format!("{}.size_bounds[0]", context))?;
                        let max = parse_u64_value(&bounds[1], &format!("{}.size_bounds[1]", context))?;
                        (min, max)
                    }
                    Some(_) => {
                        return Err(format!("{}.size_bounds should be an array of two integers", context));
                    }
                };
                if min == 0 {
                    return Err(format!("{}.size_bounds lower bound must be greater than 0", context));
                }
                if min > max {
                    return Err(format!(
                        "{}.size_bounds lower bound 0x{:x} exceeds upper bound 0x{:x}",
                        context, min, max
                    ));
                }
                if base.checked_add(max).is_none() {
                    return Err(format!("{}.base + size_bounds upper bound overflows 64-bit address space", context));
                }
                PmaSize::Symbolic { min, max }
            }
            Some(value) => {
                if region.contains_key("size_bounds") {
                    return Err(format!("{}.size_bounds 只能与 size = \"symbolic\" 搭配", context));
                }
                let size = parse_u64_value(value, &format!("{}.size", context))?;
                if size == 0 {
                    return Err(format!("{}.size must be greater than 0", context));
                }
                if base.checked_add(size).is_none() {
                    return Err(format!("{}.base + size overflows 64-bit address space", context));
                }
                PmaSize::Concrete(size)
            }
            None => return Err(format!("No {}.size found", context)),
        };

        // attr 别名给底座（无 attr 用明细模式基线），明细字段逐项覆盖
        let attr_alias = match region.get("attr") {
            Some(Value::String(alias)) => Some(alias.as_str()),
            Some(_) => return Err(format!("{}.attr should be a string", context)),
            None => None,
        };
        let mut attributes = match attr_alias {
            Some(alias) => PmaAttributes::from_alias(alias)
                .ok_or_else(|| format!("Unknown PMA attr alias {} in {}", alias, context))?,
            None => PmaAttributes::detailed_default(),
        };
        let mut has_detail = false;
        let bool_field = |region: &toml::value::Table, key: &str| -> Result<Option<bool>, String> {
            match region.get(key) {
                Some(Value::Boolean(b)) => Ok(Some(*b)),
                Some(_) => Err(format!("{}.{} should be a boolean", context, key)),
                None => Ok(None),
            }
        };
        for (key, target) in [
            ("readable", &mut attributes.readable),
            ("writable", &mut attributes.writable),
            ("executable", &mut attributes.executable),
            ("cacheable", &mut attributes.cacheable),
            ("coherent", &mut attributes.coherent),
            ("read_idempotent", &mut attributes.read_idempotent),
            ("write_idempotent", &mut attributes.write_idempotent),
            ("supports_cbo_zero", &mut attributes.supports_cbo_zzero),
            ("include_in_device_tree", &mut attributes.include_in_device_tree),
        ] {
            if let Some(value) = bool_field(region, key)? {
                *target = value;
                has_detail = true;
            }
        }
        match region.get("misaligned") {
            Some(Value::String(s)) => {
                attributes.misaligned_fault = s.parse::<PmaMisalignedFault>()?;
                has_detail = true;
            }
            Some(_) => return Err(format!("{}.misaligned should be a string", context)),
            None => (),
        }
        match region.get("reservability") {
            Some(Value::String(s)) => {
                attributes.reservability = s.parse::<PmaReservability>()?;
                has_detail = true;
            }
            Some(_) => return Err(format!("{}.reservability should be a string", context)),
            None => (),
        }
        let atomic = bool_field(region, "atomic")?;
        // 未配置的新字段保持旧平台的 AMO 接纳范围；显式 atomic=true 只保证经典 AMO。
        attributes.atomic_support = match region.get("atomic_support") {
            Some(Value::String(s)) => {
                has_detail = true;
                s.parse::<PmaAtomicSupport>()?
            }
            Some(_) => return Err(format!("{}.atomic_support 应为字符串", context)),
            None => match atomic {
                Some(false) => PmaAtomicSupport::None,
                Some(true) => PmaAtomicSupport::Arithmetic,
                None => attributes.atomic_support,
            },
        };
        if atomic == Some(false) {
            if attributes.atomic_support != PmaAtomicSupport::None
                || (region.contains_key("reservability") && attributes.reservability != PmaReservability::None)
            {
                return Err(format!("{}.atomic=false 与原子权限明细冲突", context));
            }
            attributes.reservability = PmaReservability::None;
        }
        if matches!(attr_alias, Some("forbidden" | "excluded"))
            && (has_detail || atomic.is_some() || region.contains_key("atomic_support"))
        {
            return Err(format!(
                "{} 使用 attr = \"forbidden\"/\"excluded\" 时不得附带权限、对齐或原子明细覆写",
                context
            ));
        }
        if !region.contains_key("attr") && !has_detail {
            return Err(format!("{} 需要 attr 别名或至少一个明细属性字段", context));
        }

        let backing = match region.get("backing") {
            None => None,
            Some(Value::String(value)) => Some(match value.as_str() {
                "memory" => PmaBacking::Memory,
                "device_bus" => PmaBacking::DeviceBus,
                "denied" => PmaBacking::Denied,
                _ => return Err(format!("{}.backing 未知接线 {}", context, value)),
            }),
            Some(_) => return Err(format!("{}.backing 应为字符串", context)),
        };
        let forbidden = matches!(attr_alias, Some("forbidden" | "excluded")) || backing == Some(PmaBacking::Denied);
        regions.push(PmaRegionConfig { name, base, size, attributes, atomic, backing, forbidden });
    }

    // 按 base 降序（IR 固化 zpma_regions 的列表次序），再做相邻重叠检查。
    // 区间按起点排序后，任意重叠必然产生一对相邻重叠。符号 size 用取值域上界
    // 参与检查（保守：任意模型取值下都不重叠）。
    regions.sort_by(|a, b| b.base.cmp(&a.base));
    for pair in regions.windows(2) {
        let (upper, lower) = (&pair[0], &pair[1]);
        let lower_end = lower.base.checked_add(lower.size.upper_bound()).expect("已校验 base+size 上界不溢出");
        if lower_end > upper.base {
            return Err(format!(
                "pma_regions.{} [0x{:x},0x{:x}) 与 pma_regions.{} [0x{:x},0x{:x}) 重叠",
                upper.name,
                upper.base,
                upper.base + upper.size.upper_bound(),
                lower.name,
                lower.base,
                lower_end
            ));
        }
    }

    Ok(Some(regions))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn symbolic_size_respects_the_end_of_the_address_space() {
        let config = |base| {
            format!("[[pma_regions]]\nname = \"ram\"\nbase = \"{base}\"\nsize = \"symbolic\"\nattr = \"ram\"")
                .parse::<Value>()
                .unwrap()
        };
        let regions = get_pma_regions(&config("0xffffffffffffefff")).unwrap().unwrap();
        assert_eq!(regions[0].size, PmaSize::Symbolic { min: 0x1000, max: 0x1000 });
        assert_eq!(
            get_pma_regions(&config("0xfffffffffffff000")).unwrap_err(),
            "pma_regions.ram.size_bounds lower bound 0x1000 exceeds upper bound 0xfff"
        );
    }
}
