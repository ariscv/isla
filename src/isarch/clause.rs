use isla_lib::zencode;

/// 归一化用户输入的 clause 名称：
/// - 首字母是小写 z 时视为 Sail zname，保持不变
/// - 否则视为源码中的原始名称，转换成 zencode 后的 zname
pub fn normalize_clause_name(input: &str) -> String {
    if input.starts_with('z') {
        input.to_string()
    } else {
        zencode::encode(input)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalize_clause_name_keeps_existing_zname() {
        assert_eq!(normalize_clause_name("zRTYPE"), "zRTYPE");
    }

    #[test]
    fn normalize_clause_name_encodes_original_name() {
        assert_eq!(normalize_clause_name("RTYPE"), "zRTYPE");
    }

    #[test]
    fn normalize_clause_name_encodes_special_chars_in_original_name() {
        assert_eq!(normalize_clause_name("C_ADDIW"), "zC_ADDIW");
    }

    #[test]
    fn normalize_clause_name_encodes_original_name_starting_with_uppercase_z() {
        assert_eq!(normalize_clause_name("ZVKSHA2TYPE"), "zZVKSHA2TYPE");
    }
}
