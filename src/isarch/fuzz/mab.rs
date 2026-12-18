//! ReFuzzRTL (2026) Multi-Armed Bandit (MAB) adaptive mutation operator scheduler
//! (strictly feature-gated behind `--features fuzz-mab`).
//!
//! Maps concrete mutation operator families in IsArchFuzz to bandit arms and adaptively
//! schedules operators via UCB1 or epsilon-greedy (`eps = 0.15`) using deterministic
//! per-arm reward statistics seeded from `--fuzz-seed`.

use rand::{RngCore, SeedableRng};
use rand_chacha::ChaCha8Rng;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::str::FromStr;

/// Exploration constant $c = \sqrt{2}$ for UCB1.
pub const UCB1_EXPLORATION_C: f64 = std::f64::consts::SQRT_2;

/// Exploration probability $\varepsilon = 0.15$ for $\varepsilon$-greedy.
pub const EPS_GREEDY_EPSILON: f64 = 0.15;

/// Reward granted when a mutation yields new coverage / feedback novelty.
pub const REWARD_NOVELTY: f64 = 1.0;

/// Reward granted when a mutation discovers a new hardware bug / disagreement.
pub const REWARD_BUG: f64 = 3.0;

/// ReFuzzRTL MAB scheduler mode.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum MabMode {
    /// Complete no-op; preserves exact existing mutation operator selection.
    #[default]
    Off,
    /// UCB1 adaptive arm selection ($\bar{r}_i + c \sqrt{\ln(N) / n_i}$).
    Ucb1,
    /// $\varepsilon$-greedy ($\varepsilon = 0.15$) adaptive arm selection.
    EpsGreedy,
}

impl MabMode {
    pub fn is_enabled(self) -> bool {
        !matches!(self, Self::Off)
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Off => "off",
            Self::Ucb1 => "ucb1",
            Self::EpsGreedy => "eps-greedy",
        }
    }
}

impl FromStr for MabMode {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.trim().to_ascii_lowercase().as_str() {
            "off" => Ok(Self::Off),
            "ucb1" => Ok(Self::Ucb1),
            "eps-greedy" | "eps_greedy" => Ok(Self::EpsGreedy),
            other => Err(format!("--fuzz-mab-mode 必须为 off、ucb1 或 eps-greedy，收到 {other:?}")),
        }
    }
}

/// Concrete mutation operator families in IsArchFuzz mapped to bandit arms.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MutationArm {
    /// Operator A: SMT solver mutation within the same guard class.
    WithinClass = 0,
    /// Operator B: SMT solver mutation targeting a neighboring guard class.
    Neighbor = 1,
    /// Operator S: Speculative flush shadow instruction synthesis / growth.
    Shadow = 2,
    /// Operator A+P: Within-class SMT mutation with serialization prelude attachment.
    PreludeWithinClass = 3,
    /// Operator SD: DRVFuzz SDModel sensitive data injection (when hybrid DRVFuzz is active).
    SdModel = 4,
    /// Operator SF: SimFuzz similarity-guided block-level mutation (when hybrid SimFuzz is active).
    SimFuzz = 5,
}

impl MutationArm {
    pub const COUNT: usize = 6;

    #[allow(dead_code)]
    pub const ALL: [Self; Self::COUNT] = [
        Self::WithinClass,
        Self::Neighbor,
        Self::Shadow,
        Self::PreludeWithinClass,
        Self::SdModel,
        Self::SimFuzz,
    ];

    #[inline]
    pub fn index(self) -> usize {
        self as usize
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::WithinClass => "within_class",
            Self::Neighbor => "neighbor",
            Self::Shadow => "shadow",
            Self::PreludeWithinClass => "prelude_within_class",
            Self::SdModel => "sdmodel",
            Self::SimFuzz => "simfuzz",
        }
    }
}

/// Per-arm realized statistics.
#[derive(Clone, Debug, Default)]
pub struct ArmStats {
    pub name: &'static str,
    pub pulls: u64,
    pub dispatches: u64,
    pub total_reward: f64,
    pub novelty_hits: u64,
    pub bug_hits: u64,
}

impl ArmStats {
    fn new(arm: MutationArm) -> Self {
        Self {
            name: arm.as_str(),
            pulls: 0,
            dispatches: 0,
            total_reward: 0.0,
            novelty_hits: 0,
            bug_hits: 0,
        }
    }

    pub fn mean_reward(&self) -> f64 {
        if self.pulls == 0 {
            0.0
        } else {
            self.total_reward / (self.pulls as f64)
        }
    }
}

/// Deterministic Multi-Armed Bandit operator scheduler.
#[derive(Debug)]
pub struct MabScheduler {
    mode: MabMode,
    arms: [ArmStats; MutationArm::COUNT],
    total_pulls: u64,
    rng: ChaCha8Rng,
}

impl MabScheduler {
    pub fn new(mode: MabMode, seed: u64) -> Self {
        let mut digest = Sha256::new();
        digest.input(b"isarch-fuzz-mab-v1\0");
        digest.input(seed.to_le_bytes());
        let key: [u8; 32] = digest.result().into();
        let rng = ChaCha8Rng::from_seed(key);

        let arms = [
            ArmStats::new(MutationArm::WithinClass),
            ArmStats::new(MutationArm::Neighbor),
            ArmStats::new(MutationArm::Shadow),
            ArmStats::new(MutationArm::PreludeWithinClass),
            ArmStats::new(MutationArm::SdModel),
            ArmStats::new(MutationArm::SimFuzz),
        ];

        Self { mode, arms, total_pulls: 0, rng }
    }

    #[allow(dead_code)]
    pub fn mode(&self) -> MabMode {
        self.mode
    }

    #[allow(dead_code)]
    pub fn total_pulls(&self) -> u64 {
        self.total_pulls
    }

    #[allow(dead_code)]
    pub fn arm_stats(&self, arm: MutationArm) -> &ArmStats {
        &self.arms[arm.index()]
    }

    /// Select one mutation arm from the non-empty `eligible` slice according to `self.mode`.
    ///
    /// Guarantees deterministic cold-start (each eligible unpulled arm is tried first) and
    /// deterministic tie-breaking by arm index.
    pub fn select(&mut self, eligible: &[MutationArm]) -> MutationArm {
        assert!(!eligible.is_empty(), "MAB 调度至少需要一个可用算子臂");

        if eligible.len() == 1 || self.mode == MabMode::Off {
            let chosen = eligible[0];
            self.arms[chosen.index()].dispatches += 1;
            return chosen;
        }

        // Cold-start phase 1: any eligible arm that has neither been pulled nor dispatched yet.
        if let Some(&unpulled) =
            eligible.iter().find(|&&arm| self.arms[arm.index()].pulls == 0 && self.arms[arm.index()].dispatches == 0)
        {
            self.arms[unpulled.index()].dispatches += 1;
            return unpulled;
        }

        // Cold-start phase 2 (multi-producer in-flight): if any eligible arm still has pulls == 0,
        // pick the one with the fewest dispatches (tie-break by arm index).
        if let Some(&unpulled) = eligible
            .iter()
            .filter(|&&arm| self.arms[arm.index()].pulls == 0)
            .min_by_key(|&&arm| (self.arms[arm.index()].dispatches, arm.index()))
        {
            self.arms[unpulled.index()].dispatches += 1;
            return unpulled;
        }

        let chosen = match self.mode {
            MabMode::Off => eligible[0],
            MabMode::Ucb1 => {
                let n = (self.total_pulls.max(1)) as f64;
                let ln_n = n.ln().max(0.0);
                let mut best_arm = eligible[0];
                let mut best_score = f64::NEG_INFINITY;
                for &arm in eligible {
                    let stats = &self.arms[arm.index()];
                    let mean = stats.mean_reward();
                    let bonus = UCB1_EXPLORATION_C * (ln_n / (stats.pulls as f64)).sqrt();
                    let score = mean + bonus;
                    if score > best_score || (score == best_score && arm.index() < best_arm.index()) {
                        best_score = score;
                        best_arm = arm;
                    }
                }
                best_arm
            }
            MabMode::EpsGreedy => {
                // Uniform float in [0.0, 1.0) from deterministic ChaCha8Rng
                let u = ((self.rng.next_u64() >> 11) as f64) / ((1u64 << 53) as f64);
                if u < EPS_GREEDY_EPSILON {
                    let pick = (self.rng.next_u64() as usize) % eligible.len();
                    eligible[pick]
                } else {
                    let mut best_arm = eligible[0];
                    let mut best_mean = f64::NEG_INFINITY;
                    for &arm in eligible {
                        let mean = self.arms[arm.index()].mean_reward();
                        if mean > best_mean || (mean == best_mean && arm.index() < best_arm.index()) {
                            best_mean = mean;
                            best_arm = arm;
                        }
                    }
                    best_arm
                }
            }
        };

        self.arms[chosen.index()].dispatches += 1;
        chosen
    }

    /// Update the pulled arm with realized execution outcome (`new_coverage`, `new_bug`).
    /// Returns the scalar reward applied.
    pub fn update(&mut self, arm: MutationArm, new_coverage: bool, new_bug: bool) -> f64 {
        let mut reward = 0.0;
        if new_coverage {
            reward += REWARD_NOVELTY;
        }
        if new_bug {
            reward += REWARD_BUG;
        }
        self.update_reward(arm, reward, new_coverage, new_bug);
        reward
    }

    /// Update the pulled arm with an explicit scalar reward and hit flags.
    pub fn update_reward(&mut self, arm: MutationArm, reward: f64, new_coverage: bool, new_bug: bool) {
        let stats = &mut self.arms[arm.index()];
        stats.pulls += 1;
        stats.total_reward += reward;
        if new_coverage {
            stats.novelty_hits += 1;
        }
        if new_bug {
            stats.bug_hits += 1;
        }
        self.total_pulls += 1;
    }

    /// Telemetry snapshot written into `feedback-summary.json` when MAB is enabled.
    pub fn telemetry_json(&self) -> Value {
        let arms: Vec<Value> = self
            .arms
            .iter()
            .map(|stats| {
                json!({
                    "name": stats.name,
                    "pulls": stats.pulls,
                    "mean_reward": stats.mean_reward(),
                    "novelty_hits": stats.novelty_hits,
                    "bug_hits": stats.bug_hits,
                })
            })
            .collect();
        json!({
            "mab_mode": self.mode.as_str(),
            "mab_total_pulls": self.total_pulls,
            "mab_arms": arms,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mab_mode_parses_cli_values() {
        assert_eq!("off".parse::<MabMode>().unwrap(), MabMode::Off);
        assert_eq!("ucb1".parse::<MabMode>().unwrap(), MabMode::Ucb1);
        assert_eq!("eps-greedy".parse::<MabMode>().unwrap(), MabMode::EpsGreedy);
        assert_eq!("EPS-GREEDY".parse::<MabMode>().unwrap(), MabMode::EpsGreedy);
        assert!("invalid".parse::<MabMode>().is_err());

        assert!(!MabMode::Off.is_enabled());
        assert!(MabMode::Ucb1.is_enabled());
        assert!(MabMode::EpsGreedy.is_enabled());
    }

    #[test]
    fn ucb1_cold_start_pulls_each_eligible_arm_once() {
        let mut mab = MabScheduler::new(MabMode::Ucb1, 42);
        let eligible = [MutationArm::WithinClass, MutationArm::Neighbor, MutationArm::Shadow];

        let mut first_round = Vec::new();
        for _ in 0..eligible.len() {
            let arm = mab.select(&eligible);
            first_round.push(arm);
            mab.update(arm, false, false);
        }
        assert_eq!(first_round, eligible);
        assert_eq!(mab.total_pulls(), 3);
        for &arm in &eligible {
            assert_eq!(mab.arm_stats(arm).pulls, 1);
        }
    }

    #[test]
    fn ucb1_converges_to_higher_reward_arm() {
        let mut mab = MabScheduler::new(MabMode::Ucb1, 7);
        let eligible = [MutationArm::WithinClass, MutationArm::Neighbor, MutationArm::Shadow];

        // Shadow yields novelty+bug reliably; WithinClass yields nothing; Neighbor yields occasional novelty.
        for step in 0..200 {
            let arm = mab.select(&eligible);
            match arm {
                MutationArm::Shadow => {
                    mab.update(arm, true, step % 5 == 0);
                }
                MutationArm::Neighbor => {
                    mab.update(arm, step % 10 == 0, false);
                }
                _ => {
                    mab.update(arm, false, false);
                }
            }
        }

        let shadow_pulls = mab.arm_stats(MutationArm::Shadow).pulls;
        let within_pulls = mab.arm_stats(MutationArm::WithinClass).pulls;
        let neighbor_pulls = mab.arm_stats(MutationArm::Neighbor).pulls;
        assert!(shadow_pulls > within_pulls * 3, "shadow={shadow_pulls}, within={within_pulls}");
        assert!(shadow_pulls > neighbor_pulls * 2, "shadow={shadow_pulls}, neighbor={neighbor_pulls}");
        assert_eq!(mab.total_pulls(), 200);
    }

    #[test]
    fn eps_greedy_cold_start_and_converges_to_higher_reward_arm() {
        let mut mab = MabScheduler::new(MabMode::EpsGreedy, 12345);
        let eligible = [MutationArm::WithinClass, MutationArm::Neighbor, MutationArm::Shadow];

        // Cold-start checks each arm once
        for &expected in &eligible {
            let arm = mab.select(&eligible);
            assert_eq!(arm, expected);
            mab.update(arm, arm == MutationArm::Neighbor, false);
        }

        // Neighbor is the clear winner
        for _ in 0..300 {
            let arm = mab.select(&eligible);
            mab.update(arm, arm == MutationArm::Neighbor, false);
        }

        let neighbor_pulls = mab.arm_stats(MutationArm::Neighbor).pulls;
        let within_pulls = mab.arm_stats(MutationArm::WithinClass).pulls;
        let shadow_pulls = mab.arm_stats(MutationArm::Shadow).pulls;
        // With eps = 0.15, Neighbor should get > 80% of pulls while other arms still get explored.
        assert!(neighbor_pulls > 220, "neighbor={neighbor_pulls}");
        assert!(within_pulls > 1, "within should still be explored: {within_pulls}");
        assert!(shadow_pulls > 1, "shadow should still be explored: {shadow_pulls}");
    }

    #[test]
    fn mab_is_deterministic_for_same_seed() {
        let eligible = [MutationArm::WithinClass, MutationArm::Neighbor, MutationArm::Shadow];
        for mode in [MabMode::Ucb1, MabMode::EpsGreedy] {
            let mut m1 = MabScheduler::new(mode, 999);
            let mut m2 = MabScheduler::new(mode, 999);
            for step in 0..100 {
                let a1 = m1.select(&eligible);
                let a2 = m2.select(&eligible);
                assert_eq!(a1, a2);
                let nov = (step % 3 == 0) && (a1 == MutationArm::Shadow);
                let bug = (step % 11 == 0) && (a1 == MutationArm::Neighbor);
                assert_eq!(m1.update(a1, nov, bug), m2.update(a2, nov, bug));
            }
            assert_eq!(m1.telemetry_json(), m2.telemetry_json());
        }
    }

    #[test]
    fn ucb1_includes_simfuzz_and_sdmodel_arms_in_cold_start_and_telemetry() {
        let mut mab = MabScheduler::new(MabMode::Ucb1, 42);
        let eligible = [
            MutationArm::WithinClass,
            MutationArm::Shadow,
            MutationArm::SdModel,
            MutationArm::SimFuzz,
        ];
        let mut pulled = Vec::new();
        for _ in 0..eligible.len() {
            let arm = mab.select(&eligible);
            pulled.push(arm);
            mab.update(arm, arm == MutationArm::SimFuzz, false);
        }
        assert_eq!(pulled, eligible);
        assert_eq!(mab.arm_stats(MutationArm::SimFuzz).pulls, 1);
        assert_eq!(mab.arm_stats(MutationArm::SimFuzz).novelty_hits, 1);
        let telem = mab.telemetry_json();
        let arms = telem["mab_arms"].as_array().unwrap();
        let find_arm = |name: &str| arms.iter().find(|a| a["name"] == name).unwrap();
        assert_eq!(find_arm("simfuzz")["pulls"], 1);
        assert_eq!(find_arm("sdmodel")["pulls"], 1);
    }
}
