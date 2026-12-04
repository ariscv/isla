use super::*;
use isla_lib::{
    bitvector::b64::B64,
    executor::samples::SamplePath,
    ir::{Symtab, Val},
    smt::{checkpoint, Config, Context, Solver},
};

#[test]
fn campaign_records_candidate_exhaustion_before_hardware_or_model_judging() {
    isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
    let signal_lock = super::super::difftest::SIGNAL_TEST_LOCK.lock().unwrap();
    let output = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("output/fuzz-unit/candidates-exhausted");
    std::fs::create_dir_all(&output).unwrap();
    let options = Options {
        mode: Mode::Campaign,
        scenario: "场景".into(),
        corpus: None,
        inputs: None,
        mutations: None,
        output: output.clone(),
        random_seed: 0,
        batch_size: 2,
        budget: Some(4),
        control_percent: 0,
        certify_all: false,
        avoid_known_ppn_overflow: false,
        feedback: false,
        difftest: None,
    };
    let sample = super::super::tests::example_sample();
    let identity =
        ClassIdentity { scenario_config_id: "场景".into(), path_signature: 123, guard_vector: String::new() };
    let directory = Directory { classes: BTreeMap::from([(identity, (0, sample.sample_id))]) };
    let context = Context::new(Config::new());
    let mut solver = Solver::<B64>::new(&context);
    let path = ResidentPath {
        signature: 123,
        checkpoint: checkpoint(&mut solver),
        path: SamplePath {
            terminal: Default::default(),
            pre: BTreeMap::new(),
            post: BTreeMap::new(),
            result: Val::Unit,
            memory: Vec::new(),
            memory_guards: BTreeMap::new(),
        },
        records: Vec::new().into(),
        pure_definitions: Vec::new(),
    };
    let shared = SharedState::empty(Symtab::new());
    struct NoModel;
    impl Executor for NoModel {
        type Input = super::super::classifier::Job;
        type Output = super::super::classifier::Outcome;
        fn submit(&mut self, _: Vec<Self::Input>) {
            panic!("候选耗尽后没有可判定的变异体")
        }
        fn drain(&mut self) -> Vec<Self::Output> {
            panic!("候选耗尽后没有可判定的变异体")
        }
    }
    let execute = || {
        let (samples, records, judged, timing) = run(
            &options,
            std::slice::from_ref(&sample),
            &directory,
            std::slice::from_ref(&path),
            &shared,
            &crate::isarch::target::RV64::default(),
            &mut NoModel,
            &mut LogFeedback::default(),
            1,
        );
        assert_eq!((samples.len(), records.len(), judged.len()), (0, 0, 0));
        timing
    };
    let timing = execute();
    assert_eq!(timing["stop_reason"], "candidates-exhausted");
    assert_eq!(timing["exhausted_requests"], 2);
    assert_eq!(timing["cancelled"], false);

    let mut control = isla_lib::executor::program_control::ProgramControl::install();
    control.set_timeout(Instant::now() - std::time::Duration::from_secs(2), std::time::Duration::from_secs(1));
    let timing = execute();
    assert_eq!(timing["stop_reason"], "program-timeout");
    assert_eq!(timing["stop_signal"], Value::Null);
    assert_eq!(timing["exhausted_requests"], 0);
    assert_eq!(timing["cancelled"], true);
    drop(control);

    let control = isla_lib::executor::program_control::ProgramControl::install();
    unsafe { libc::raise(libc::SIGINT) };
    let timing = execute();
    assert_eq!(timing["stop_reason"], "signal");
    assert_eq!(timing["stop_signal"], "SIGINT");
    assert_eq!(timing["exhausted_requests"], 0);
    assert_eq!(timing["cancelled"], true);
    drop(control);
    drop(signal_lock);
}
