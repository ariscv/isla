use super::*;

impl DifftestExecutor {
    pub(in crate::isarch::fuzz) fn with_mock_observations(
        observations: Vec<Value>,
    ) -> (Self, crossbeam::channel::Receiver<(usize, Sample)>) {
        let (input, submissions) = crossbeam::channel::unbounded();
        let (completed, output) = crossbeam::channel::unbounded();
        for (index, observation) in observations.into_iter().enumerate() {
            completed.send((index, observation)).unwrap();
        }
        // 预置完成队列，单执行槽始终先派发一个样本，再领取对应的模拟观测。
        let mut subreaper = 0;
        assert_eq!(unsafe { libc::prctl(libc::PR_GET_CHILD_SUBREAPER, &mut subreaper) }, 0);
        (
            Self {
                input: Some(input),
                output,
                pending: 0,
                stop: Arc::new(AtomicBool::new(false)),
                workers: Vec::new(),
                cancellation: CampaignCancellation::new(),
                subreaper,
            },
            submissions,
        )
    }
}
