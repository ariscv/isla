//! 离线导出已校验的路径缓存，保留检查点和主迹的对应关系。
use super::*;
use isla_lib::{
    bitvector::{b129::B129, b64::B64},
    smt::{smtlib::Def, Event},
};
use std::io::BufWriter;

pub fn export_cache(cache: &Path, output: &Path, encoding: Encoding, crosscheck: bool) {
    let stages = Stages::new(None, Instant::now());
    let raw = read_manifest(cache);
    match raw.1["bit_width"].as_u64().expect("缓存缺少位宽") {
        64 => export::<B64>(cache, output, encoding, crosscheck, raw, &stages),
        129 => export::<B129>(cache, output, encoding, crosscheck, raw, &stages),
        width => panic!("DAG 导出不支持缓存位宽 {width}"),
    }
}

fn export<B: BV>(
    cache: &Path,
    output: &Path,
    encoding: Encoding,
    crosscheck: bool,
    raw: (Instant, Value),
    stages: &Stages,
) {
    let uncertified = raw.1["certification"] == "uncertified";
    let mut loaded = load_inner::<B>(cache, encoding, crosscheck, None, stages, true, raw);
    loaded.validate_coverage_versions();
    let shared = loaded.manifest.names.restore::<B>();
    fs::create_dir(output).expect("DAG 输出必须是可创建的新目录");
    let started = Instant::now();
    for path in &loaded.paths {
        let trace = path.checkpoint.trace().as_ref();
        let signature = path.signature;
        let mut dag = path.path.export_dag_trace(
            trace,
            uncertified || loaded.manifest.errors.uncertified,
            &shared,
            &path.records,
            signature,
        );
        // 使用缓存内稳定坐标，避免进程内记录编号影响导出。
        for guard in dag["guards"].as_array_mut().unwrap() {
            guard["record_id"] = guard["coordinate"].clone();
        }
        let create =
            |prefix, ext| BufWriter::new(File::create(output.join(format!("{prefix}-{signature}.{ext}"))).unwrap());

        let mut smt = create("trace", "smt2");
        for row in dag["definitions"].as_array().unwrap() {
            writeln!(smt, "{}", row["smtlib"].as_str().unwrap()).unwrap();
        }
        smt.flush().unwrap();

        let mut table = create("events", "tsv");
        writeln!(table, "trace_index\tkind\tsource").unwrap();
        if let Some(trace) = trace {
            for (index, event) in trace.to_vec().into_iter().rev().enumerate() {
                let (kind, location) = event_site(event);
                let location = location.map_or(String::new(), |loc| {
                    loc.location_string(shared.symtab.files())
                        .replace('\\', "\\\\")
                        .replace('\t', "\\t")
                        .replace('\n', "\\n")
                        .replace('\r', "\\r")
                });
                writeln!(table, "{index}\t{kind}\t{location}").unwrap();
            }
        }
        table.flush().unwrap();

        let mut start = 0;
        let segments = trace
            .into_iter()
            .flat_map(|trace| trace.segment_event_counts())
            .enumerate()
            .map(|(index, count)| {
                let row = json!({"index":index,"parent":index.checked_sub(1),"event_start":start,"event_count":count});
                start += count;
                row
            })
            .collect::<Vec<_>>();
        let mut segment_file = create("segments", "json");
        serde_json::to_writer(&mut segment_file, &json!({"schema_version":1,"segments":segments})).unwrap();
        writeln!(segment_file).unwrap();
        segment_file.flush().unwrap();

        let mut file = create("dag", "json");
        serde_json::to_writer(&mut file, &dag).unwrap();
        writeln!(file).unwrap();
        file.flush().unwrap();
    }
    stages.record("dag_export", started.elapsed().as_secs_f64(), json!({"paths":loaded.paths.len()}));
}

fn event_site<B>(event: &Event<B>) -> (&'static str, Option<isla_lib::source_loc::SourceLoc>) {
    match event {
        Event::Guarded(..) => unreachable!("缓存导出只处理求解器主迹"),
        Event::Smt(def, _, loc) => (
            match def {
                Def::DeclareConst(..) => "declare_const",
                Def::DeclareFun(..) => "declare_fun",
                Def::DefineConst(..) => "define_const",
                Def::Assert(..) => "assert",
                Def::DefineEnum(..) => "define_enum",
            },
            Some(*loc),
        ),
        Event::Fork(.., loc) => ("fork", Some(*loc)),
        Event::Merge(.., loc) => ("merge", Some(*loc)),
        Event::Function { call: true, .. } => ("call", None),
        Event::Function { call: false, .. } => ("return", None),
        Event::Abstract { .. } => ("abstract", None),
        Event::ReadReg(..) => ("read_reg", None),
        Event::WriteReg(..) => ("write_reg", None),
        Event::ScenarioJoinProbe { .. } => ("scenario_join_probe", None),
        Event::AssumeReg(..) => ("assume_reg", None),
        Event::ReadMem { .. } => ("read_mem", None),
        Event::WriteMem { .. } => ("write_mem", None),
        Event::MarkReg { .. } => ("mark_reg", None),
        Event::AddressAnnounce { .. } => ("address_announce", None),
        Event::Branch { .. } => ("branch", None),
        Event::Cycle => ("cycle", None),
        Event::Instr(..) => ("instr", None),
        Event::Assume(..) => ("assume", None),
        Event::AssumeFun { .. } => ("assume_fun", None),
        Event::UseFunAssumption { .. } => ("use_fun_assumption", None),
    }
}
