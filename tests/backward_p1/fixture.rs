#[path = "platform.rs"]
mod platform;
use isla::isarch::{
    fuzz::{backward::*, ClassIdentity, Directory},
    path_cache::ResidentCache,
    resident::{ClauseCoverage, ClausePositionCoverage, PathPositionSemantics, ResidentPath},
    target::RV64,
};
use isla_lib::{
    bitvector::{b64::B64, BV},
    executor::samples::{MemoryCell, Sample, SamplePath, Terminal},
    ir::{Name, SharedState, Symtab, Val},
    smt::{
        checkpoint,
        smtlib::{bits64, Exp, Ty},
        Config, Context, Event, SmtResult, Solver, Sym,
    },
    source_loc::SourceLoc,
    zencode,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;

pub const PC: u64 = 0x8000_1000;
pub const A: u64 = 0x8000_2000;
pub const P: u32 = 0x0100_8293;
pub const Q: u32 = 0x0202_8313;
pub const R: u32 = 0x0053_0393;
pub fn loc() -> SourceLoc {
    SourceLoc::unknown()
}

pub fn bits(n: u64) -> Value {
    json!({"bits": format!("{n:064b}")})
}

pub fn bv(n: u64) -> Val<B64> {
    Val::Bits(B64::new(n, 64))
}

pub fn cells(address: u64, values: &[Option<u8>]) -> Vec<MemoryCell> {
    values.iter().enumerate().map(|(i, &value)| MemoryCell { address: address + i as u64, bytes: 1, value }).collect()
}

pub fn memory(cells: &[MemoryCell]) -> Vec<(u64, u32, Option<u8>)> {
    cells.iter().map(|c| (c.address, c.bytes, c.value)).collect()
}

// 类号来自调用方的语料目录，不能从路径签名或父样本类号推断。
pub struct Dag {
    pub shared: SharedState<'static, B64>,
    pub context: Context,
    pub isa: platform::TestIsa,
    pub target: RV64<B64>,
    pub caches: Vec<ResidentCache<B64>>,
    pub directory: Directory,
    pub success: Name,
    pub exception: Name,
}

impl Dag {
    pub fn new() -> Self {
        isla_lib::smt::configure_tastic(isla_lib::smt::Tactic::Qfaufbv);
        let mut symbols = Symtab::new();
        let mut intern = |raw| symbols.intern(Box::leak(zencode::encode(raw).into_boxed_str()));
        let success = intern("Retire_Success");
        let exception = intern("Memory_Exception");
        for name in ["PC", "nextPC", "x1", "x5", "x6", "x7"] {
            intern(name);
        }
        Self {
            shared: SharedState::empty(symbols),
            context: Context::new(Config::for_model()),
            isa: platform::TestIsa::new(),
            target: RV64::default(),
            success,
            exception,
            caches: vec![],
            directory: Directory { classes: BTreeMap::new(), entries: BTreeMap::new() },
        }
    }

    pub fn query(&self) -> ChainQuery<'_, 'static, B64> {
        let merged = ResidentCache::merge(self.caches.clone(), &self.target);
        ChainQuery::new(merged, &self.shared, &self.target, &self.isa, &self.directory, "test")
    }

    pub fn register(&mut self, clause: &str, signature: u64, guard: &str, id: usize) {
        let key = ClassIdentity {
            scenario_config_id: "test".into(),
            clause_id: clause.into(),
            path_signature: signature,
            guard_vector: guard.into(),
        };
        self.directory.entries.insert(signature, key.clone());
        self.directory.classes.insert(key, (id, signature));
    }

    pub fn path(
        &self,
        clause: &str,
        signature: u64,
        word: u32,
        build: impl FnOnce(&mut Solver<B64>, &mut SamplePath<B64>),
    ) -> ResidentPath<B64> {
        let mut solver = Solver::new(&self.context);
        let pc = solver.declare_bitvector(64, loc());
        let next = solver.declare_bitvector(64, loc());
        let post = BTreeMap::from([("PC".into(), Val::Symbolic(pc)), ("nextPC".into(), Val::Symbolic(next))]);
        let mut pre = post.clone();
        pre.insert("$encoding".into(), Val::Bits(B64::new(word.into(), 32)));
        let mut path = SamplePath {
            terminal: Terminal::Normal,
            pre,
            post,
            result: Val::Ctor(self.success, Box::new(Val::Unit)),
            memory: vec![],
            memory_guards: BTreeMap::new(),
            register_write_guards: BTreeMap::new(),
        };
        build(&mut solver, &mut path);
        let point = checkpoint(&mut solver);
        // 先检验独立恢复的路径，不在被测入口里掩盖损坏的夹具。
        let mut restored = Solver::from_checkpoint(&self.context, point.clone());
        assert!(matches!(restored.check_sat(loc()), SmtResult::Sat));
        ResidentPath {
            coverage: ClauseCoverage::complete(1),
            clause_id: clause.into(),
            signature,
            checkpoint: point,
            path,
            records: Vec::new().into(),
            pure_definitions: vec![],
        }
    }

    pub fn add(&mut self, mut paths: Vec<ResidentPath<B64>>) {
        let clause = paths[0].clause_id.clone();
        let mut coverage = ClauseCoverage::complete(paths.len());
        coverage.position = PathPositionSemantics::Independent;
        let entry = paths[0]
            .path
            .pre
            .iter()
            .filter(|(name, _)| matches!(name.as_str(), "PC" | "nextPC"))
            .map(|(name, value)| (name.clone(), value.clone()))
            .collect();
        for path in &mut paths {
            assert_eq!(path.clause_id, clause);
            path.coverage = coverage;
        }
        let facts = paths
            .iter()
            .map(|p| {
                let mut solver = Solver::from_checkpoint(&self.context, p.checkpoint.clone());
                isla_lib::executor::samples::fast::FastFacts::analyze(&p.path, &mut solver, &p.records).unwrap().into()
            })
            .collect();
        self.caches.push(ResidentCache::from_clause(clause, ClausePositionCoverage { coverage, entry }, paths, facts));
    }

    pub fn anchor(&mut self) -> Sample {
        self.add(vec![self.path("Q", 201, Q, |_, path| preserve(path, "x5", 0x4000))]);
        let mut q = sample("Q", 201, Q);
        q.pre_registers.insert("x5".into(), bits(0x4000));
        q.post_registers.insert("x5".into(), bits(0x4000));
        q.checks.preserved_registers.insert("x5".into());
        q
    }

    pub fn producer(&self, signature: u64, value: u64) -> ResidentPath<B64> {
        self.path("P", signature, P, |solver, path| {
            // 同一编码下用互斥的输入区分各条路径，避免无条件的跨路径歧义。
            let src = solver.declare_bitvector(64, loc());
            solver.assert_eq(Exp::Var(src), bits64(signature, 64));
            path.pre.insert("x1".into(), Val::Symbolic(src));
            path.post.insert("x1".into(), Val::Symbolic(src));
            path.register_write_guards.insert("x1".into(), Exp::Bool(false));
            put(path, "x5", bv(value));
        })
    }
}

pub fn sample(clause: &str, signature: u64, word: u32) -> Sample {
    let mut symbols = Symtab::new();
    let success = symbols.intern("zRetire_Success");
    let ret_val = Val::<B64>::Ctor(success, Box::new(Val::Unit)).to_string(&SharedState::empty(symbols));
    let post_registers = BTreeMap::from([("PC".into(), bits(PC)), ("nextPC".into(), bits(PC + 4))]);
    let mut pre_registers = post_registers.clone();
    pre_registers.insert("$encoding".into(), json!({"bits":format!("{word:032b}")}));
    Sample {
        terminal: Terminal::Normal,
        schema_version: 1,
        sample_id: 1,
        mode: "fork".into(),
        path_signature: signature,
        clause_id: clause.into(),
        class_id: Some(9),
        truncated: false,
        pre_registers,
        post_registers,
        checks: Default::default(),
        isa_state: BTreeMap::new(),
        pre_memory: vec![],
        post_memory: vec![],
        pre_tags: BTreeMap::new(),
        post_tags: BTreeMap::new(),
        result: json!({"ctor":"Retire_Success","value":{"unit":true}}),
        ret_val,
        shadow: None,
    }
}

pub fn sym(path: &SamplePath<B64>, name: &str) -> Sym {
    let Val::Symbolic(s) = path.pre[name] else { panic!("需要符号入口") };
    s
}

pub fn put(path: &mut SamplePath<B64>, name: &str, value: Val<B64>) {
    path.post.insert(name.into(), value);
    path.register_write_guards.insert(name.into(), Exp::Bool(true));
}

pub fn preserve(path: &mut SamplePath<B64>, name: &str, value: u64) {
    path.pre.insert(name.into(), bv(value));
    path.post.insert(name.into(), bv(value));
    path.register_write_guards.insert(name.into(), Exp::Bool(false));
}

pub fn write(
    solver: &mut Solver<B64>,
    path: &mut SamplePath<B64>,
    addr: u64,
    bytes: u32,
    data: u64,
    tag: Option<Val<B64>>,
) {
    let value = solver.define_const(Exp::Bool(true), loc());
    path.memory.push(Event::WriteMem {
        value,
        write_kind: Val::Unit,
        address: bv(addr),
        data: Val::Bits(if bytes == 0 { B64::zero_width() } else { B64::new(data, bytes * 8) }),
        bytes,
        tag_value: tag,
        opts: Default::default(),
        region: "ram",
    });
}

pub fn read(
    solver: &mut Solver<B64>,
    path: &mut SamplePath<B64>,
    address: Val<B64>,
    bytes: u32,
    tag: Option<Sym>,
) -> Sym {
    let value = solver.declare_const(Ty::BitVec(bytes * 8), loc());
    path.memory.push(Event::ReadMem {
        value: Val::Symbolic(value),
        read_kind: Val::Unit,
        address,
        bytes,
        tag_value: tag.map(Val::Symbolic),
        opts: Default::default(),
        region: "ram",
    });
    value
}

pub fn sat(result: BackwardChainOutcome<ChainProof>) -> ChainProof {
    let BackwardChainOutcome::Sat(proof) = result else { panic!("倒接应返回 Sat") };
    proof
}

pub fn chain(id: u64) -> Sample {
    let mut input = sample("P", 101, P);
    input.sample_id = id;
    input.shadow = Some(isla_lib::executor::samples::ShadowSpec {
        topology: "chained_sequence".into(),
        chained_suffix: vec![Q.to_le_bytes().to_vec()],
        ..Default::default()
    });
    // 现有链式重放从主指令前态推进，后态保留主编码。
    input.post_registers.insert("$encoding".into(), input.pre_registers["$encoding"].clone());
    input.post_registers.insert("PC".into(), bits(PC + 4));
    input.post_registers.insert("nextPC".into(), bits(PC + 8));
    input
}
