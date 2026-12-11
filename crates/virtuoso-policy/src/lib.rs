mod helpers;
mod actions;
mod ops;
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Digest {
    pub w0: u64,
    pub w1: u64,
    pub w2: u64,
    pub w3: u64,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PolicyConfig {
    pub num_cores: u32,
    pub max_sessions: u32,
    pub max_workers_per_provider: u32,
    pub max_total_workers: u32,
    pub max_total_ram_mb: u64,
    pub max_state_bytes: u32,
    pub single_core_rate_cap: u64,
    pub per_core_rate_cap: u64,
    pub open_base_ms: u64,
    pub turn_base_ms: u64,
    pub load_bytes_per_ms: u64,
    pub quantum_fuel: u64,
    pub ipc_overhead_fuel: u64,
    pub max_turn_fuel: u64,
    pub max_infer_tokens: u64,
    pub max_allowed_endpoint_id: u32,
    pub max_allowed_model_id: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct WorkerEntry {
    pub provider_id: u64,
    pub digest: Digest,
    pub artifact_bytes: u64,
    pub max_ram_mb: u64,
    pub max_turn_fuel: u64,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SessionPhase {
    Starting,
    Ready,
    Running,
    Waiting,
    Holding,
    Closed,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TerminalKind {
    None,
    Reply,
    Done,
    Fault,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Session {
    pub session_id: u64,
    pub owner_conn: u64,
    pub provider_id: u64,
    pub worker_digest: Digest,
    pub assigned_core: u32,
    pub reserved_rate: u64,
    pub reserved_ram_mb: u64,
    pub token_budget: u64,
    pub phase: SessionPhase,
    pub init_done: bool,
    pub open_failed: bool,
    pub open_start_ms: u64,
    pub open_release_ms: u64,
    pub active_invocation: u64,
    pub active_job: u64,
    pub turn_start_ms: u64,
    pub segment_start_ms: u64,
    pub segment_fuel: u64,
    pub turn_fuel: u64,
    pub infer_wait_total_ms: u64,
    pub infer_start_ms: u64,
    pub turn_release_ms: u64,
    pub tokens_used: u64,
    pub pending_terminal: TerminalKind,
    pub pending_reply: Vec<u8>,
    pub state_buf: Vec<u8>,
}

#[derive(Clone, PartialEq, Eq)]
pub enum UntrustedAction {
    Yielded,
    GetState,
    PutState(Vec<u8>),
    Infer {
        endpoint_id: u32,
        model_id: u32,
        max_tokens: u64,
        prompt: Vec<u8>,
    },
    Reply(Vec<u8>),
    Done,
    Trap,
}

#[derive(Clone, PartialEq, Eq)]
pub enum PolicyEvent {
    DeployWorker {
        provider_id: u64,
        digest: Digest,
        artifact_bytes: u64,
        max_ram_mb: u64,
        max_turn_fuel: u64,
    },
    OpenSession {
        conn_id: u64,
        provider_id: u64,
        digest: Digest,
        requested_core: u32,
        requested_rate: u64,
        requested_ram_mb: u64,
        requested_tokens: u64,
        now_ms: u64,
    },
    ExecutorInitDone {
        session_id: u64,
        init_fuel: u64,
        ok: bool,
    },
    OpenReleaseTimer {
        session_id: u64,
        now_ms: u64,
    },
    ClientRequest {
        conn_id: u64,
        session_id: u64,
        now_ms: u64,
        payload: Vec<u8>,
    },
    ExecutorAction {
        session_id: u64,
        invocation_id: u64,
        now_ms: u64,
        fuel_used: u64,
        action: UntrustedAction,
    },
    InferComplete {
        session_id: u64,
        job_id: u64,
        now_ms: u64,
        tokens_consumed: u64,
        ok: bool,
        response: Vec<u8>,
    },
    TurnReleaseTimer {
        session_id: u64,
        now_ms: u64,
    },
    CloseSession {
        conn_id: u64,
        session_id: u64,
    },
    ForceCloseSession {
        session_id: u64,
    },
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RejectReason {
    InvalidConfig,
    InvalidInput,
    AlreadyExists,
    QuotaExceeded,
    NotFound,
    CapacityFull,
    Unauthorized,
    InvalidPhase,
    StaleInvocation,
    StaleJob,
    NotReadyYet,
    SessionClosed,
    Overflow,
}

#[derive(Clone, PartialEq, Eq)]
pub enum PolicyEffect {
    Rejected(RejectReason),
    WorkerDeployed {
        provider_id: u64,
        digest: Digest,
    },
    SpawnExecutor {
        session_id: u64,
        assigned_core: u32,
        provider_id: u64,
        digest: Digest,
    },
    ScheduleOpenRelease {
        session_id: u64,
        release_ms: u64,
    },
    EmitOpenAck {
        conn_id: u64,
        session_id: u64,
    },
    EmitOpenFailed {
        conn_id: u64,
        session_id: u64,
    },
    EmitBusy {
        conn_id: u64,
        session_id: u64,
    },
    DispatchStep {
        session_id: u64,
        invocation_id: u64,
        deadline_ms: u64,
        payload: Vec<u8>,
    },
    DispatchNextQuantum {
        session_id: u64,
        invocation_id: u64,
        deadline_ms: u64,
    },
    DeliverState {
        session_id: u64,
        invocation_id: u64,
        state: Vec<u8>,
    },
    DeliverStateOk {
        session_id: u64,
        invocation_id: u64,
    },
    DispatchInfer {
        session_id: u64,
        job_id: u64,
        endpoint_id: u32,
        model_id: u32,
        max_tokens: u64,
        prompt: Vec<u8>,
    },
    DeliverInferResult {
        session_id: u64,
        invocation_id: u64,
        ok: bool,
        response: Vec<u8>,
    },
    ScheduleTurnRelease {
        session_id: u64,
        release_ms: u64,
    },
    EmitReply {
        conn_id: u64,
        session_id: u64,
        payload: Vec<u8>,
    },
    EmitDone {
        conn_id: u64,
        session_id: u64,
    },
    EmitFaultAndClose {
        conn_id: u64,
        session_id: u64,
    },
    KillExecutor {
        session_id: u64,
    },
}

#[derive(Clone, PartialEq, Eq)]
pub struct PolicyState {
    pub cfg: PolicyConfig,
    pub workers: Vec<WorkerEntry>,
    pub sessions: Vec<Session>,
    pub next_session_id: u64,
    pub next_invocation_id: u64,
    pub next_job_id: u64,
}

impl PolicyState {
    pub fn new(cfg: PolicyConfig) -> Option<PolicyState> {
        if cfg.num_cores == 0
            || cfg.load_bytes_per_ms == 0
            || cfg.single_core_rate_cap > cfg.per_core_rate_cap
            || cfg.max_workers_per_provider > cfg.max_total_workers
        {
            return None;
        }
        Some(PolicyState {
            cfg,
            workers: Vec::new(),
            sessions: Vec::new(),
            next_session_id: 1,
            next_invocation_id: 1,
            next_job_id: 1,
        })
    }

    pub fn step(&mut self, event: PolicyEvent) -> PolicyEffect {
        ops::step(self, event)
    }
}
