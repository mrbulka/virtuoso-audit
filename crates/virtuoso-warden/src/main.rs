use std::sync::Arc;
use clap::{Parser, Subcommand};
use virtuoso_admission::keys::generate_ed25519_keypair;
use virtuoso_admission::voucher::{sign_voucher, VoucherBody};
use virtuoso_gateways::{InferenceGateway, MockGateway, TinfoilGateway};
use virtuoso_policy::PolicyConfig;
use virtuoso_transport::envelope::seal_envelope;

mod client;
mod policy_actor;
mod pool;
mod s3_client;
mod s3_handler;
mod sandbox;
mod scheduler;
mod server;
mod session_io;
mod validator;

#[derive(Parser)]
struct Cli {
    #[command(subcommand)]
    cmd: Cmd,
}

#[derive(Subcommand)]
enum Cmd {
    Serve {
        #[arg(long, default_value = "0.0.0.0:8443")]
        listen: String,
        #[arg(long)]
        executor: String,
        #[arg(long, default_value = "/usr/local/bin/minijail0")]
        minijail: String,
        #[arg(long, default_value = "/opt/virtuoso/empty")]
        empty_root: String,
        #[arg(long, default_value = "virtuoso-exec")]
        exec_user: String,
        #[arg(long)]
        dev_no_tdx: bool,
        #[arg(long)]
        require_e2e: bool,
        #[arg(long)]
        validate_on_deploy: bool,
        #[arg(long)]
        session_wide_mitigation: bool,
        #[arg(long)]
        scrub_logs: bool,
        #[arg(long)]
        strict_hardening: bool,
        #[arg(long, default_value_t = 0)]
        pool_size: usize,
        #[arg(long, default_value_t = 10)]
        time_quantum_secs: u64,
        #[arg(long, default_value_t = 4)]
        num_cores: u32,
        #[arg(long, default_value_t = 1_000_000_000)]
        single_core_rate_cap: u64,
        #[arg(long, default_value_t = 1_000_000_000)]
        per_core_rate_cap: u64,
        #[arg(long)]
        provider_key: Vec<String>,
        #[arg(long)]
        voucher_issuer_key: Vec<String>,
        #[arg(long, default_value_t = 16384)]
        max_prompt_bytes: usize,
        #[arg(long, default_value_t = 10)]
        open_base_ms: u64,
        #[arg(long, default_value_t = 20)]
        turn_base_ms: u64,
        #[arg(long, default_value_t = 65536)]
        max_state_bytes: u32,
        #[arg(long, default_value_t = 64)]
        max_workers_per_provider: u32,
        #[arg(long, default_value_t = 100_000_000)]
        max_turn_fuel: u64,
        #[arg(long, default_value_t = 1_000_000)]
        max_infer_tokens: u64,
    },
    Client {
        #[arg(long)]
        url: String,
        #[arg(long)]
        wasm: String,
        #[arg(long, default_value = "")]
        input: String,
        #[arg(long)]
        insecure: bool,
    },
    Attest {
        #[arg(long)]
        url: String,
        #[arg(long)]
        dev_mock: bool,
        #[arg(long)]
        expected_mrtd: Option<String>,
    },
    DeploySealed {
        #[arg(long)]
        url: String,
        #[arg(long)]
        dev_mock: bool,
        #[arg(long)]
        expected_mrtd: Option<String>,
        #[arg(long, default_value_t = 1)]
        provider_id: u64,
        #[arg(long)]
        provider_key_hex: String,
        #[arg(long)]
        wasm: String,
        #[arg(long, default_value_t = 128)]
        max_memory_mb: u32,
        #[arg(long, default_value_t = 100_000_000)]
        max_turn_fuel: u64,
    },
    RunSession {
        #[arg(long)]
        url: String,
        #[arg(long)]
        dev_mock: bool,
        #[arg(long)]
        expected_mrtd: Option<String>,
        #[arg(long, default_value_t = 1)]
        provider_id: u64,
        #[arg(long)]
        digest: String,
        #[arg(long)]
        voucher: String,
        #[arg(long, default_value_t = 1_000_000)]
        rate: u64,
        #[arg(long, default_value_t = 64)]
        ram_mb: u64,
        #[arg(long, default_value_t = 500)]
        infer_tokens: u64,
        #[arg(long, default_value = "")]
        input: String,
    },
    Keygen,
    SealWorker {
        #[arg(long)]
        wasm: String,
        #[arg(long)]
        key_hex: String,
        #[arg(long)]
        out: String,
        #[arg(long, default_value_t = 128)]
        max_memory_mb: u32,
        #[arg(long, default_value_t = 100_000_000)]
        max_turn_fuel: u64,
    },
    MintVoucher {
        #[arg(long)]
        issuer_key_hex: String,
        #[arg(long, default_value_t = 4000)]
        infer_tokens: u64,
        #[arg(long, default_value_t = 300)]
        max_session_secs: u32,
        #[arg(long, default_value_t = 600)]
        ttl_secs: u64,
        #[arg(long, default_value_t = 128)]
        max_ram_mb: u64,
        #[arg(long, default_value_t = 1_000_000)]
        fuel_rate: u64,
        #[arg(long)]
        allowed_digest_hex: Option<String>,
    },
}

fn parse_pubkey_hex(s: &str) -> [u8; 32] {
    hex::decode(s).expect("valid hex pubkey").try_into().expect("32-byte pubkey")
}

fn parse_provider_key(s: &str) -> (u64, [u8; 32]) {
    let (id_s, hex_s) = s.split_once(':').expect("provider-key format <id>:<hex>");
    (id_s.parse().expect("u64 provider id"), parse_pubkey_hex(hex_s))
}

#[tokio::main]
async fn main() {
    #[allow(deprecated)]
    let _ = rustls::crypto::ring::default_provider().install_default();
    let cli = Cli::parse();
    match cli.cmd {
        Cmd::Serve {
            listen, executor, minijail, empty_root, exec_user, dev_no_tdx,
            require_e2e, validate_on_deploy, session_wide_mitigation, scrub_logs, strict_hardening,
            pool_size, time_quantum_secs, num_cores, single_core_rate_cap, per_core_rate_cap,
            provider_key, voucher_issuer_key, max_prompt_bytes,
            open_base_ms, turn_base_ms, max_state_bytes, max_workers_per_provider,
            max_turn_fuel, max_infer_tokens,
        } => {
            if scrub_logs { s3_client::install_scrub_panic_hook(); }
            if strict_hardening {
                if let Err(e) = s3_client::check_strict_hardening(&minijail, dev_no_tdx) {
                    eprintln!("hardening check failed: {}", e);
                    std::process::exit(1);
                }
            }
            let provider_keys: Vec<(u64, [u8; 32])> = provider_key.iter().map(|s| parse_provider_key(s)).collect();
            let voucher_issuers: Vec<[u8; 32]> = voucher_issuer_key.iter().map(|s| parse_pubkey_hex(s)).collect();
            let policy = PolicyConfig {
                num_cores, max_sessions: 64, max_workers_per_provider, max_total_workers: 256,
                max_total_ram_mb: 65536, max_state_bytes, single_core_rate_cap, per_core_rate_cap,
                open_base_ms, turn_base_ms, load_bytes_per_ms: 1_000_000, quantum_fuel: 10_000_000,
                ipc_overhead_fuel: 1_000, max_turn_fuel, max_infer_tokens,
                max_allowed_endpoint_id: 1, max_allowed_model_id: 1,
            };
            let gateway: Arc<dyn InferenceGateway> = match std::env::var("TINFOIL_API_KEY").ok() {
                Some(api_key) if !api_key.is_empty() => Arc::new(TinfoilGateway::new(api_key, max_prompt_bytes)),
                _ => Arc::new(MockGateway::new()),
            };
            server::run(server::Config {
                listen, executor, minijail, empty_root, exec_user, dev_no_tdx,
                require_e2e, validate_on_deploy, session_wide_mitigation, pool_size,
                time_quantum_secs, provider_keys, voucher_issuers, policy,
            }, gateway).await;
        }
        Cmd::Client { url, wasm, input, insecure } => client::run(url, wasm, input, insecure).await,
        Cmd::Attest { url, dev_mock, expected_mrtd } => s3_client::run_attest(url, dev_mock, expected_mrtd).await,
        Cmd::DeploySealed { url, dev_mock, expected_mrtd, provider_id, provider_key_hex, wasm, max_memory_mb, max_turn_fuel } => {
            s3_client::run_deploy_sealed(url, dev_mock, expected_mrtd, provider_id, provider_key_hex, wasm, max_memory_mb, max_turn_fuel).await;
        }
        Cmd::RunSession { url, dev_mock, expected_mrtd, provider_id, digest, voucher, rate, ram_mb, infer_tokens, input } => {
            s3_client::run_session(url, dev_mock, expected_mrtd, provider_id, digest, voucher, rate, ram_mb, infer_tokens, input).await;
        }
        Cmd::Keygen => {
            let (pkcs8, pubkey) = generate_ed25519_keypair();
            println!("pubkey: {}", hex::encode(pubkey));
            println!("pkcs8:  {}", hex::encode(&pkcs8));
        }
        Cmd::SealWorker { wasm, key_hex, out, max_memory_mb, max_turn_fuel } => {
            let wasm_bytes = std::fs::read(&wasm).expect("read wasm");
            let key: [u8; 32] = hex::decode(&key_hex).expect("decode key").try_into().expect("32-byte key");
            let mut nonce = [0u8; 12];
            ring::rand::SecureRandom::fill(&ring::rand::SystemRandom::new(), &mut nonce).unwrap();
            let envelope = seal_envelope(&key, nonce, max_memory_mb, max_turn_fuel, &wasm_bytes);
            std::fs::write(&out, &envelope).expect("write envelope");
            println!("envelope: {} bytes", envelope.len());
            println!("digest:   {}", hex::encode(virtuoso_transport::envelope::envelope_digest(&envelope)));
        }
        Cmd::MintVoucher { issuer_key_hex, infer_tokens, max_session_secs, ttl_secs, max_ram_mb, fuel_rate, allowed_digest_hex } => {
            let pkcs8 = hex::decode(&issuer_key_hex).expect("decode issuer key");
            let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs();
            let mut nonce = [0u8; 16];
            ring::rand::SecureRandom::fill(&ring::rand::SystemRandom::new(), &mut nonce).unwrap();
            let allowed_digest = allowed_digest_hex.as_deref().map(parse_pubkey_hex).unwrap_or([0u8; 32]);
            let sv = sign_voucher(&pkcs8, &VoucherBody {
                version: 1, tier: 0, max_ram_mb, fuel_rate, infer_tokens, max_session_secs,
                expires_at: now + ttl_secs, allowed_digest, nonce,
            });
            println!("voucher: {}", hex::encode(sv.encode()));
        }
    }
}
