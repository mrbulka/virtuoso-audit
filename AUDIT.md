# Virtuoso Independent Audit & Attestation Guide

This repository contains the complete open-source **Trusted Computing Base (TCB)** and client-side verifier for **Virtuoso** on IBM Cloud Intel TDX.

No proprietary agent source code is included here. Virtuoso's security model is designed so an independent auditor can verify **zero data retention, post-quantum end-to-end encryption, sandbox confinement, formal Lean 4 policy proofs, and 0ms timing side-channel isolation** without ever needing to read any closed-source agent running inside the enclave.

---

## 1. Auditing Surface Map

| Component | Path | Security Role |
|---|---|---|
| Verified Control Plane | `crates/virtuoso-policy/` | Pure Rust state machine governing isolation, wipe-on-close, capability confinement, token budgets, and Holding pacing |
| Formal Proofs (Lean 4) | `properties/`, `proofs/`, `scripts/verify_policy.sh` | 19 machine-checked Lean 4 theorems over Aeneas-extracted `virtuoso-policy` (`0 sorry`, standard Lean axioms only) |
| Warden Control Plane | `crates/virtuoso-warden/` | Core 0 server, Partitioned-EDF + Holding scheduler, log scrubber, and `attest` CLI |
| Zero-JIT Sandbox | `crates/virtuoso-exec-wasmi/` | Stage-2 `seccomp-bpf` default-deny filter, `PR_SET_TSC` disable, speculative mitigations, and zero-JIT `wasmi` interpreter |
| Post-Quantum E2E Transport | `crates/virtuoso-transport/` | 1-RTT Hybrid `X25519 + ML-KEM-768` (FIPS 203) + `HKDF-SHA256` + `ChaCha20-Poly1305` and encrypted `VWRK` worker envelopes |
| Admission Control | `crates/virtuoso-admission/` | Ed25519 provider deploy authentication and single-use, digest-pinned, quota-capped session vouchers |
| Attested LLM Gateway | `crates/virtuoso-gateways/` | Tinfoil enclave inference client with strict model allowlist and prompt bounds |
| Intel TDX Attestation | `crates/virtuoso-platform-tdx/` | ConfigFS TSM quote generation and Intel DCAP v4 verification via `dcap-qvl` |
| Browser Wasm Verifier | `crates/virtuoso-web/` | Zero-import `wasm32-unknown-unknown` module that runs DCAP quote verification and Hybrid PQ E2E locally inside the user's browser |
| Minimal Test Fixtures | `workers/{hello,stateful,thrash}-wasm/` | Tiny open-source echo, state-counter, and DRAM-thrash fixtures used solely for integration, escape-probe, and timing tests |

**Explicitly outside the TCB (untrusted / closed-source):**
- Commercial/proprietary agent `.wasm` binaries (sealed inside `VWRK` envelopes, executed with zero disk, zero network, zero clocks, and wiped on close).
- The web server serving the landing page and demo UI (never sees plaintext prompts, files, or replies; clients verify quotes and encrypt frames directly to `wss://warden.wyte.ai`).

---

## 2. Step 1: Independently Attest the Live Intel TDX Enclave (CLI)

You do not need to trust the demo website or any web server. Build `virtuoso-warden` from this open-source repository and verify the live IBM Cloud Intel TDX endpoint directly from your terminal:

```bash
nix develop --command cargo run --release -p virtuoso-warden -- attest --url wss://warden.wyte.ai
```

(Without Nix, any Rust 1.85+ toolchain works: `cargo run --release -p virtuoso-warden -- attest --url wss://warden.wyte.ai`.)

### What This Command Cryptographically Verifies
1. Connects to `wss://warden.wyte.ai` and requests `MSG_GET_QUOTE_S3` (`0x1A`).
2. Receives the Warden's ephemeral `x25519_pub` (32 bytes), `config_digest` (32 bytes), `mlkem768_ek` (1184 bytes, FIPS 203), and the raw hardware-signed **Intel TDX DCAP v4 quote**.
3. Computes the expected 64-byte hardware `REPORTDATA`:
   - `REPORTDATA[0..32]  = SHA256("virtuoso-pq-key-v1" || x25519_pub || mlkem768_ek)`
   - `REPORTDATA[32..64] = config_digest`
4. Fetches fresh Intel PCS/PCCS collateral and runs full `dcap-qvl` certificate-chain, TCB-level, and quote-signature verification locally.
5. Fails closed if `REPORTDATA` does not match the returned post-quantum keys and configuration digest, or if TDX hardware status is invalid.

### Example Live Verification Output
```text
status:        UpToDate
mr_td:         f1d08b33b369b9b38465f1136e73198248463cdc32626809558619af776ce65cb40447f7acbab65d017bd5d3a16c25fe
warden_pub:    ad07a6422974cff33ae52162e09ea03af2f338e38203f0e8e231d5f40694f17c
config_digest: 33825517f6afa62eb77e95a0d22ef911341b453564cc4aaf969d27cbdfdc3af8
```

---

## 3. Step 2: Verify the Live Browser Verifier Byte-for-Byte

Confirm that the WebAssembly verifier served to browsers at `https://virtuoso.wyte.ai/virtuoso_web.wasm` matches `crates/virtuoso-web/` in this repository and contains **zero Wasm imports** (no ambient network, DOM, or filesystem capabilities):

```bash
nix develop --command cargo build --release --manifest-path crates/virtuoso-web/Cargo.toml --target wasm32-unknown-unknown

sha256sum crates/virtuoso-web/target/wasm32-unknown-unknown/release/virtuoso_web.wasm
curl -fsS https://virtuoso.wyte.ai/virtuoso_web.wasm | sha256sum
```

Both SHA-256 digests should match identically. You can also verify zero Wasm imports (no section ID `2`):

```bash
python3 -c "
b = open('crates/virtuoso-web/target/wasm32-unknown-unknown/release/virtuoso_web.wasm', 'rb').read()
assert b[:4] == b'\x00asm'
i = 8; secs = []
while i < len(b):
    sid = b[i]; i += 1; sz = 0; sh = 0
    while True:
        byte = b[i]; i += 1; sz |= (byte & 0x7f) << sh
        if not (byte & 0x80): break
        sh += 7
    secs.append(sid); i += sz
print('import_section_present:', 2 in secs)
"
```

---

## 4. Step 3: Re-Verify All 19 Lean 4 Formal Proofs

Re-extract `crates/virtuoso-policy` through Charon and Aeneas, build all 19 Lean 4 proofs against frozen `properties/`, and audit `#print axioms` to confirm zero `sorry` and zero unapproved axioms:

```bash
bash scripts/verify_policy.sh
```

Expected final line:
```text
AXIOM_AUDIT=CLEAN (19 theorems)
```

---

## 5. Step 4: Run Unit, Sandbox Escape, Hybrid PQ, and Timing Tests

Build the three minimal non-proprietary test fixtures (`hello-wasm`, `stateful-wasm`, `thrash-wasm`) and run the test suite:

```bash
nix develop --command bash -c '
  cargo build --release --manifest-path workers/hello-wasm/Cargo.toml --target wasm32-unknown-unknown
  cargo build --release --manifest-path workers/stateful-wasm/Cargo.toml --target wasm32-unknown-unknown
  cargo build --release --manifest-path workers/thrash-wasm/Cargo.toml --target wasm32-unknown-unknown
  cargo build --workspace
  cargo test --lib --workspace
  cargo test --manifest-path crates/virtuoso-web/Cargo.toml
  cargo test -p virtuoso-warden --test stage3 --test stage5 -- --nocapture
'
```

On a Linux host with `minijail0` and cgroup v2 privileges (or an IBM Cloud Intel TDX CVM), you can also run the full kernel escape probe (`stage1`), runtime state-wipe verification (`stage2`), and DRAM-thrash `0ms` timing-delta test (`stage4`):

```bash
nix develop --command cargo test -p virtuoso-warden --test stage1 --test stage2 --test stage4 -- --nocapture
```

---

## 6. Attestation Scope & Production Measured Boot Note

- **Proven live today:** Genuine Intel TDX hardware (`UpToDate` TCB), IBM Cloud TDX boot measurements (`MRTD` / `RTMR0..2`), hardware-bound Hybrid `X25519 + ML-KEM-768` public keys and runtime `config_digest` inside `REPORTDATA`, byte-for-byte reproducible browser `virtuoso_web.wasm`, and machine-checked Lean 4 proofs over `virtuoso-policy`.
- **Production measured root (`RTMR3`):** To cryptographically bind the live OS rootfs and compiled `virtuoso-warden` / `virtuoso-exec-wasmi` binaries directly into `RTMR3` at boot, production deployments package the Nix-built static musl binaries into a read-only `dm-verity` / UKI image whose root hash is extended into `RTMR3` before starting the Warden, and clients pin the expected `MRTD` + `RTMR3` values in `virtuoso-warden attest`.
