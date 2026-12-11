# Virtuoso Open-Source Auditing Surface (TCB)

This repository publishes the complete **auditable Trusted Computing Base (TCB)** and client-side verifier for **Virtuoso** on IBM Cloud Intel TDX:

- **Formally Verified Control Plane:** `crates/virtuoso-policy/` + `properties/` + `proofs/` (19 Lean 4 theorems, zero `sorry`)
- **Hardened Warden & Zero-JIT Wasm Sandbox:** `crates/virtuoso-warden/`, `crates/virtuoso-exec-wasmi/`
- **Hybrid Post-Quantum E2E (`X25519 + ML-KEM-768`, FIPS 203):** `crates/virtuoso-transport/`, `crates/virtuoso-web/`
- **Intel TDX DCAP v4 Attestation & Vouchers:** `crates/virtuoso-platform-tdx/`, `crates/virtuoso-admission/`, `crates/virtuoso-gateways/`

Proprietary/closed-source agent `.wasm` workers and the untrusted web frontend are intentionally excluded.

See **[AUDIT.md](./AUDIT.md)** for step-by-step instructions to independently attest the live IBM Cloud Intel TDX enclave (`wss://warden.wyte.ai`), verify the browser Wasm hash byte-for-byte, and re-run all 19 Lean 4 proofs and sandbox tests.
