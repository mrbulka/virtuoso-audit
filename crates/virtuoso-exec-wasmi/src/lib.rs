pub const FD_READ: i32 = 3;
pub const FD_WRITE: i32 = 4;

pub fn stage2_confine() {
    const PR_SET_SPECULATION_CTRL: libc::c_int = 53;
    const PR_SPEC_STORE_BYPASS: libc::c_ulong = 0;
    const PR_SPEC_INDIRECT_BRANCH: libc::c_ulong = 1;
    const PR_SPEC_L1D_FLUSH: libc::c_ulong = 2;
    const PR_SPEC_FORCE_DISABLE: libc::c_ulong = 8;

    unsafe {
        if libc::prctl(libc::PR_SET_TSC, libc::PR_TSC_SIGSEGV as libc::c_ulong, 0, 0, 0) != 0 {
            std::process::exit(2);
        }
        if libc::prctl(PR_SET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, PR_SPEC_FORCE_DISABLE, 0, 0) != 0 {
            std::process::exit(2);
        }
        if libc::prctl(PR_SET_SPECULATION_CTRL, PR_SPEC_INDIRECT_BRANCH, PR_SPEC_FORCE_DISABLE, 0, 0) != 0 {
            std::process::exit(2);
        }
        let _ = libc::prctl(PR_SET_SPECULATION_CTRL, PR_SPEC_L1D_FLUSH, 2 as libc::c_ulong, 0, 0);
    }

    install_seccomp();
}

fn install_seccomp() {
    use seccompiler::{
        BpfProgram, SeccompAction, SeccompCmpArgLen, SeccompCmpOp, SeccompCondition,
        SeccompFilter, SeccompRule,
    };
    use std::collections::BTreeMap;

    let mut rules: BTreeMap<i64, Vec<SeccompRule>> = BTreeMap::new();

    for nr in [
        libc::SYS_exit_group,
        libc::SYS_exit,
        libc::SYS_brk,
        libc::SYS_munmap,
        libc::SYS_mremap,
        libc::SYS_madvise,
        libc::SYS_sigaltstack,
        libc::SYS_rt_sigaction,
        libc::SYS_rt_sigprocmask,
        libc::SYS_rt_sigreturn,
        libc::SYS_futex,
        libc::SYS_getrandom,
    ] {
        rules.insert(nr, vec![]);
    }

    let eq_u32 = |arg: u8, val: u64| {
        SeccompCondition::new(arg, SeccompCmpArgLen::Dword, SeccompCmpOp::Eq, val).unwrap()
    };

    rules.insert(
        libc::SYS_read,
        vec![SeccompRule::new(vec![eq_u32(0, FD_READ as u64)]).unwrap()],
    );
    rules.insert(
        libc::SYS_write,
        vec![SeccompRule::new(vec![eq_u32(0, FD_WRITE as u64)]).unwrap()],
    );
    rules.insert(
        libc::SYS_close,
        vec![
            SeccompRule::new(vec![eq_u32(0, FD_READ as u64)]).unwrap(),
            SeccompRule::new(vec![eq_u32(0, FD_WRITE as u64)]).unwrap(),
        ],
    );

    let prot_exec = libc::PROT_EXEC as u64;
    let map_anon = libc::MAP_ANONYMOUS as u64;
    rules.insert(
        libc::SYS_mmap,
        vec![SeccompRule::new(vec![
            SeccompCondition::new(2, SeccompCmpArgLen::Dword, SeccompCmpOp::MaskedEq(prot_exec), 0).unwrap(),
            SeccompCondition::new(3, SeccompCmpArgLen::Dword, SeccompCmpOp::MaskedEq(map_anon), map_anon).unwrap(),
        ]).unwrap()],
    );
    rules.insert(
        libc::SYS_mprotect,
        vec![SeccompRule::new(vec![
            SeccompCondition::new(2, SeccompCmpArgLen::Dword, SeccompCmpOp::MaskedEq(prot_exec), 0).unwrap(),
        ]).unwrap()],
    );

    let filter = SeccompFilter::new(
        rules,
        SeccompAction::KillProcess,
        SeccompAction::Allow,
        std::env::consts::ARCH.try_into().unwrap(),
    ).unwrap();
    let prog: BpfProgram = filter.try_into().unwrap();
    seccompiler::apply_filter(&prog).unwrap();
}
