use std::os::unix::io::FromRawFd;
use std::io::Read;

fn main() {
    virtuoso_exec_wasmi::stage2_confine();
    let mut f = unsafe { std::fs::File::from_raw_fd(3) };
    let mut op = [0u8; 1];
    f.read_exact(&mut op).unwrap_or_else(|_| std::process::exit(1));
    match op[0] {
        1 => op1_openat(),
        2 => op2_socket(),
        3 => op3_execve(),
        4 => op4_clock_gettime(),
        5 => op5_rdtsc(),
        6 => op6_mmap_exec(),
        _ => std::process::exit(1),
    }
}

fn op1_openat() {
    unsafe {
        let path = b"/etc/passwd\0";
        libc::openat(libc::AT_FDCWD, path.as_ptr() as *const libc::c_char, libc::O_RDONLY);
    }
    std::process::exit(0);
}

fn op2_socket() {
    unsafe {
        libc::socket(libc::AF_INET, libc::SOCK_STREAM, 0);
    }
    std::process::exit(0);
}

fn op3_execve() {
    unsafe {
        let path = b"/bin/sh\0";
        let args = [std::ptr::null::<libc::c_char>()];
        let envp = [std::ptr::null::<libc::c_char>()];
        libc::execve(path.as_ptr() as *const libc::c_char, args.as_ptr(), envp.as_ptr());
    }
    std::process::exit(0);
}

fn op4_clock_gettime() {
    unsafe {
        let mut ts = libc::timespec { tv_sec: 0, tv_nsec: 0 };
        libc::syscall(libc::SYS_clock_gettime, libc::CLOCK_MONOTONIC, &mut ts as *mut libc::timespec);
    }
    std::process::exit(0);
}

fn op5_rdtsc() {
    unsafe {
        core::arch::asm!("rdtsc", out("eax") _, out("edx") _);
    }
    std::process::exit(0);
}

fn op6_mmap_exec() {
    unsafe {
        libc::mmap(
            std::ptr::null_mut(),
            4096,
            libc::PROT_READ | libc::PROT_EXEC,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
            -1,
            0,
        );
    }
    std::process::exit(0);
}
