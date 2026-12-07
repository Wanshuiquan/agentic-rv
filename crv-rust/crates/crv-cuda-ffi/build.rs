use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn run_checked(cmd: &mut Command, label: &str) {
    let out = cmd
        .output()
        .unwrap_or_else(|e| panic!("failed to spawn {label}: {e}"));
    if !out.status.success() {
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        panic!(
            "{label} failed with status {}\n--- stdout ---\n{stdout}\n--- stderr ---\n{stderr}",
            out.status
        );
    }
}

fn find_nvcc() -> Option<PathBuf> {
    if let Ok(explicit) = env::var("NVCC") {
        let trimmed = explicit.trim();
        if !trimmed.is_empty() {
            let p = PathBuf::from(trimmed);
            if Command::new(&p)
                .arg("--version")
                .output()
                .is_ok_and(|o| o.status.success())
            {
                return Some(p);
            }
            panic!("NVCC environment variable set to `{trimmed}`, but it failed `--version`");
        }
    }

    if Command::new("nvcc")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        return Some(PathBuf::from("nvcc"));
    }

    let mut candidates = Vec::new();
    for var in ["CUDA_HOME", "CUDA_PATH"] {
        if let Ok(dir) = env::var(var) {
            let trimmed = dir.trim();
            if !trimmed.is_empty() {
                candidates.push(PathBuf::from(trimmed).join("bin/nvcc"));
            }
        }
    }
    candidates.push(PathBuf::from("/usr/local/cuda/bin/nvcc"));
    candidates.push(PathBuf::from("/opt/cuda/bin/nvcc"));

    for p in candidates {
        if p.is_file()
            && Command::new(&p)
                .arg("--version")
                .output()
                .is_ok_and(|o| o.status.success())
        {
            return Some(p);
        }
    }
    None
}

fn find_cxx() -> PathBuf {
    if let Ok(cxx) = env::var("CXX") {
        let trimmed = cxx.trim();
        if !trimmed.is_empty() {
            return PathBuf::from(trimmed);
        }
    }
    for cand in ["c++", "g++", "clang++"] {
        if Command::new(cand)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            return PathBuf::from(cand);
        }
    }
    panic!("no C++17 host compiler (`CXX`, `c++`, `g++`, `clang++`) found");
}

fn archive_object(ar_bin: &str, lib_path: &Path, obj_path: &Path) {
    if lib_path.exists() {
        let _ = fs::remove_file(lib_path);
    }
    let mut cmd = Command::new(ar_bin);
    cmd.arg("crs").arg(lib_path).arg(obj_path);
    run_checked(&mut cmd, "ar crs");
}

fn detect_gpu_compute_cap() -> Option<String> {
    let out = Command::new("nvidia-smi")
        .args(["--query-gpu=compute_cap", "--format=csv,noheader"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let text = String::from_utf8_lossy(&out.stdout);
    let first = text.lines().map(str::trim).find(|l| !l.is_empty())?;
    let digits: String = first.chars().filter(|c| c.is_ascii_digit()).collect();
    if digits.len() >= 2 {
        Some(digits)
    } else {
        None
    }
}

fn push_nvcc_arch_flags(cmd: &mut Command) {
    if let Ok(raw) = env::var("CRV_CUDA_ARCH") {
        let trimmed = raw.trim();
        if !trimmed.is_empty() {
            if trimmed.starts_with("sm_") || trimmed.starts_with("compute_") {
                cmd.arg(format!("-arch={trimmed}"));
                return;
            }
            let digits: String = trimmed.chars().filter(|c| c.is_ascii_digit()).collect();
            if digits.len() >= 2 {
                cmd.arg(format!("-gencode=arch=compute_{digits},code=sm_{digits}"));
                cmd.arg(format!(
                    "-gencode=arch=compute_{digits},code=compute_{digits}"
                ));
                return;
            }
            cmd.arg(format!("-arch={trimmed}"));
            return;
        }
    }

    if let Some(digits) = detect_gpu_compute_cap() {
        cmd.arg(format!("-gencode=arch=compute_{digits},code=sm_{digits}"));
        cmd.arg(format!(
            "-gencode=arch=compute_{digits},code=compute_{digits}"
        ));
    } else {
        cmd.args([
            "-gencode=arch=compute_75,code=sm_75",
            "-gencode=arch=compute_80,code=sm_80",
            "-gencode=arch=compute_89,code=sm_89",
            "-gencode=arch=compute_75,code=compute_75",
        ]);
    }
}

fn emit_cuda_lib_search_paths(nvcc: &Path) {
    let mut dirs = Vec::new();
    if let Ok(explicit) = env::var("CUDA_LIB_PATH") {
        for part in env::split_paths(&explicit) {
            dirs.push(part);
        }
    }
    for var in ["CUDA_HOME", "CUDA_PATH"] {
        if let Ok(root) = env::var(var) {
            let p = PathBuf::from(root);
            dirs.push(p.join("lib64"));
            dirs.push(p.join("targets/x86_64-linux/lib"));
        }
    }
    if let Ok(resolved) = fs::canonicalize(nvcc)
        && let Some(bin_dir) = resolved.parent()
        && let Some(cuda_root) = bin_dir.parent()
    {
        dirs.push(cuda_root.join("lib64"));
        dirs.push(cuda_root.join("targets/x86_64-linux/lib"));
    }
    dirs.push(PathBuf::from("/usr/local/cuda/lib64"));
    dirs.push(PathBuf::from("/usr/local/cuda/targets/x86_64-linux/lib"));
    dirs.push(PathBuf::from("/opt/cuda/lib64"));

    let mut emitted = Vec::new();
    for d in dirs {
        if d.is_dir() && !emitted.contains(&d) {
            println!("cargo:rustc-link-search=native={}", d.display());
            emitted.push(d);
        }
    }
}

fn main() {
    println!("cargo::rustc-check-cfg=cfg(crv_nvcc_linked)");

    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR"));
    let cuda_dir = manifest_dir.join("../crv-cuda/cuda");
    let abi_h = cuda_dir.join("crv_cuda_abi.h");
    let kernel_cu = cuda_dir.join("crv_kernels.cu");

    println!("cargo:rerun-if-changed={}", abi_h.display());
    println!("cargo:rerun-if-changed={}", kernel_cu.display());
    for var in [
        "NVCC",
        "CUDA_HOME",
        "CUDA_PATH",
        "CUDA_LIB_PATH",
        "CRV_CUDA_ARCH",
        "CRV_REQUIRE_NVCC",
        "CXX",
        "AR",
    ] {
        println!("cargo:rerun-if-env-changed={var}");
    }

    let ar_bin = env::var("AR").unwrap_or_else(|_| "ar".to_string());
    let obj_path = out_dir.join("crv_kernels.o");
    let lib_path = out_dir.join("libcrv_cuda_kernels.a");

    if let Some(nvcc) = find_nvcc() {
        let mut cmd = Command::new(&nvcc);
        cmd.arg("-std=c++17")
            .arg("-O3")
            .arg("-I")
            .arg(&cuda_dir)
            .arg("-Xcompiler")
            .arg("-fPIC");
        push_nvcc_arch_flags(&mut cmd);
        cmd.arg("-c").arg(&kernel_cu).arg("-o").arg(&obj_path);
        run_checked(&mut cmd, "nvcc crv_kernels.cu");

        archive_object(&ar_bin, &lib_path, &obj_path);
        emit_cuda_lib_search_paths(&nvcc);
        println!("cargo:rustc-link-search=native={}", out_dir.display());
        println!("cargo:rustc-link-lib=static=crv_cuda_kernels");
        println!("cargo:rustc-link-lib=dylib=cudart");
        println!("cargo:rustc-link-lib=dylib=stdc++");
        println!("cargo:rustc-cfg=crv_nvcc_linked");
    } else {
        if env::var("CRV_REQUIRE_NVCC").as_deref() == Ok("1") {
            panic!("CRV_REQUIRE_NVCC=1 is set, but no working `nvcc` compiler was found");
        }
        let cxx = find_cxx();
        let mut cmd = Command::new(&cxx);
        cmd.args(["-std=c++17", "-O2", "-fPIC", "-Wall", "-I"])
            .arg(&cuda_dir)
            .args(["-x", "c++", "-c"])
            .arg(&kernel_cu)
            .arg("-o")
            .arg(&obj_path);
        run_checked(&mut cmd, "host c++ stub crv_kernels.cu");

        archive_object(&ar_bin, &lib_path, &obj_path);
        println!("cargo:rustc-link-search=native={}", out_dir.display());
        println!("cargo:rustc-link-lib=static=crv_cuda_kernels");
        println!("cargo:rustc-link-lib=dylib=stdc++");
    }
}
