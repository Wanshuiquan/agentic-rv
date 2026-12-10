#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

#[allow(dead_code)]
#[path = "src/source_hash.rs"]
mod source_hash;

fn git_stdout(cwd: &Path, args: &[&str]) -> Option<String> {
    let out = Command::new("git")
        .args(args)
        .current_dir(cwd)
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let s = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if s.is_empty() { None } else { Some(s) }
}

fn git_dirty_status(cwd: &Path) -> &'static str {
    match Command::new("git")
        .args(["status", "--porcelain"])
        .current_dir(cwd)
        .output()
    {
        Ok(out) if out.status.success() => {
            if String::from_utf8_lossy(&out.stdout).trim().is_empty() {
                "false"
            } else {
                "true"
            }
        }
        _ => "unknown",
    }
}

fn normalize_dirty_env(raw: &str) -> &'static str {
    let trimmed = raw.trim();
    if trimmed.eq_ignore_ascii_case("true")
        || trimmed == "1"
        || trimmed.eq_ignore_ascii_case("yes")
        || trimmed.eq_ignore_ascii_case("dirty")
    {
        "true"
    } else if trimmed.eq_ignore_ascii_case("false")
        || trimmed == "0"
        || trimmed.eq_ignore_ascii_case("no")
        || trimmed.eq_ignore_ascii_case("clean")
    {
        "false"
    } else {
        "unknown"
    }
}

fn resolve_rel_path(base: &Path, raw: &str) -> PathBuf {
    let p = Path::new(raw);
    if p.is_absolute() {
        p.to_path_buf()
    } else {
        base.join(p)
    }
}

fn emit_existing(seen: &mut BTreeSet<PathBuf>, p: &Path) {
    if p.exists() && seen.insert(p.to_path_buf()) {
        println!("cargo:rerun-if-changed={}", p.display());
    }
}

fn watch_ref_or_nearest_ancestor(seen: &mut BTreeSet<PathBuf>, common_dir: &Path, ref_rel: &str) {
    let ref_path = common_dir.join(ref_rel);
    if ref_path.is_file() {
        emit_existing(seen, &ref_path);
        return;
    }
    for anc in ref_path.ancestors() {
        if !anc.starts_with(common_dir) {
            break;
        }
        if anc.exists() {
            emit_existing(seen, anc);
            break;
        }
    }
}

fn main() {
    println!("cargo:rerun-if-env-changed=CRV_GIT_COMMIT");
    println!("cargo:rerun-if-env-changed=CRV_GIT_DIRTY");

    let manifest_dir = std::env::var_os("CARGO_MANIFEST_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("."));
    let repo_root = source_hash::discover_repo_root(&manifest_dir);
    let git_cwd = repo_root.as_deref().unwrap_or(&manifest_dir);

    let mut watched = BTreeSet::new();
    if let Some(git_dir_raw) = git_stdout(git_cwd, &["rev-parse", "--git-dir"]) {
        let git_dir = resolve_rel_path(git_cwd, &git_dir_raw);
        let common_dir = git_stdout(git_cwd, &["rev-parse", "--git-common-dir"])
            .map(|s| resolve_rel_path(git_cwd, &s))
            .unwrap_or_else(|| git_dir.clone());

        let head_path = git_dir.join("HEAD");
        if head_path.is_file() {
            emit_existing(&mut watched, &head_path);
            if let Ok(head_txt) = std::fs::read_to_string(&head_path) {
                if let Some(ref_rel) = head_txt.trim().strip_prefix("ref: ") {
                    let ref_rel = ref_rel.trim();
                    watch_ref_or_nearest_ancestor(&mut watched, &common_dir, ref_rel);
                    if git_dir != common_dir {
                        let worktree_ref = git_dir.join(ref_rel);
                        if worktree_ref.is_file() {
                            emit_existing(&mut watched, &worktree_ref);
                        }
                    }
                }
            }
        }
        emit_existing(&mut watched, &git_dir.join("index"));
        emit_existing(&mut watched, &git_dir.join("logs/HEAD"));
        emit_existing(&mut watched, &common_dir.join("packed-refs"));
    }

    if let Some(ref root) = repo_root {
        let (tree_sha, tree_count, tree_paths) =
            source_hash::compute_source_tree_sha256_with_paths(root);
        println!("cargo:rustc-env=CRV_BUILD_SOURCE_TREE_SHA256={tree_sha}");
        println!("cargo:rustc-env=CRV_BUILD_SOURCE_FILE_COUNT={tree_count}");
        emit_existing(&mut watched, &root.join("crv-rust/crates"));
        emit_existing(&mut watched, &root.join("benchmarks"));
        emit_existing(&mut watched, &root.join("crv-rust/Cargo.toml"));
        for p in &tree_paths {
            emit_existing(&mut watched, p);
        }

        let lock_path = root.join("crv-rust/Cargo.lock");
        emit_existing(&mut watched, &lock_path);
        let lock_sha = std::fs::read(&lock_path)
            .map(|bytes| source_hash::sha256_hex(&bytes))
            .unwrap_or_else(|_| "unavailable".to_string());
        println!("cargo:rustc-env=CRV_BUILD_CARGO_LOCK_SHA256={lock_sha}");
    } else {
        println!("cargo:rustc-env=CRV_BUILD_CARGO_LOCK_SHA256=unavailable");
    }

    let build_profile = std::env::var("PROFILE").unwrap_or_else(|_| "unknown".to_string());
    let build_target = std::env::var("TARGET").unwrap_or_else(|_| "unknown".to_string());
    println!("cargo:rustc-env=CRV_BUILD_PROFILE={build_profile}");
    println!("cargo:rustc-env=CRV_BUILD_TARGET={build_target}");

    let env_commit = std::env::var("CRV_GIT_COMMIT")
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    let commit = env_commit
        .or_else(|| git_stdout(git_cwd, &["rev-parse", "HEAD"]))
        .or_else(|| repo_root.as_deref().and_then(source_hash::resolve_git_commit_from_fs));
    if let Some(sha) = commit {
        println!("cargo:rustc-env=CRV_BUILD_GIT_COMMIT={sha}");
    }

    let env_dirty = std::env::var("CRV_GIT_DIRTY")
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    let dirty = env_dirty
        .as_deref()
        .map(normalize_dirty_env)
        .unwrap_or_else(|| git_dirty_status(git_cwd));
    println!("cargo:rustc-env=CRV_BUILD_GIT_DIRTY={dirty}");
}
