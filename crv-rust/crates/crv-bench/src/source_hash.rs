use std::fs;
use std::path::{Component, Path, PathBuf};

/// Minimal pure Safe-Rust FIPS 180-4 SHA-256 implementation (zero external crate dependencies).
pub struct Sha256 {
    state: [u32; 8],
    bit_len: u64,
    buf: [u8; 64],
    buf_len: usize,
}

impl Default for Sha256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha256 {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];

    pub fn new() -> Self {
        Self {
            state: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c,
                0x1f83d9ab, 0x5be0cd19,
            ],
            bit_len: 0,
            buf: [0u8; 64],
            buf_len: 0,
        }
    }

    fn compress(state: &mut [u32; 8], block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            let j = i * 4;
            w[i] = u32::from_be_bytes([block[j], block[j + 1], block[j + 2], block[j + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(Self::K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        let delta = [a, b, c, d, e, f, g, h];
        for (dst, add) in state.iter_mut().zip(delta.iter()) {
            *dst = dst.wrapping_add(*add);
        }
    }

    pub fn update(&mut self, mut data: &[u8]) {
        self.bit_len = self.bit_len.wrapping_add((data.len() as u64) * 8);
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                let block = self.buf;
                Self::compress(&mut self.state, &block);
                self.buf_len = 0;
            }
        }
        while data.len() >= 64 {
            let mut block = [0u8; 64];
            block.copy_from_slice(&data[..64]);
            Self::compress(&mut self.state, &block);
            data = &data[64..];
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    pub fn finalize(mut self) -> [u8; 32] {
        let total_bits = self.bit_len;
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 56 {
            for b in &mut self.buf[self.buf_len..64] {
                *b = 0;
            }
            let block = self.buf;
            Self::compress(&mut self.state, &block);
            self.buf_len = 0;
        }
        for b in &mut self.buf[self.buf_len..56] {
            *b = 0;
        }
        self.buf[56..64].copy_from_slice(&total_bits.to_be_bytes());
        let block = self.buf;
        Self::compress(&mut self.state, &block);

        let mut digest = [0u8; 32];
        for (i, word) in self.state.iter().enumerate() {
            digest[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
        }
        digest
    }

    pub fn finalize_hex(self) -> String {
        let bytes = self.finalize();
        let mut out = String::with_capacity(64);
        for b in bytes {
            out.push_str(&format!("{b:02x}"));
        }
        out
    }
}

pub fn sha256_hex(data: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(data);
    h.finalize_hex()
}

fn to_posix_rel_path(base: &Path, path: &Path) -> Option<String> {
    let rel = path.strip_prefix(base).ok()?;
    let mut parts = Vec::new();
    for comp in rel.components() {
        match comp {
            Component::Normal(s) => parts.push(s.to_string_lossy().into_owned()),
            Component::CurDir => {}
            _ => return None,
        }
    }
    if parts.is_empty() {
        None
    } else {
        Some(parts.join("/"))
    }
}

/// Discovers the top-level repository root (`<root>/crv-rust/crates` exists) starting from `start`.
pub fn discover_repo_root(start: &Path) -> Option<PathBuf> {
    for anc in start.ancestors() {
        if anc.join("crv-rust/crates").is_dir() {
            return Some(anc.to_path_buf());
        }
    }
    None
}

/// Computes a deterministic fingerprint `(outer_sha256_hex, file_count, watched_paths)` over:
/// 1) `<repo_root>/crv-rust/crates` recursively (skipping `target`/`.git` dirs) with `.rs`, `.toml`, `.cu`, `.h`
/// 2) direct children of `<repo_root>/benchmarks` (non-recursive) with `.py`
/// Intentionally excludes `<repo_root>/crv-rust/Cargo.toml` so Colab `[patch.crates-io]` stripping
/// preserves identical source fingerprints across local and Colab hosts.
pub fn compute_source_tree_sha256_with_paths(repo_root: &Path) -> (String, usize, Vec<PathBuf>) {
    let mut entries: Vec<(String, PathBuf)> = Vec::new();

    let crates_root = repo_root.join("crv-rust/crates");
    if crates_root.is_dir() {
        let mut stack = vec![crates_root];
        while let Some(dir) = stack.pop() {
            let Ok(rd) = fs::read_dir(&dir) else {
                continue;
            };
            for item in rd.flatten() {
                let p = item.path();
                let Ok(ft) = item.file_type() else {
                    continue;
                };
                if ft.is_dir() {
                    let name = item.file_name();
                    if name != "target" && name != ".git" {
                        stack.push(p);
                    }
                } else if ft.is_file() {
                    let ext = p.extension().and_then(|s| s.to_str()).unwrap_or("");
                    if matches!(ext, "rs" | "toml" | "cu" | "h") {
                        if let Some(rel) = to_posix_rel_path(repo_root, &p) {
                            if rel != "crv-rust/Cargo.toml" {
                                entries.push((rel, p));
                            }
                        }
                    }
                }
            }
        }
    }

    let benchmarks_dir = repo_root.join("benchmarks");
    if benchmarks_dir.is_dir() {
        if let Ok(rd) = fs::read_dir(&benchmarks_dir) {
            for item in rd.flatten() {
                let p = item.path();
                let Ok(ft) = item.file_type() else {
                    continue;
                };
                if ft.is_file() {
                    let ext = p.extension().and_then(|s| s.to_str()).unwrap_or("");
                    if ext == "py" {
                        if let Some(rel) = to_posix_rel_path(repo_root, &p) {
                            entries.push((rel, p));
                        }
                    }
                }
            }
        }
    }

    entries.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));

    let mut outer = Sha256::new();
    let mut count = 0usize;
    let mut paths = Vec::with_capacity(entries.len());
    for (rel_posix, abs_path) in entries {
        if let Ok(bytes) = fs::read(&abs_path) {
            let fhash = sha256_hex(&bytes);
            outer.update(rel_posix.as_bytes());
            outer.update(b"\0");
            outer.update(fhash.as_bytes());
            outer.update(b"\n");
            count += 1;
            paths.push(abs_path);
        }
    }
    (outer.finalize_hex(), count, paths)
}

pub fn compute_source_tree_sha256(repo_root: &Path) -> (String, usize) {
    let (sha, cnt, _) = compute_source_tree_sha256_with_paths(repo_root);
    (sha, cnt)
}

fn is_valid_git_oid(s: &str) -> bool {
    (40..=64).contains(&s.len()) && s.bytes().all(|b| b.is_ascii_hexdigit())
}

fn resolve_rel_path(base: &Path, raw: &str) -> PathBuf {
    let p = Path::new(raw);
    if p.is_absolute() {
        p.to_path_buf()
    } else {
        base.join(p)
    }
}

/// Pure Safe-Rust fallback resolving `.git` HEAD commits across standard `.git/` directories,
/// linked worktrees (`.git` `gitdir:` + `commondir`), loose refs, `packed-refs`, and detached HEAD.
pub fn resolve_git_commit_from_fs(repo_root: &Path) -> Option<String> {
    let dot_git = repo_root.join(".git");
    let git_dir = if dot_git.is_dir() {
        dot_git
    } else if dot_git.is_file() {
        let raw = fs::read_to_string(&dot_git).ok()?;
        let line = raw.lines().next()?.trim();
        let target = line.strip_prefix("gitdir:")?.trim();
        resolve_rel_path(repo_root, target)
    } else {
        return None;
    };

    let commondir_file = git_dir.join("commondir");
    let common_dir = if commondir_file.is_file() {
        let rel = fs::read_to_string(&commondir_file).ok()?;
        resolve_rel_path(&git_dir, rel.trim())
    } else {
        git_dir.clone()
    };

    let head_txt = fs::read_to_string(git_dir.join("HEAD")).ok()?;
    let head = head_txt.trim();
    if let Some(ref_name) = head.strip_prefix("ref: ") {
        let ref_name = ref_name.trim();
        for dir in [&common_dir, &git_dir] {
            let loose = dir.join(ref_name);
            if let Ok(oid_txt) = fs::read_to_string(&loose) {
                let oid = oid_txt.trim();
                if is_valid_git_oid(oid) {
                    return Some(oid.to_string());
                }
            }
        }
        let packed = fs::read_to_string(common_dir.join("packed-refs")).ok()?;
        for line in packed.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty() || trimmed.starts_with('#') || trimmed.starts_with('^') {
                continue;
            }
            let mut parts = trimmed.split_whitespace();
            if let (Some(oid), Some(name)) = (parts.next(), parts.next()) {
                if name == ref_name && is_valid_git_oid(oid) {
                    return Some(oid.to_string());
                }
            }
        }
        None
    } else if is_valid_git_oid(head) {
        Some(head.to_string())
    } else {
        None
    }
}
