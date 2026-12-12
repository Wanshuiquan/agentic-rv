#!/usr/bin/env -S python3 -sB
"""Deterministic dataset materializer & SHA-256 verifier for CAV Section 5."""

import argparse
import hashlib
import json
import random
import sys
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple

_BENCH_DIR = str(Path(__file__).resolve().parent)
if _BENCH_DIR not in sys.path:
    sys.path.insert(0, _BENCH_DIR)
from cargo_paths import json_loads_unique


DEFAULT_SEED = 42

PRIMES_28 = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
    47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def count_events(path: Path) -> int:
    if path.suffix == ".jsonl":
        with path.open("r", encoding="utf-8") as f:
            return sum(1 for ln in f if ln.strip())
    data = json_loads_unique(path.read_text(encoding="utf-8"))
    if isinstance(data, dict) and isinstance(data.get("events"), list):
        return len(data["events"])
    if isinstance(data, dict) and isinstance(data.get("formulas"), list):
        return len(data["formulas"])
    if isinstance(data, list):
        return len(data)
    return 1


def write_jsonl(path: Path, n: int, gen_fn: Callable[[int, random.Random], str], seed: int) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    rng = random.Random(seed)
    with path.open("w", encoding="utf-8", newline="\n") as f:
        for i in range(n):
            f.write(gen_fn(i, rng))
            f.write("\n")


def sha256_generated_jsonl(
    n: int,
    gen_fn: Callable[[int, random.Random], str],
    seed: int,
) -> Tuple[str, int]:
    """Stream-compute `(sha256_hex, byte_len)` in memory matching `write_jsonl` byte-for-byte."""
    rng = random.Random(seed)
    h = hashlib.sha256()
    total_bytes = 0
    for i in range(n):
        chunk = (gen_fn(i, rng) + "\n").encode("utf-8")
        total_bytes += len(chunk)
        h.update(chunk)
    return h.hexdigest(), total_bytes


# ---------------------------------------------------------------------------
# Suite I (crv-dogwood JSONL)
# ---------------------------------------------------------------------------

def gen_p1_1_event(i: int, rng: random.Random) -> str:
    ts = i * 5 + 10
    uid = f"user-{i % 16:02d}"
    if i % 3 == 0 or rng.random() < 0.35:
        obj = {
            "ts": ts,
            "identity": {"namespace": ["App", "Action"], "action": "Auth", "kind": "request"},
            "fields": [["callerPrincipal", {"type": "entity", "ty": "App::User", "id": uid}]],
        }
    else:
        obj = {
            "ts": ts,
            "identity": {"namespace": ["App", "Action"], "action": "Tool", "kind": "request"},
            "fields": [["callerPrincipal", {"type": "entity", "ty": "App::User", "id": uid}]],
            "context_values": [[["callerPrincipal"], {"type": "entity", "ty": "App::User", "id": uid}]],
        }
    return json.dumps(obj, separators=(",", ":"))


def gen_p1_2_event(i: int, rng: random.Random) -> str:
    ts = (i // 2) * 2 + 10
    if i % 5 == 0:
        amt = 5
        action = "SmallFee"
    elif i % 97 == 0:
        amt = 9223372036854775807
        action = "Charge"
    else:
        amt = rng.randint(-200, 500)
        action = "Charge"
    obj = {
        "ts": ts,
        "identity": {"namespace": ["App", "Action"], "action": action, "kind": "request"},
        "fields": [["amount", {"type": "int", "value": amt}]],
    }
    return json.dumps(obj, separators=(",", ":"))


def gen_p1_3_event(i: int, rng: random.Random) -> str:
    ts = i * 10 + 100
    sess = f"sess-{(i // 3) % 64:03d}"
    ord_id = f"ord-{(i // 3):05d}"
    phase = i % 3
    if phase == 0:
        fee = f"{rng.randint(1, 25):02d}.{rng.randint(0, 9)}"
        obj = {
            "ts": ts,
            "identity": {"namespace": ["Retail", "Action"], "action": "UserConfirm", "kind": "request"},
            "fields": [
                ["sessionId", {"type": "str", "value": sess}],
                ["orderId", {"type": "str", "value": ord_id}],
                ["fee", {"type": "decimal", "raw": fee}],
            ],
        }
    elif phase == 1:
        status = "verified" if rng.random() < 0.9 else "pending"
        obj = {
            "ts": ts,
            "identity": {"namespace": ["Retail", "Action"], "action": "GetOrder", "kind": "response"},
            "fields": [
                ["sessionId", {"type": "str", "value": sess}],
                ["orderId", {"type": "str", "value": ord_id}],
                [
                    "meta",
                    {
                        "type": "obj",
                        "fields": [
                            ["status", {"type": "str", "value": status}],
                            ["note", {"type": "null"}],
                        ],
                    },
                ],
            ],
        }
    else:
        obj = {
            "ts": ts,
            "identity": {"namespace": ["Retail", "Action"], "action": "RefundOrder", "kind": "request"},
            "fields": [["sessionId", {"type": "str", "value": sess}]],
            "context_values": [[["orderId"], {"type": "str", "value": ord_id}]],
        }
    return json.dumps(obj, separators=(",", ":"))


def gen_p1_4_event(i: int, rng: random.Random) -> str:
    ts = i * 2 + 10
    uid = f"user-{i % 256:03d}"
    action = "Auth" if (i % 4 == 0 or rng.random() < 0.3) else "Tool"
    obj = {
        "ts": ts,
        "identity": {"namespace": ["App", "Action"], "action": action, "kind": "request"},
        "fields": [["callerPrincipal", {"type": "str", "value": uid}]],
    }
    return json.dumps(obj, separators=(",", ":"))


# ---------------------------------------------------------------------------
# Suite II Scale (matches benchmarks/policies/suite2/q_*.json verbatim)
# ---------------------------------------------------------------------------

def gen_q_fx_event(i: int, rng: random.Random) -> str:
    ts = i
    if i % 25 == 24:
        # Occasional tight quote + stale point exclusion
        rate = "101"
        tol = "1"
        rels: Dict[str, Any] = {"Q": [[rate, tol]], "Stale": [["101"]]}
    else:
        mid = 100 + rng.randint(-1, 1)
        tol = rng.choice(["2", "3"])
        rels = {"Q": [[str(mid), tol]]}
        if i % 7 == 0:
            rels["Stale"] = [["95"]]
    return json.dumps({"ts": ts, "relations": rels}, separators=(",", ":"))


def gen_q_split_event(i: int, rng: random.Random) -> str:
    ts = str(i)
    if i % 20 == 19:
        # LRA-SAT (k=3) / LIA-UNSAT (k == 0 mod 2) parity trap
        lo, hi = 3, 3
    else:
        lo = rng.choice([2, 3, 4])
        hi = lo + rng.choice([2, 3, 4])
    return json.dumps({"ts": ts, "relations": {"0": [[str(lo), str(hi)]]}}, separators=(",", ":"))


def gen_q_cross_event(i: int, rng: random.Random) -> str:
    ts = i
    if i % 10 == 0:
        lo = rng.choice([2, 3])
        hi = lo + rng.choice([3, 4])
        rels: Dict[str, Any] = {"Auth": [[str(lo), str(hi)]]}
    elif i % 30 == 29:
        # Split-witness trap
        rels = {"Action": [["9"]]}
    else:
        req = rng.choice([3, 4, 5])
        rels = {"Action": [[str(req)]]}
    return json.dumps({"ts": ts, "relations": rels}, separators=(",", ":"))


def gen_q_calib_event(i: int, rng: random.Random) -> str:
    ts = i
    ref = 10.0 + (i % 50)
    true_bias = 0.5
    if i % 40 == 39:
        # Periodic violation spike
        measured = ref - 0.8
        tol = "0.1"
    else:
        jitter = rng.uniform(-0.08, 0.08)
        measured = ref + true_bias + jitter
        tol = "0.2"
    rels = {"Reading": [[f"{measured:.3f}", f"{ref:.1f}", tol]]}
    return json.dumps({"ts": ts, "relations": rels}, separators=(",", ":"))


# ---------------------------------------------------------------------------
# RQ4 Bit-width & Extreme i128 Traces
# ---------------------------------------------------------------------------

def gen_mixed_primes_event(i: int, _rng: random.Random) -> str:
    # Monotone rational timestamps cycling through 28 primes: i + k/p
    p = PRIMES_28[i % len(PRIMES_28)]
    num = i * p + 1
    rels: Dict[str, Any] = {"R": [[(i % 2) + 1]]} if i % 3 == 0 else {}
    return json.dumps({"ts": f"{num}/{p}", "relations": rels}, separators=(",", ":"))


def gen_extreme_i128_event(i: int, _rng: random.Random) -> str:
    base = 85070591730234615865843651857942052854
    ts = str(base + i * 5)
    rels: Dict[str, Any] = {"R": [[1]]} if i % 4 == 0 else {}
    return json.dumps({"ts": ts, "relations": rels}, separators=(",", ":"))


# ---------------------------------------------------------------------------
# Suite III NRA Scale (matches benchmarks/policies/suite3_nra/ verbatim)
# ---------------------------------------------------------------------------

def gen_q_energy_event(i: int, rng: random.Random) -> str:
    if i % 35 == 34:
        vx, vy = 8, 7
    else:
        vx = rng.randint(1, 7)
        vy = rng.randint(1, 7)
    return json.dumps({"ts": i, "relations": {"Vel": [[vx, vy]]}}, separators=(",", ":"))


def gen_q_circle_event(i: int, rng: random.Random) -> str:
    if i % 30 == 29:
        x, y = 4, 0
    else:
        x, y = rng.choice([(3, 0), (2, 2), (3, 1), (1, 3)])
    return json.dumps({"ts": i, "relations": {"Pos": [[x, y]]}}, separators=(",", ":"))


def gen_q_amm_event(i: int, rng: random.Random) -> str:
    if i % 40 == 39:
        x, y, k = 10, 2, 20
    else:
        x = rng.choice([2, 4, 5])
        y = rng.choice([4, 5])
        k = x * y
    return json.dumps({"ts": i, "relations": {"Pool": [[x, y, k]]}}, separators=(",", ":"))


def gen_q_collinear_event(i: int, rng: random.Random) -> str:
    x = (i % 5) + 1
    if i % 25 == 24:
        y = 2 * x + 5
    else:
        y = 2 * x + 1 + rng.choice([0, 0, 0, 0])
    return json.dumps({"ts": i, "relations": {"Pt": [[x, y]]}}, separators=(",", ":"))


def build_nra_batch_obj(n: int, seed: int) -> Dict[str, Any]:
    rng = random.Random(seed + n)
    formulas: List[Dict[str, Any]] = []
    for i in range(n):
        bucket = i % 20
        if bucket == 19:
            # 5% Sturm-fallback tangency trap: (x^2 - k)^2 <= 0
            k = rng.choice([2, 3, 5, 7])
            formulas.append({"kind": "atom", "poly": [k * k, 0, -2 * k, 0, 1], "op": "le"})
        elif bucket % 4 == 0:
            # Cauchy-tail true: -x^4 + a x^2 - b < 0
            a = rng.randint(2, 6)
            b = rng.randint(1, 3)
            formulas.append({"kind": "atom", "poly": [-b, 0, a, 0, -1], "op": "lt"})
        elif bucket % 4 == 1:
            # Strictly positive SOS false: x^4 + a x^2 + b <= 0
            a = rng.randint(1, 5)
            b = rng.randint(1, 5)
            formulas.append({"kind": "atom", "poly": [b, 0, a, 0, 1], "op": "le"})
        elif bucket % 4 == 2:
            # Double-well grid-true: x^4 - (a+1)x^2 + a < 0
            a = rng.randint(2, 5)
            formulas.append({"kind": "atom", "poly": [a, 0, -(a + 1), 0, 1], "op": "lt"})
        else:
            # Sextic SOS false: x^6 + a x^4 + b x^2 + c <= 0
            a = rng.randint(1, 3)
            b = rng.randint(1, 4)
            c = rng.randint(1, 4)
            formulas.append({"kind": "atom", "poly": [c, 0, b, 0, a, 0, 1], "op": "le"})
    return {"grid_cells": 64, "formulas": formulas}


def write_nra_batch_json(path: Path, n: int, seed: int) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    obj = build_nra_batch_obj(n, seed)
    path.write_text(json.dumps(obj, separators=(",", ":")) + "\n", encoding="utf-8")


def sha256_generated_nra_batch(n: int, seed: int) -> Tuple[str, int]:
    raw = (json.dumps(build_nra_batch_obj(n, seed), separators=(",", ":")) + "\n").encode("utf-8")
    return hashlib.sha256(raw).hexdigest(), len(raw)


# ---------------------------------------------------------------------------
# Authoritative Static Dataset & Policy Specs (total 57 datasets)
# ---------------------------------------------------------------------------

AUTHORITATIVE_MICRO_SPECS: Tuple[Tuple[str, str, str, str, str, int, Optional[int]], ...] = (
    ("micro/empty_core", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/empty_core.json", "core-lra-json", 0, None),
    ("micro/empty_temporal", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/empty_temporal.json", "core-lra-json", 0, None),
    ("micro/p1_1_cross_tenant_bob", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p1_1_cross_tenant_bob.jsonl", "dogwood-jsonl", 2, None),
    ("micro/p1_1_pos_alice", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p1_1_pos_alice.jsonl", "dogwood-jsonl", 2, None),
    ("micro/p1_2_dedup_and_i128_sum", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p1_2_dedup_and_i128_sum.jsonl", "dogwood-jsonl", 5, None),
    ("micro/p1_3_taubench_null_unresolved", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p1_3_taubench_null_unresolved.jsonl", "dogwood-jsonl", 2, None),
    ("micro/p1_3_taubench_ok", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p1_3_taubench_ok.jsonl", "dogwood-jsonl", 3, None),
    ("micro/p1_4_aba_isolation", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p1_4_aba_isolation.jsonl", "dogwood-jsonl", 3, None),
    ("micro/p1_4_out_of_order_reject", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p1_4_out_of_order_reject.jsonl", "dogwood-jsonl", 2, None),
    ("micro/p2_1_temporal_ties", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p2_1_temporal_ties.jsonl", "core-lra-jsonl", 4, None),
    ("micro/p2_1_tie_appended", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p2_1_tie_appended.json", "core-lra-json", 2, None),
    ("micro/p2_1_tie_single", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p2_1_tie_single.json", "core-lra-json", 1, None),
    ("micro/p2_2_delayed_since", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p2_2_delayed_since.jsonl", "core-lra-jsonl", 5, None),
    ("micro/p2_2_delayed_temporal", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p2_2_delayed_temporal.jsonl", "core-lra-jsonl", 5, None),
    ("micro/p2_3_extreme_i128", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p2_3_extreme_i128.json", "core-lra-json", 3, None),
    ("micro/p2_3_mixed_primes", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p2_3_mixed_primes.jsonl", "core-lra-jsonl", 5, None),
    ("micro/p3_1_neg", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p3_1_neg.jsonl", "core-lra-jsonl", 2, None),
    ("micro/p3_1_pos", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p3_1_pos.jsonl", "core-lra-jsonl", 3, None),
    ("micro/p3_2_empty_window", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p3_2_empty_window.json", "core-lra-json", 2, None),
    ("micro/p3_2_unsat_spread", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p3_2_unsat_spread.json", "core-lra-json", 2, None),
    ("micro/p3_2_unseen_midpoint_ok", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p3_2_unseen_midpoint_ok.jsonl", "core-lra-jsonl", 2, None),
    ("micro/p3_2_unseen_singleton", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p3_2_unseen_singleton.jsonl", "core-lra-jsonl", 3, None),
    ("micro/p3_2e_guard_absent", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p3_2e_guard_absent.jsonl", "core-lra-jsonl", 2, None),
    ("micro/p3_2e_guard_triggered", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p3_2e_guard_triggered.jsonl", "core-lra-jsonl", 3, None),
    ("micro/p3_3_unit_empty", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p3_3_unit_empty.json", "core-lra-json", 1, None),
    ("micro/p3_3c_rel_0", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p3_3c_rel_0.json", "core-lra-json", 1, None),
    ("micro/p3_3c_rel_7", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p3_3c_rel_7.json", "core-lra-json", 1, None),
    ("micro/p3_3d_param_0", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p3_3d_param_0.json", "core-lra-json", 1, None),
    ("micro/p3_3d_param_7", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p3_3d_param_7.json", "core-lra-json", 1, None),
    ("micro/p3_3e_since_shared_ok", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p3_3e_since_shared_ok.jsonl", "core-lra-jsonl", 2, None),
    ("micro/p3_3e_since_split_trap", "micro", "benchmarks/policies/manifest.json", "benchmarks/traces/micro/p3_3e_since_split_trap.jsonl", "core-lra-jsonl", 2, None),
)

AUTHORITATIVE_SUITE2_SPECS: Tuple[Tuple[str, str, str, str, str, int, Optional[int]], ...] = (
    ("suite2/q_fx_ok", "suite2", "benchmarks/policies/suite2/q_fx_slippage.json", "benchmarks/traces/suite2/q_fx_ok.jsonl", "core-lra-jsonl", 3, None),
    ("suite2/q_fx_stale_violation", "suite2", "benchmarks/policies/suite2/q_fx_slippage.json", "benchmarks/traces/suite2/q_fx_stale_violation.jsonl", "core-lra-jsonl", 4, None),
    ("suite2/q_split_ok", "suite2", "benchmarks/policies/suite2/q_split_lia.json", "benchmarks/traces/suite2/q_split_ok.jsonl", "core-lia-jsonl", 3, None),
    ("suite2/q_split_lra_sat_lia_unsat", "suite2", "benchmarks/policies/suite2/q_split_lia.json", "benchmarks/traces/suite2/q_split_lra_sat_lia_unsat.jsonl", "core-lia-jsonl", 3, None),
    ("suite2/q_cross_shared_ok", "suite2", "benchmarks/policies/suite2/q_cross_since.json", "benchmarks/traces/suite2/q_cross_shared_ok.jsonl", "core-lra-jsonl", 3, None),
    ("suite2/q_cross_split_trap", "suite2", "benchmarks/policies/suite2/q_cross_since.json", "benchmarks/traces/suite2/q_cross_split_trap.jsonl", "core-lra-jsonl", 3, None),
    ("suite2/q_calib_ok", "suite2", "benchmarks/policies/suite2/q_calib_drift.json", "benchmarks/traces/suite2/q_calib_ok.jsonl", "core-lra-jsonl", 3, None),
    ("suite2/q_calib_violation", "suite2", "benchmarks/policies/suite2/q_calib_drift.json", "benchmarks/traces/suite2/q_calib_violation.jsonl", "core-lra-jsonl", 3, None),
)

AUTHORITATIVE_MANIFEST_POLICY_IDS: Tuple[str, ...] = (
    "P1.1", "P1.2", "P1.3", "P1.4", "P2.1a", "P2.1b", "P2.1c", "P2.2", "P2.3",
    "P2.4a", "P2.4b", "P2.4c", "P2.4d", "P3.1a", "P3.1b", "P3.2a", "P3.2b-unsat",
    "P3.2b-sat", "P3.2c", "P3.2d", "P3.2e", "P3.3a-disj", "P3.3a-root7",
    "P3.3b-sat", "P3.3b-unsat", "P3.3b-neg", "P3.3c-pos", "P3.3c-neg", "P3.3d", "P3.3e",
)

AUTHORITATIVE_STANDALONE_MICRO_TRACES: Tuple[str, ...] = (
    "benchmarks/traces/micro/empty_core.json",
    "benchmarks/traces/micro/empty_temporal.json",
    "benchmarks/traces/micro/p2_1_temporal_ties.jsonl",
    "benchmarks/traces/micro/p2_2_delayed_temporal.jsonl",
)

SCALE_SPECS: List[Tuple[str, str, str, str, int, Callable[[int, random.Random], str]]] = [
    # Suite I
    ("P1.1-10k", "suite1", "benchmarks/policies/p1_1_pinned_tool_ordering.json", "benchmarks/traces/suite1/p1_1_pinned_10k.jsonl", 10_000, gen_p1_1_event),
    ("P1.2-10k", "suite1", "benchmarks/policies/p1_2_unpinned_spending_cap.json", "benchmarks/traces/suite1/p1_2_unpinned_10k.jsonl", 10_000, gen_p1_2_event),
    ("P1.3-10k", "suite1", "benchmarks/policies/p1_3_taubench_tool_safety.json", "benchmarks/traces/suite1/p1_3_taubench_10k.jsonl", 10_000, gen_p1_3_event),
    ("P1.4-50k", "suite1", "benchmarks/policies/p1_4_partitioned_multitenant.json", "benchmarks/traces/suite1/p1_4_multitenant_50k.jsonl", 50_000, gen_p1_4_event),
    # Suite II Scale
    ("Q-FX-10k", "suite2_scale", "benchmarks/policies/suite2/q_fx_slippage.json", "benchmarks/traces/suite2_scale/q_fx_10k.jsonl", 10_000, gen_q_fx_event),
    ("Q-FX-50k", "suite2_scale", "benchmarks/policies/suite2/q_fx_slippage.json", "benchmarks/traces/suite2_scale/q_fx_50k.jsonl", 50_000, gen_q_fx_event),
    ("Q-FX-100k", "suite2_scale", "benchmarks/policies/suite2/q_fx_slippage.json", "benchmarks/traces/suite2_scale/q_fx_100k.jsonl", 100_000, gen_q_fx_event),
    ("Q-SPLIT-10k", "suite2_scale", "benchmarks/policies/suite2/q_split_lia.json", "benchmarks/traces/suite2_scale/q_split_10k.jsonl", 10_000, gen_q_split_event),
    ("Q-SPLIT-50k", "suite2_scale", "benchmarks/policies/suite2/q_split_lia.json", "benchmarks/traces/suite2_scale/q_split_50k.jsonl", 50_000, gen_q_split_event),
    ("Q-SPLIT-100k", "suite2_scale", "benchmarks/policies/suite2/q_split_lia.json", "benchmarks/traces/suite2_scale/q_split_100k.jsonl", 100_000, gen_q_split_event),
    ("Q-CROSS-10k", "suite2_scale", "benchmarks/policies/suite2/q_cross_since.json", "benchmarks/traces/suite2_scale/q_cross_10k.jsonl", 10_000, gen_q_cross_event),
    ("Q-CROSS-50k", "suite2_scale", "benchmarks/policies/suite2/q_cross_since.json", "benchmarks/traces/suite2_scale/q_cross_50k.jsonl", 50_000, gen_q_cross_event),
    ("Q-CROSS-100k", "suite2_scale", "benchmarks/policies/suite2/q_cross_since.json", "benchmarks/traces/suite2_scale/q_cross_100k.jsonl", 100_000, gen_q_cross_event),
    ("Q-CALIB-10k", "suite2_scale", "benchmarks/policies/suite2/q_calib_drift.json", "benchmarks/traces/suite2_scale/q_calib_10k.jsonl", 10_000, gen_q_calib_event),
    ("Q-CALIB-50k", "suite2_scale", "benchmarks/policies/suite2/q_calib_drift.json", "benchmarks/traces/suite2_scale/q_calib_50k.jsonl", 50_000, gen_q_calib_event),
    ("Q-CALIB-100k", "suite2_scale", "benchmarks/policies/suite2/q_calib_drift.json", "benchmarks/traces/suite2_scale/q_calib_100k.jsonl", 100_000, gen_q_calib_event),
    # RQ4
    ("P2.3-MIXED-50k", "rq4", "benchmarks/policies/p2_3_near_overflow_window.json", "benchmarks/traces/rq4/p2_3_mixed_primes_50k.jsonl", 50_000, gen_mixed_primes_event),
    ("P2.3-EXTREME-10k", "rq4", "benchmarks/policies/p2_3_near_overflow_window.json", "benchmarks/traces/rq4/p2_3_extreme_i128_10k.jsonl", 10_000, gen_extreme_i128_event),
    # Suite III NRA Scale
    ("Q-ENERGY-10k", "suite3_nra_scale", "benchmarks/policies/suite3_nra/q_energy.json", "benchmarks/traces/suite3_nra_scale/q_energy_10k.jsonl", 10_000, gen_q_energy_event),
    ("Q-CIRCLE-10k", "suite3_nra_scale", "benchmarks/policies/suite3_nra/q_circle.json", "benchmarks/traces/suite3_nra_scale/q_circle_10k.jsonl", 10_000, gen_q_circle_event),
    ("Q-AMM-10k", "suite3_nra_scale", "benchmarks/policies/suite3_nra/q_amm.json", "benchmarks/traces/suite3_nra_scale/q_amm_10k.jsonl", 10_000, gen_q_amm_event),
    ("Q-COLLINEAR-2k", "suite3_nra_scale", "benchmarks/policies/suite3_nra/q_collinear.json", "benchmarks/traces/suite3_nra_scale/q_collinear_2k.jsonl", 2_000, gen_q_collinear_event),
]

AUTHORITATIVE_SUITE3_NRA_SPECS: Tuple[Tuple[str, str, str, str, str, int, Optional[int]], ...] = (
    ("suite3_nra/q_energy_ok", "suite3_nra", "benchmarks/policies/suite3_nra/q_energy.json", "benchmarks/traces/suite3_nra/q_energy_ok.jsonl", "core-nra-jsonl", 3, None),
    ("suite3_nra/q_energy_violation", "suite3_nra", "benchmarks/policies/suite3_nra/q_energy.json", "benchmarks/traces/suite3_nra/q_energy_violation.jsonl", "core-nra-jsonl", 3, None),
    ("suite3_nra/q_circle_ok", "suite3_nra", "benchmarks/policies/suite3_nra/q_circle.json", "benchmarks/traces/suite3_nra/q_circle_ok.jsonl", "core-nra-jsonl", 3, None),
    ("suite3_nra/q_circle_violation", "suite3_nra", "benchmarks/policies/suite3_nra/q_circle.json", "benchmarks/traces/suite3_nra/q_circle_violation.jsonl", "core-nra-jsonl", 3, None),
    ("suite3_nra/q_amm_ok", "suite3_nra", "benchmarks/policies/suite3_nra/q_amm.json", "benchmarks/traces/suite3_nra/q_amm_ok.jsonl", "core-nra-jsonl", 2, None),
    ("suite3_nra/q_amm_violation", "suite3_nra", "benchmarks/policies/suite3_nra/q_amm.json", "benchmarks/traces/suite3_nra/q_amm_violation.jsonl", "core-nra-jsonl", 3, None),
    ("suite3_nra/q_collinear_ok", "suite3_nra", "benchmarks/policies/suite3_nra/q_collinear.json", "benchmarks/traces/suite3_nra/q_collinear_ok.jsonl", "core-nra-jsonl", 3, None),
    ("suite3_nra/q_collinear_violation", "suite3_nra", "benchmarks/policies/suite3_nra/q_collinear.json", "benchmarks/traces/suite3_nra/q_collinear_violation.jsonl", "core-nra-jsonl", 4, None),
)

NRA_BATCH_SCALE_SPECS: List[Tuple[str, str, str, str, int]] = [
    ("Q-BARRIER-BATCH-4k", "suite3_nra_scale", "benchmarks/policies/suite3_nra/q_barrier_batch.json", "benchmarks/traces/suite3_nra_scale/q_barrier_batch_4k.json", 4_096),
    ("Q-BARRIER-BATCH-16k", "suite3_nra_scale", "benchmarks/policies/suite3_nra/q_barrier_batch.json", "benchmarks/traces/suite3_nra_scale/q_barrier_batch_16k.json", 16_384),
]


def infer_format(suite: str, path: Path) -> str:
    if suite == "suite1":
        return "dogwood-jsonl"
    if "q_split" in path.name:
        return "core-lia-jsonl"
    if suite in ("suite3_nra", "suite3_nra_scale"):
        if path.suffix == ".json":
            return "nra-filter-batch-json"
        return "core-nra-jsonl"
    if path.suffix == ".json":
        return "core-lra-json"
    if suite == "micro" and path.name.startswith("p1_"):
        return "dogwood-jsonl"
    return "core-lra-jsonl"


def build_manifest(repo_root: Path, seed: int) -> Dict[str, Any]:
    entries: List[Dict[str, Any]] = []
    gen_cmd = f"python3 -sB benchmarks/prepare_datasets.py --seed {seed}"

    # 1. Existing micro/ traces (authoritative static list)
    for did, suite, pol_file, tr_file, exp_fmt, exp_n, exp_seed in AUTHORITATIVE_MICRO_SPECS:
        p = repo_root / tr_file
        entries.append({
            "id": did,
            "suite": suite,
            "policy_file": pol_file,
            "trace_file": tr_file,
            "format": exp_fmt,
            "num_events": exp_n,
            "seed": exp_seed,
            "bytes": p.stat().st_size,
            "sha256": sha256_file(p),
            "generator_cmd": "static-micro-fixture",
        })

    # 2. Existing suite2/ micro traces (authoritative static list verified against manifest)
    s2_manifest = json_loads_unique((repo_root / "benchmarks" / "policies" / "suite2" / "manifest.json").read_text(encoding="utf-8"))
    s2_by_id: Dict[str, Tuple[str, str]] = {}
    for pol in s2_manifest["policies"]:
        for tr in pol["traces"]:
            s2_by_id[f"suite2/{tr['name']}"] = (pol["policy_file"], tr["trace_file"])
    for did, suite, pol_file, tr_file, exp_fmt, exp_n, exp_seed in AUTHORITATIVE_SUITE2_SPECS:
        if s2_by_id.get(did) != (pol_file, tr_file):
            raise ValueError(f"suite2 manifest entry mismatch for `{did}`: {s2_by_id.get(did)} != {(pol_file, tr_file)}")
        p = repo_root / tr_file
        entries.append({
            "id": did,
            "suite": suite,
            "policy_file": pol_file,
            "trace_file": tr_file,
            "format": exp_fmt,
            "num_events": exp_n,
            "seed": exp_seed,
            "bytes": p.stat().st_size,
            "sha256": sha256_file(p),
            "generator_cmd": "static-suite2-fixture",
        })

    # 3. Existing suite3_nra/ micro traces
    for did, suite, pol_file, tr_file, exp_fmt, exp_n, exp_seed in AUTHORITATIVE_SUITE3_NRA_SPECS:
        p = repo_root / tr_file
        entries.append({
            "id": did,
            "suite": suite,
            "policy_file": pol_file,
            "trace_file": tr_file,
            "format": exp_fmt,
            "num_events": exp_n,
            "seed": exp_seed,
            "bytes": p.stat().st_size,
            "sha256": sha256_file(p),
            "generator_cmd": "static-suite3-nra-fixture",
        })

    # 4. Materialized scale datasets
    for did, suite, pol_file, tr_file, n, _ in SCALE_SPECS:
        p = repo_root / tr_file
        entries.append({
            "id": did,
            "suite": suite,
            "policy_file": pol_file,
            "trace_file": tr_file,
            "format": infer_format(suite, p),
            "num_events": n,
            "seed": seed,
            "bytes": p.stat().st_size,
            "sha256": sha256_file(p),
            "generator_cmd": gen_cmd,
        })

    # 5. Materialized Suite III NRA batch JSONs
    for did, suite, pol_file, tr_file, n in NRA_BATCH_SCALE_SPECS:
        p = repo_root / tr_file
        entries.append({
            "id": did,
            "suite": suite,
            "policy_file": pol_file,
            "trace_file": tr_file,
            "format": infer_format(suite, p),
            "num_events": n,
            "seed": seed,
            "bytes": p.stat().st_size,
            "sha256": sha256_file(p),
            "generator_cmd": gen_cmd,
        })

    total_bytes = sum(e["bytes"] for e in entries)
    return {
        "manifest_version": "1.0.0",
        "seed": seed,
        "total_files": len(entries),
        "total_bytes": total_bytes,
        "datasets": entries,
    }


def _validate_policy_json_file(repo_root: Path, rel_path: str, cache: Dict[str, bool]) -> bool:
    if rel_path in cache:
        return cache[rel_path]
    p = repo_root / rel_path
    ok = False
    try:
        if p.is_file() and p.stat().st_size > 0:
            parsed = json_loads_unique(p.read_text(encoding="utf-8"))
            ok = isinstance(parsed, dict)
    except (OSError, ValueError):
        ok = False
    cache[rel_path] = ok
    return ok


def verify_manifest(repo_root: Path) -> int:
    manifest_path = repo_root / "benchmarks" / "traces" / "DATASET_MANIFEST.json"
    if not manifest_path.exists():
        print(f"ERROR: missing {manifest_path}", file=sys.stderr)
        return 1
    try:
        manifest = json_loads_unique(manifest_path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        print(f"FAIL [schema]: invalid manifest JSON `{manifest_path}`: {exc}", file=sys.stderr)
        return 1
    if not isinstance(manifest, dict):
        print("FAIL [schema]: manifest root is not a JSON object", file=sys.stderr)
        return 1

    datasets = manifest.get("datasets")
    if not isinstance(datasets, list) or not datasets:
        print("FAIL [schema]: manifest `datasets` must be a non-empty list", file=sys.stderr)
        return 1

    manifest_seed = manifest.get("seed")
    errors = 0
    if type(manifest_seed) is not int:
        print(f"FAIL [schema]: manifest `seed` must be an integer, got {manifest_seed!r}", file=sys.stderr)
        errors += 1

    # Unconditionally validate benchmarks/policies/manifest.json & benchmarks/policies/suite2/manifest.json.
    pol_manifest_path = repo_root / "benchmarks" / "policies" / "manifest.json"
    if not pol_manifest_path.is_file() or pol_manifest_path.stat().st_size == 0:
        print(f"FAIL [policy_manifest]: missing or empty {pol_manifest_path}", file=sys.stderr)
        return 1
    try:
        pol_manifest = json_loads_unique(pol_manifest_path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        print(f"FAIL [policy_manifest]: invalid JSON in {pol_manifest_path}: {exc}", file=sys.stderr)
        return 1
    if not isinstance(pol_manifest, dict) or not isinstance(pol_manifest.get("policies"), list):
        print(f"FAIL [policy_manifest]: invalid schema in {pol_manifest_path}", file=sys.stderr)
        return 1

    policy_cache: Dict[str, bool] = {}
    seen_pol_ids: List[str] = []
    seen_pm_traces: List[str] = []
    for p_entry in pol_manifest["policies"]:
        if not isinstance(p_entry, dict):
            print(f"FAIL [policy_manifest]: non-object policy entry in {pol_manifest_path}", file=sys.stderr)
            errors += 1
            continue
        pid = p_entry.get("id")
        ppath = p_entry.get("policy_path")
        if not isinstance(pid, str) or not pid or not isinstance(ppath, str) or not ppath:
            print(f"FAIL [policy_manifest]: invalid policy entry {p_entry!r}", file=sys.stderr)
            errors += 1
            continue
        seen_pol_ids.append(pid)
        rel_pol = f"benchmarks/{ppath}" if not ppath.startswith("benchmarks/") else ppath
        if not _validate_policy_json_file(repo_root, rel_pol, policy_cache):
            print(f"FAIL [policy_file]: invalid/missing/empty policy `{rel_pol}` referenced by `{pid}`", file=sys.stderr)
            errors += 1
        for mt in p_entry.get("micro_traces", []):
            if not isinstance(mt, dict) or not isinstance(mt.get("trace_path"), str):
                print(f"FAIL [policy_manifest]: malformed micro_trace in `{pid}`", file=sys.stderr)
                errors += 1
                continue
            tr_rel = f"benchmarks/{mt['trace_path']}" if not mt["trace_path"].startswith("benchmarks/") else mt["trace_path"]
            seen_pm_traces.append(tr_rel)

    if len(seen_pol_ids) != len(set(seen_pol_ids)):
        print("FAIL [policy_manifest]: duplicate policy ids in benchmarks/policies/manifest.json", file=sys.stderr)
        errors += 1
    if set(seen_pol_ids) != set(AUTHORITATIVE_MANIFEST_POLICY_IDS):
        print(
            f"FAIL [policy_manifest]: mismatch vs authoritative 30 policies: "
            f"missing={sorted(set(AUTHORITATIVE_MANIFEST_POLICY_IDS) - set(seen_pol_ids))}, "
            f"extra={sorted(set(seen_pol_ids) - set(AUTHORITATIVE_MANIFEST_POLICY_IDS))}",
            file=sys.stderr,
        )
        errors += 1

    expected_pm_traces = {s[3] for s in AUTHORITATIVE_MICRO_SPECS} - set(AUTHORITATIVE_STANDALONE_MICRO_TRACES)
    if set(seen_pm_traces) != expected_pm_traces:
        print(
            f"FAIL [policy_manifest]: micro_traces mismatch: "
            f"missing={sorted(expected_pm_traces - set(seen_pm_traces))}, "
            f"extra={sorted(set(seen_pm_traces) - expected_pm_traces)}",
            file=sys.stderr,
        )
        errors += 1

    s2_manifest_path = repo_root / "benchmarks" / "policies" / "suite2" / "manifest.json"
    if not s2_manifest_path.is_file() or s2_manifest_path.stat().st_size == 0:
        print(f"FAIL [suite2_manifest]: missing or empty {s2_manifest_path}", file=sys.stderr)
        return 1
    try:
        s2_manifest = json_loads_unique(s2_manifest_path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        print(f"FAIL [suite2_manifest]: invalid JSON in {s2_manifest_path}: {exc}", file=sys.stderr)
        return 1
    if not isinstance(s2_manifest, dict) or not isinstance(s2_manifest.get("policies"), list):
        print(f"FAIL [suite2_manifest]: invalid schema in {s2_manifest_path}", file=sys.stderr)
        return 1

    observed_s2: Dict[str, Tuple[str, str]] = {}
    for pol in s2_manifest["policies"]:
        if not isinstance(pol, dict) or not isinstance(pol.get("policy_file"), str) or not isinstance(pol.get("traces"), list):
            print(f"FAIL [suite2_manifest]: invalid policy entry {pol!r}", file=sys.stderr)
            errors += 1
            continue
        if not _validate_policy_json_file(repo_root, pol["policy_file"], policy_cache):
            print(f"FAIL [policy_file]: invalid/missing/empty Suite II policy `{pol['policy_file']}`", file=sys.stderr)
            errors += 1
        for tr in pol["traces"]:
            if not isinstance(tr, dict) or not isinstance(tr.get("name"), str) or not isinstance(tr.get("trace_file"), str):
                print(f"FAIL [suite2_manifest]: invalid trace entry {tr!r}", file=sys.stderr)
                errors += 1
                continue
            sid = f"suite2/{tr['name']}"
            if sid in observed_s2:
                print(f"FAIL [suite2_manifest]: duplicate trace id `{sid}`", file=sys.stderr)
                errors += 1
            observed_s2[sid] = (pol["policy_file"], tr["trace_file"])

    expected_s2_map = {s[0]: (s[2], s[3]) for s in AUTHORITATIVE_SUITE2_SPECS}
    if observed_s2 != expected_s2_map:
        print(
            f"FAIL [suite2_manifest]: mismatch vs authoritative Suite II specs: "
            f"missing={sorted(set(expected_s2_map) - set(observed_s2))}, "
            f"extra={sorted(set(observed_s2) - set(expected_s2_map))}",
            file=sys.stderr,
        )
        errors += 1

    # Authoritative static per-ID contract locking exact total 71 datasets.
    expected_by_id: Dict[
        str,
        Tuple[str, str, str, str, int, Optional[int], Optional[Callable[[int, random.Random], str]]],
    ] = {}
    for did, suite, pol_file, tr_file, exp_fmt, exp_n, exp_seed in AUTHORITATIVE_MICRO_SPECS:
        expected_by_id[did] = (suite, pol_file, tr_file, exp_fmt, exp_n, exp_seed, None)
    for did, suite, pol_file, tr_file, exp_fmt, exp_n, exp_seed in AUTHORITATIVE_SUITE2_SPECS:
        expected_by_id[did] = (suite, pol_file, tr_file, exp_fmt, exp_n, exp_seed, None)
    for did, suite, pol_file, tr_file, exp_fmt, exp_n, exp_seed in AUTHORITATIVE_SUITE3_NRA_SPECS:
        expected_by_id[did] = (suite, pol_file, tr_file, exp_fmt, exp_n, exp_seed, None)
    for did, suite, pol_file, tr_file, n, gen_fn in SCALE_SPECS:
        p = repo_root / tr_file
        expected_by_id[did] = (
            suite,
            pol_file,
            tr_file,
            infer_format(suite, p),
            n,
            manifest_seed if type(manifest_seed) is int else None,
            gen_fn,
        )
    for did, suite, pol_file, tr_file, n in NRA_BATCH_SCALE_SPECS:
        p = repo_root / tr_file
        expected_by_id[did] = (
            suite,
            pol_file,
            tr_file,
            infer_format(suite, p),
            n,
            manifest_seed if type(manifest_seed) is int else None,
            None,
        )

    if len(expected_by_id) != 71:
        print(f"FAIL [internal]: expected 71 authoritative datasets, got {len(expected_by_id)}", file=sys.stderr)
        return 1

    if manifest.get("total_files") != len(datasets) or len(datasets) != len(expected_by_id):
        print(
            f"FAIL [total_files]: header total_files={manifest.get('total_files')}, "
            f"len(datasets)={len(datasets)}, expected={len(expected_by_id)}",
            file=sys.stderr,
        )
        errors += 1

    seen_ids: set[str] = set()
    seen_paths: set[str] = set()
    actual_total_bytes = 0

    for idx, e in enumerate(datasets):
        if not isinstance(e, dict):
            print(f"FAIL [schema]: datasets[{idx}] is not an object", file=sys.stderr)
            errors += 1
            continue
        did = e.get("id")
        rel_path = e.get("trace_file")
        if not isinstance(did, str) or not did:
            print(f"FAIL [schema]: datasets[{idx}] missing non-empty id", file=sys.stderr)
            errors += 1
            continue
        if did in seen_ids:
            print(f"FAIL [duplicate_id]: duplicate dataset id `{did}`", file=sys.stderr)
            errors += 1
        seen_ids.add(did)

        if not isinstance(rel_path, str) or not rel_path:
            print(f"FAIL [schema]: datasets[{idx}] (`{did}`) missing trace_file", file=sys.stderr)
            errors += 1
            continue
        if rel_path in seen_paths:
            print(f"FAIL [duplicate_path]: duplicate trace_file `{rel_path}`", file=sys.stderr)
            errors += 1
        seen_paths.add(rel_path)

        exp = expected_by_id.get(did)
        if exp is None:
            print(f"FAIL [unexpected_id]: unknown dataset id `{did}`", file=sys.stderr)
            errors += 1
            continue

        exp_suite, exp_pol, exp_tr, exp_fmt, exp_n, exp_seed, gen_fn = exp
        if (
            e.get("suite") != exp_suite
            or e.get("policy_file") != exp_pol
            or rel_path != exp_tr
            or e.get("format") != exp_fmt
            or e.get("num_events") != exp_n
            or e.get("seed") != exp_seed
        ):
            print(
                f"FAIL [metadata_mismatch]: id=`{did}` "
                f"got=(suite={e.get('suite')!r}, policy={e.get('policy_file')!r}, "
                f"trace={rel_path!r}, fmt={e.get('format')!r}, n={e.get('num_events')!r}, seed={e.get('seed')!r}) "
                f"!= expected=({exp_suite!r}, {exp_pol!r}, {exp_tr!r}, {exp_fmt!r}, {exp_n!r}, {exp_seed!r})",
                file=sys.stderr,
            )
            errors += 1

        if not _validate_policy_json_file(repo_root, exp_pol, policy_cache):
            print(f"FAIL [policy_file]: missing/empty/invalid policy JSON `{exp_pol}` for `{did}`", file=sys.stderr)
            errors += 1
            continue

        p = repo_root / rel_path
        if not p.exists():
            print(f"FAIL [missing]: {rel_path}", file=sys.stderr)
            errors += 1
            continue
        actual_sha = sha256_file(p)
        actual_bytes = p.stat().st_size
        actual_total_bytes += actual_bytes
        try:
            actual_events = count_events(p)
        except (OSError, ValueError) as exc:
            print(f"FAIL [invalid_trace]: `{rel_path}` failed JSON parse/count: {exc}", file=sys.stderr)
            errors += 1
            continue
        if actual_sha != e.get("sha256") or actual_bytes != e.get("bytes") or actual_events != e.get("num_events"):
            print(
                f"FAIL [mismatch]: {rel_path} "
                f"(sha={actual_sha[:12]}.. vs {str(e.get('sha256', ''))[:12]}.., "
                f"bytes={actual_bytes} vs {e.get('bytes')}, events={actual_events} vs {e.get('num_events')})",
                file=sys.stderr,
            )
            errors += 1

        if gen_fn is not None and type(manifest_seed) is int:
            gen_sha, gen_bytes = sha256_generated_jsonl(exp_n, gen_fn, manifest_seed)
            if gen_sha != actual_sha or gen_sha != e.get("sha256") or gen_bytes != actual_bytes:
                print(
                    f"FAIL [generator_mismatch]: id=`{did}` ({rel_path}) "
                    f"generated=(sha={gen_sha[:12]}.., bytes={gen_bytes}) "
                    f"vs disk=(sha={actual_sha[:12]}.., bytes={actual_bytes}) "
                    f"vs entry_sha={str(e.get('sha256', ''))[:12]}..",
                    file=sys.stderr,
                )
                errors += 1

    missing_ids = sorted(set(expected_by_id.keys()) - seen_ids)
    if missing_ids:
        print(f"FAIL [missing_expected_ids]: {missing_ids}", file=sys.stderr)
        errors += 1
    extra_ids = sorted(seen_ids - set(expected_by_id.keys()))
    if extra_ids:
        print(f"FAIL [unexpected_ids]: {extra_ids}", file=sys.stderr)
        errors += 1

    if actual_total_bytes != manifest.get("total_bytes"):
        print(
            f"FAIL [total_bytes]: recomputed {actual_total_bytes} != header total_bytes={manifest.get('total_bytes')}",
            file=sys.stderr,
        )
        errors += 1

    if errors:
        print(f"Verification FAILED with {errors} error(s).", file=sys.stderr)
        return 1
    print(
        f"Verification PASSED: {len(datasets)} datasets, "
        f"{actual_total_bytes / (1024 * 1024):.2f} MiB ({actual_total_bytes} bytes) recomputed from disk.",
        flush=True,
    )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Materialize & verify CAV Section 5 benchmark datasets")
    parser.add_argument("--seed", type=int, default=DEFAULT_SEED)
    parser.add_argument("--verify", action="store_true", help="Verify SHA-256 and line counts against DATASET_MANIFEST.json")
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    if args.verify:
        return verify_manifest(repo_root)

    for did, _suite, _pol_file, tr_file, n, gen_fn in SCALE_SPECS:
        out_path = repo_root / tr_file
        write_jsonl(out_path, n, gen_fn, args.seed)
        print(f"Generated {tr_file} ({n:,} events, {out_path.stat().st_size:,} bytes)", flush=True)

    for did, _suite, _pol_file, tr_file, n in NRA_BATCH_SCALE_SPECS:
        out_path = repo_root / tr_file
        write_nra_batch_json(out_path, n, args.seed)
        print(f"Generated {tr_file} ({n:,} formulas, {out_path.stat().st_size:,} bytes)", flush=True)

    manifest = build_manifest(repo_root, args.seed)
    manifest_path = repo_root / "benchmarks" / "traces" / "DATASET_MANIFEST.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(
        f"Wrote {manifest_path} ({manifest['total_files']} datasets, {manifest['total_bytes'] / (1024 * 1024):.2f} MiB)",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
