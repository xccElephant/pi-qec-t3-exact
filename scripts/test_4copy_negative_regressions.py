#!/usr/bin/env python3
"""
Pure-Python-stdlib negative regression suite for the 4-copy (2,2) verifier
(`scripts/verify_4copy_n35_n36.py`).

Verifies unconditionally (zero `assert` statements, safe under `python3 -O` and
`python3 -I`) that:
  1. The explicit 7-qubit permutation-invariant code (n=7, t=1) exists and
     satisfies all weight-<=2 Knill-Laflamme conditions in exact rational
     arithmetic.
  2. The crafted n=7, t=1, L_cap=4 forged certificate (with empty S_blocks and
     identity Q_blocks) is REJECTED by `verify_4copy_n35_n36.py` under both
     `python3 -I` and `python3 -O` (and `python3 -I -O`).
  3. Tampered n=18, t=2 certificates (empty S_blocks, missing single S_block,
     duplicate S_block, wrong S_block dimension, mismatched kl4 arrays,
     duplicate Q_block, and outer parameter mismatch) are all REJECTED under
     both `python3 -I` and `python3 -O`.
  4. The genuine n=18, t=2 control certificate PASSES under both `python3 -I`
     and `python3 -O`.
"""
import ast
import copy
import gzip
import json
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_DIR = SCRIPT_DIR.parent
VERIFIER = SCRIPT_DIR / "verify_4copy_n35_n36.py"
CTRL_CERT = REPO_DIR / "certificates" / "exact_rational_4copy_cert_n18_t2.json.gz"

sys.path.insert(0, str(SCRIPT_DIR))
from verify_n37_existence import pauli_dicke_matrix_element


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def verify_n7_t1_code_exists_exact() -> None:
    """
    Exact rational check that the 7-qubit PI code
      |c0> = sqrt(3/10)|D^7_0> + sqrt(7/10)|D^7_5>,
      |c1> = sqrt(7/10)|D^7_2> - sqrt(3/10)|D^7_7>
    is orthonormal and satisfies <c0|P|c0> == <c1|P|c1> and <c0|P|c1> == 0
    for all 10 Pauli weight classes with wt(P) <= 2.

    Every product of amplitudes divided by sqrt(C(7,u)*C(7,v)) is exact rational
    because C(7,0)=C(7,7)=1 and C(7,2)=C(7,5)=21.
    """
    # Map (u, v) -> exact rational coefficient c_u * c_v / sqrt(C(7,u) * C(7,v))
    c0_pairs = {
        (0, 0): Fraction(3, 10),
        (5, 5): Fraction(1, 30),
        (0, 5): Fraction(1, 10),
        (5, 0): Fraction(1, 10),
    }
    c1_pairs = {
        (2, 2): Fraction(1, 30),
        (7, 7): Fraction(3, 10),
        (2, 7): Fraction(-1, 10),
        (7, 2): Fraction(-1, 10),
    }
    c01_pairs = {
        (0, 2): Fraction(1, 10),
        (0, 7): Fraction(-3, 10),
        (5, 2): Fraction(1, 30),
        (5, 7): Fraction(-1, 10),
    }

    # Orthonormality check (I^7 corresponds to wx=wy=wz=0):
    n0 = sum(coeff * pauli_dicke_matrix_element(7, 0, 0, 0, u, v)[1] for (u, v), coeff in c0_pairs.items())
    n1 = sum(coeff * pauli_dicke_matrix_element(7, 0, 0, 0, u, v)[1] for (u, v), coeff in c1_pairs.items())
    ip = sum(coeff * pauli_dicke_matrix_element(7, 0, 0, 0, u, v)[1] for (u, v), coeff in c01_pairs.items())
    _require(n0 == Fraction(1), f"<c0|c0> = {n0} != 1")
    _require(n1 == Fraction(1), f"<c1|c1> = {n1} != 1")
    _require(ip == Fraction(0), f"<c0|c1> = {ip} != 0")

    n_classes = 0
    for wx in range(3):
        for wy in range(3 - wx):
            for wz in range(3 - wx - wy):
                n_classes += 1
                v00 = sum(
                    coeff * pauli_dicke_matrix_element(7, wx, wy, wz, u, v)[1]
                    for (u, v), coeff in c0_pairs.items()
                )
                v11 = sum(
                    coeff * pauli_dicke_matrix_element(7, wx, wy, wz, u, v)[1]
                    for (u, v), coeff in c1_pairs.items()
                )
                v01 = sum(
                    coeff * pauli_dicke_matrix_element(7, wx, wy, wz, u, v)[1]
                    for (u, v), coeff in c01_pairs.items()
                )
                _require(v00 == v11, f"n=7,t=1 code failed diagonal KL at {(wx, wy, wz)}: {v00} != {v11}")
                _require(v01 == 0, f"n=7,t=1 code failed off-diagonal KL at {(wx, wy, wz)}: {v01} != 0")
    _require(n_classes == 10, f"Expected 10 weight-<=2 Pauli classes, got {n_classes}")
    print("[PASS] Exact algebraic check: n=7, t=1 Dicke code exists and satisfies all 10 weight-<=2 Pauli KL classes.", flush=True)


def _write_gz_json(path: Path, obj: dict) -> None:
    path.write_bytes(gzip.compress(json.dumps(obj).encode("utf-8")))


def _run_verifier(py_flags: list[str], extra_args: list[str]) -> subprocess.CompletedProcess:
    cmd = [sys.executable, *py_flags, str(VERIFIER), *extra_args]
    return subprocess.run(cmd, capture_output=True, text=True)


def _build_forged_n7_cert() -> dict:
    n, t = 7, 1
    am = [0, 2, 4, 6]
    cert = {
        "n": n,
        "t": t,
        "L_cap": 4,
        "b_Q_half": 0,
        "b_S_half": 0,
        "b_y": 0,
        "b_R": 0,
        "y_tr_m": "-1/1",
        "y_tr_p": "0/1",
        "y_det": ["0/1", "0/1"],
        "y_m": ["-1/1"] * 4,
        "lam": ["0/1"] * 28,
        "kl4_meta": [],
        "kl4_y_ints": [],
        "S_blocks": [],
        "Q_blocks": [],
    }
    for K in range(13):
        m = sum(abs(a - b) <= K <= a + b for a in am for b in am)
        cert["Q_blocks"].append(
            {
                "K": K,
                "m": m,
                "Q_upper_ints": [int(i == j) for i in range(m) for j in range(i, m)],
                "L_lower_ints": [0] * (m * (m + 1) // 2),
            }
        )
    return cert


def verify_zero_assert_nodes() -> None:
    """Prove via AST inspection that no verifier script uses Python `assert` (immune to `-O`)."""
    verifiers = [
        SCRIPT_DIR / "verify_scalar_lp_13_32.py",
        SCRIPT_DIR / "verify_3copy_n33_n34.py",
        SCRIPT_DIR / "verify_4copy_n35_n36.py",
        SCRIPT_DIR / "verify_n37_existence.py",
        SCRIPT_DIR / "verify_all.py",
    ]
    for path in verifiers:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        _require(len(asserts) == 0, f"{path.name} contains ast.Assert at lines {asserts}")
    print(f"[PASS] AST audit: 0 `assert` statements across all {len(verifiers)} verifier scripts.", flush=True)


def run_negative_regressions() -> None:
    verify_zero_assert_nodes()
    verify_n7_t1_code_exists_exact()

    with gzip.open(CTRL_CERT, "rt", encoding="utf-8") as f:
        ctrl_base = json.load(f)

    flag_sets = [["-I"], ["-O"], ["-I", "-O"]]

    with tempfile.TemporaryDirectory(prefix="piqec_neg_") as tmp:
        tmp_dir = Path(tmp)

        cases: list[tuple[str, list[str]]] = []

        # 1. Crafted n=7, t=1 counterexample (C03)
        p_n7 = tmp_dir / "forged_n7_t1.json.gz"
        _write_gz_json(p_n7, _build_forged_n7_cert())
        cases.append(("crafted_n7_t1_empty_S_blocks", [str(p_n7)]))

        # 2. Stripped n=18 control (empty S_blocks & kl4)
        c_empty_s = copy.deepcopy(ctrl_base)
        c_empty_s["S_blocks"] = []
        c_empty_s["kl4_meta"] = []
        c_empty_s["kl4_y_ints"] = []
        p_empty_s = tmp_dir / "n18_empty_S.json.gz"
        _write_gz_json(p_empty_s, c_empty_s)
        cases.append(("n18_empty_S_blocks", [str(p_empty_s)]))

        # 3. Single missing S_block
        c_miss_s = copy.deepcopy(ctrl_base)
        c_miss_s["S_blocks"].pop()
        p_miss_s = tmp_dir / "n18_missing_one_S.json.gz"
        _write_gz_json(p_miss_s, c_miss_s)
        cases.append(("n18_missing_single_S_block", [str(p_miss_s)]))

        # 4. Duplicate S_block preserving list length
        c_dup_s = copy.deepcopy(ctrl_base)
        c_dup_s["S_blocks"][-1] = copy.deepcopy(c_dup_s["S_blocks"][0])
        p_dup_s = tmp_dir / "n18_duplicate_S.json.gz"
        _write_gz_json(p_dup_s, c_dup_s)
        cases.append(("n18_duplicate_S_block", [str(p_dup_s)]))

        # 5. Truncated S_block dimension d
        c_dim_s = copy.deepcopy(ctrl_base)
        blk0 = c_dim_s["S_blocks"][0]
        new_d = blk0["d"] - 1
        blk0["d"] = new_d
        blk0["R_seed_ints"] = [row[:new_d] for row in blk0["R_seed_ints"]]
        blk0["L_lower_ints"] = blk0["L_lower_ints"][: new_d * (new_d + 1) // 2]
        p_dim_s = tmp_dir / "n18_wrong_S_dim.json.gz"
        _write_gz_json(p_dim_s, c_dim_s)
        cases.append(("n18_truncated_S_dim", [str(p_dim_s)]))

        # 6. Mismatched kl4_meta / kl4_y_ints lengths
        c_kl_len = copy.deepcopy(ctrl_base)
        c_kl_len["kl4_y_ints"].pop()
        p_kl_len = tmp_dir / "n18_kl4_len_mismatch.json.gz"
        _write_gz_json(p_kl_len, c_kl_len)
        cases.append(("n18_kl4_length_mismatch", [str(p_kl_len)]))

        # 7. Duplicate Q_block preserving list length
        c_dup_q = copy.deepcopy(ctrl_base)
        c_dup_q["Q_blocks"][-1] = copy.deepcopy(c_dup_q["Q_blocks"][0])
        p_dup_q = tmp_dir / "n18_duplicate_Q.json.gz"
        _write_gz_json(p_dup_q, c_dup_q)
        cases.append(("n18_duplicate_Q_block", [str(p_dup_q)]))

        # 8. Outer parameter binding mismatch (passing n=18 cert when n=35 expected)
        cases.append(
            (
                "outer_param_mismatch_n18_as_n35",
                ["--expected-n", "35", "--expected-t", "3", "--expected-L-cap", "12", str(CTRL_CERT)],
            )
        )

        for name, extra_args in cases:
            for flags in flag_sets:
                res = _run_verifier(flags, extra_args)
                flag_str = " ".join(flags)
                _require(
                    res.returncode != 0,
                    f"SECURITY FAILURE: negative case '{name}' unexpectedly PASSED under `python3 {flag_str}`!\n"
                    f"stdout:\n{res.stdout}\nstderr:\n{res.stderr}",
                )
                err_line = (res.stderr.strip().splitlines() or [""])[-1]
                print(f"[PASS] Rejected '{name}' under `python3 {flag_str}` (rc={res.returncode}): {err_line}", flush=True)

        # 9. Positive control: valid n=18, t=2 certificate must PASS under both -I and -O
        for flags in (["-I"], ["-O"]):
            res = _run_verifier(flags, ["--control"])
            flag_str = " ".join(flags)
            _require(
                res.returncode == 0,
                f"Positive control --control FAILED under `python3 {flag_str}` (rc={res.returncode}):\n"
                f"stdout:\n{res.stdout}\nstderr:\n{res.stderr}",
            )
            print(f"[PASS] Genuine n=18, t=2 control PASSED under `python3 {flag_str}` (rc=0).", flush=True)

    print("[ALL NEGATIVE & CONTROL REGRESSION TESTS PASSED]", flush=True)


if __name__ == "__main__":
    run_negative_regressions()
