#!/usr/bin/env python3
"""
Master pure-Python-stdlib verification entrypoint for n_min^PI(3) = 37.

Modes:
  python3 scripts/verify_all.py             # Full verification of all n = 13..37 (~29 min serial)
  python3 scripts/verify_all.py --parallel  # Full verification running n=35 & n=36 in parallel (~16 min)
  python3 scripts/verify_all.py --fast      # Fast verification (~35s): n=13..32, n=33,34, n=37,
                                            # plus full 4-copy verifier check on n=18 (t=2 control)
                                            # and structural integrity checks on n=35,36 certs.
"""
import argparse
import concurrent.futures
import gzip
import json
import sys
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
CERT_DIR = SCRIPT_DIR.parent / "certificates"
sys.path.insert(0, str(SCRIPT_DIR))

from verify_scalar_lp_13_32 import verify_scalar_lp_13_32
from verify_3copy_n33_n34 import verify_3copy_cert
from verify_4copy_n35_n36 import expected_22_sector_dims, verify_exact_rational_4copy_cert
from verify_n37_existence import verify_banach_krawczyk_cert, verify_pauli_q_span


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _verify_4copy_worker(cert_path_str: str, expected_n: int, expected_t: int, expected_L_cap: int) -> dict:
    return verify_exact_rational_4copy_cert(
        Path(cert_path_str),
        check_pi_idempotent=True,
        expected_n=expected_n,
        expected_t=expected_t,
        expected_L_cap=expected_L_cap,
    )


def _check_4copy_cert_integrity(cert_path: Path, expected_n: int, expected_t: int = 3, expected_L_cap: int = 12) -> None:
    with gzip.open(cert_path, "rt", encoding="utf-8") as f:
        cert = json.load(f)
    _require(isinstance(cert, dict), f"{cert_path.name}: root must be a dict")
    _require(
        cert.get("n") == expected_n and cert.get("t") == expected_t and cert.get("L_cap") == expected_L_cap,
        f"{cert_path.name}: parameter mismatch (got n={cert.get('n')}, t={cert.get('t')}, L_cap={cert.get('L_cap')})",
    )
    kl4_meta = cert.get("kl4_meta")
    kl4_y_ints = cert.get("kl4_y_ints")
    _require(
        isinstance(kl4_meta, list) and isinstance(kl4_y_ints, list) and len(kl4_meta) == len(kl4_y_ints) > 16000,
        f"{cert_path.name}: invalid kl4_meta / kl4_y_ints lengths",
    )
    A_minus = [a for a in range(expected_n + 1) if (expected_n - a) % 2 == 1]
    expected_Q_K = {
        K
        for K in range(2 * max(A_minus) + 1)
        if any(abs(a - b) <= K <= a + b for a in A_minus for b in A_minus)
    }
    expected_S_dims = expected_22_sector_dims(expected_n)
    q_blocks = cert.get("Q_blocks")
    s_blocks = cert.get("S_blocks")
    _require(isinstance(q_blocks, list) and len(q_blocks) == len(expected_Q_K), f"{cert_path.name}: Q_blocks count mismatch")
    _require({b["K"] for b in q_blocks} == expected_Q_K, f"{cert_path.name}: Q_blocks spin set mismatch")
    _require(isinstance(s_blocks, list) and len(s_blocks) == len(expected_S_dims), f"{cert_path.name}: S_blocks count mismatch")
    _require({b["K"]: b["d"] for b in s_blocks} == expected_S_dims, f"{cert_path.name}: S_blocks spin/dim mismatch")
    print(
        f"[PASS] Integrity check ({cert_path.name}): n={cert['n']}, t={cert['t']}, L<={cert['L_cap']}, "
        f"kl4={len(kl4_y_ints)}, Q_blocks={len(q_blocks)}, S_blocks={len(s_blocks)} "
        f"(tot S dim={sum(expected_S_dims.values())}).",
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description="Verify exact rational certificates for n_min^PI(3) = 37.")
    parser.add_argument(
        "--fast",
        action="store_true",
        help="Run fast verification (~35s): n=13..34, n=37, n=18 4-copy control, and n=35,36 cert integrity.",
    )
    parser.add_argument(
        "--parallel",
        action="store_true",
        help="Run the n=35 and n=36 4-copy verifications concurrently in two subprocesses (~16 min).",
    )
    args = parser.parse_args()

    t0 = time.time()
    print("=== Step 1/4: Scalar SU(2) Farkas LP certificates (n = 13..32) ===", flush=True)
    verify_scalar_lp_13_32(CERT_DIR / "exact_rational_scalar_lp_certs_t3_n13_32.json.gz")

    print("\n=== Step 2/4: 3-Copy SU(2)+PPT LDL^T certificates (n = 33, 34) ===", flush=True)
    verify_3copy_cert(CERT_DIR / "exact_ldlt_cert_n33_t3.json.gz", expected_n=33, expected_t=3, expected_K=2)
    verify_3copy_cert(CERT_DIR / "exact_ldlt_cert_n34_t3.json.gz", expected_n=34, expected_t=3, expected_K=2)

    print("\n=== Step 3/4: Existence & Pauli Q-span certificates (n = 37) ===", flush=True)
    verify_banach_krawczyk_cert(CERT_DIR / "exact_rational_cert_n37_t3_compact.json.gz")
    verify_banach_krawczyk_cert(CERT_DIR / "exact_rational_cert_n37_t3.json.gz")
    n_classes = verify_pauli_q_span(37, 3)
    print(f"[PASS] Exact Pauli Q-span verified across all {n_classes} weight-<=6 Pauli classes.", flush=True)

    print("\n=== Step 4/4: 4-Copy (2,2) + L<=12 KL + Theta_34 certificates ===", flush=True)
    c18 = CERT_DIR / "exact_rational_4copy_cert_n18_t2.json.gz"
    c35 = CERT_DIR / "exact_rational_4copy_cert_n35_t3.json.gz"
    c36 = CERT_DIR / "exact_rational_4copy_cert_n36_t3.json.gz"

    if args.fast:
        verify_exact_rational_4copy_cert(
            c18, check_pi_idempotent=True, expected_n=18, expected_t=2, expected_L_cap=8
        )
        _check_4copy_cert_integrity(c35, 35, 3, 12)
        _check_4copy_cert_integrity(c36, 36, 3, 12)
        print(
            f"\n[FAST VERIFICATION COMPLETE in {time.time() - t0:.2f}s] "
            f"Run without --fast (or with --parallel) to replay full n=35 and n=36 exact 4-copy proofs.",
            flush=True,
        )
    elif args.parallel:
        with concurrent.futures.ProcessPoolExecutor(max_workers=2) as pool:
            futs = [
                pool.submit(_verify_4copy_worker, str(c35), 35, 3, 12),
                pool.submit(_verify_4copy_worker, str(c36), 36, 3, 12),
            ]
            for fut in futs:
                fut.result()
        print(
            f"\n[FULL VERIFICATION COMPLETE in {time.time() - t0:.2f}s] "
            f"All exact rational certificates for n = 13..37 passed with zero floats.",
            flush=True,
        )
    else:
        verify_exact_rational_4copy_cert(
            c35, check_pi_idempotent=True, expected_n=35, expected_t=3, expected_L_cap=12
        )
        verify_exact_rational_4copy_cert(
            c36, check_pi_idempotent=True, expected_n=36, expected_t=3, expected_L_cap=12
        )
        print(
            f"\n[FULL VERIFICATION COMPLETE in {time.time() - t0:.2f}s] "
            f"All exact rational certificates for n = 13..37 passed with zero floats.",
            flush=True,
        )


if __name__ == "__main__":
    main()
