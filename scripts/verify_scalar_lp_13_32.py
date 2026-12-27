#!/usr/bin/env python3
"""
Pure-Python-stdlib zero-float verifier for exact rational SU(2) scalar Farkas LP
certificates excluding permutation-invariant 3-error-correcting qubit codes (K = 2,
t = 3) for every physical block length n = 13, 14, ..., 32.

Dependencies: Python 3 standard library only (`gzip`, `json`, `math`, `fractions`,
`pathlib`, `time`). Zero third-party packages and zero floating-point arithmetic.
"""
import gzip
import json
import math
import time
from fractions import Fraction
from pathlib import Path


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def parse_frac(s: str) -> Fraction:
    a, b = s.split("/")
    return Fraction(int(a), int(b))


def macwilliams_matrix(n: int):
    """
    Exact rational SU(2) MacWilliams matrix:
      M_{l, a} = (-1)^{n + a + l} (2l + 1) {j j a; j j l},  j = n / 2,
    computed directly from integer factorials via Racah's 6j sum.
    """
    N = n + 1
    F = [math.factorial(k) for k in range(2 * n + 3)]
    delta2 = [Fraction(F[n - k] * F[k] * F[k], F[n + k + 1]) for k in range(N)]

    M = [[Fraction(0) for _ in range(N)] for _ in range(N)]
    for l in range(N):
        for a in range(N):
            zmin = n + max(a, l)
            zmax = min(2 * n, n + a + l)
            s = Fraction(0)
            for z in range(zmin, zmax + 1):
                den = (
                    (F[z - n - a] ** 2)
                    * (F[z - n - l] ** 2)
                    * F[2 * n - z]
                    * (F[n + a + l - z] ** 2)
                )
                term = Fraction(F[z + 1], den)
                s = s - term if (z & 1) else s + term
            sign = -1 if ((n + a + l) & 1) else 1
            M[l][a] = sign * (2 * l + 1) * delta2[a] * delta2[l] * s
    return M


def verify_scalar_lp_13_32(cert_path: Path | None = None) -> None:
    t0 = time.time()
    if cert_path is None:
        cert_path = (
            Path(__file__).resolve().parent.parent
            / "certificates"
            / "exact_rational_scalar_lp_certs_t3_n13_32.json.gz"
        )
    if cert_path.suffix == ".gz":
        with gzip.open(cert_path, "rt", encoding="utf-8") as f:
            certs = json.load(f)
    else:
        certs = json.loads(cert_path.read_text(encoding="utf-8"))

    _require(len(certs) == 20, f"Expected 20 certificates, found {len(certs)}")
    covered = set()

    for c in certs:
        n = c["n"]
        t = c["t"]
        K = c["K"]
        _require(t == 3 and K == 2, f"Unexpected parameters (n={n}, t={t}, K={K})")
        covered.add(n)
        N = n + 1
        d_err = 2 * t

        M = macwilliams_matrix(n)
        _require(sum(M[0][k] * M[k][0] for k in range(N)) == 1, f"MacWilliams involution check failed at n={n}")

        y0 = parse_frac(c["y0"])
        y1 = parse_frac(c["y1"])
        y_det = [parse_frac(s) for s in c["y_det"]]
        lam_B = [parse_frac(s) for s in c["lam_B"]]
        lam_sh = [parse_frac(s) for s in c["lam_sh"]]

        _require(len(y_det) == d_err, f"len(y_det) != {d_err} at n={n}")
        _require(len(lam_B) == N - (d_err + 1), f"len(lam_B) mismatch at n={n}")
        _require(len(lam_sh) == N, f"len(lam_sh) mismatch at n={n}")
        _require(all(v >= 0 for v in lam_B), f"Negative lam_B at n={n}")
        _require(all(v >= 0 for v in lam_sh), f"Negative lam_sh at n={n}")

        rhs = y0 * Fraction(K * K, N) + y1 * Fraction(K)
        _require(rhs < 0, f"RHS >= 0 at n={n}: {rhs}")

        for a in range(N):
            acc = (y0 if a == 0 else Fraction(0)) + y1
            for idx_l, l in enumerate(range(1, d_err + 1)):
                acc += y_det[idx_l] * (M[l][a] - (Fraction(1, K) if l == a else Fraction(0)))
            for idx_l, l in enumerate(range(d_err + 1, N)):
                acc -= lam_B[idx_l] * (M[l][a] - (Fraction(1, K) if l == a else Fraction(0)))
            sign_a = 1 if (a % 2 == 0) else -1
            for l in range(N):
                acc -= lam_sh[l] * M[l][a] * sign_a
            _require(acc >= 0, f"Dual slack coefficient {a} < 0 at n={n}: {acc}")

    _require(covered == set(range(13, 33)), f"Incomplete length coverage: {sorted(covered)}")
    dt = time.time() - t0
    print(
        f"[PASS] Scalar SU(2) Farkas LP (n = 13..32, t = 3): all 20 exact rational "
        f"certificates verified with zero floats in {dt:.2f}s.",
        flush=True,
    )


if __name__ == "__main__":
    verify_scalar_lp_13_32()
