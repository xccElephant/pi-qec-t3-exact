#!/usr/bin/env python3
"""
Pure-Python-stdlib zero-float existence verifier for the 3-error-correcting
permutation-invariant qubit code at n = 37 (t = 3, K = 2).

Dependencies: Python 3 standard library only (`gzip`, `json`, `math`, `fractions`,
`pathlib`, `time`). Zero third-party packages and zero floating-point arithmetic.

Performs two independent exact checks:
  1. Replays both the compact 24/16-bit and high-precision 60/40-bit exact rational
     certificates for the 19x19 integer-coefficient Pollatsek-Ruskai quadratic system,
     verifying all five exact rational Banach contraction and Krawczyk interval-Newton
     inequalities (proving existence of a unique exact real root z* in B_inf(z0, r)).
  2. Independently computes computational-basis Dicke matrix elements <D^37_u|P|D^37_v>
     for every weight-<= 6 Pauli class P = X^{w_X} Y^{w_Y} Z^{w_Z} I^{37-w} (84 classes)
     and proves via exact Gaussian elimination over Q that every Knill-Laflamme
     condition <c0|P|c0> - <c1|P|c1> = 0 and <c0|P|c1> = 0 lies in the Q-span of
     the 18 certified Pollatsek-Ruskai quadratic equations.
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


def pauli_dicke_matrix_element(n: int, wx: int, wy: int, wz: int, u: int, v: int):
    """
    Exact computational-basis matrix element:
      <D^n_u | X^{wx} Y^{wy} Z^{wz} I^{n-w} | D^n_v>
        = i^{wy} * exact_int_numerator / sqrt(C(n, u) * C(n, v)),
    where X|b>=|1-b>, Y|b>=i(-1)^b|1-b>, Z|b>=(-1)^b|b>.
    Returns (wy % 4, exact_int_numerator).
    """
    w = wx + wy + wz
    wi = n - w
    if (wx + wy + v - u) % 2 != 0:
        return (wy % 4, 0)
    s = (wx + wy + v - u) // 2
    if s < 0 or s > wx + wy:
        return (wy % 4, 0)
    rem = v - s
    if rem < 0 or rem > wz + wi:
        return (wy % 4, 0)

    sum_xy = 0
    for kx in range(max(0, s - wy), min(wx, s) + 1):
        ky = s - kx
        term = math.comb(wx, kx) * math.comb(wy, ky)
        sum_xy = sum_xy - term if (ky & 1) else sum_xy + term

    sum_zi = 0
    for kz in range(max(0, rem - wi), min(wz, rem) + 1):
        ki = rem - kz
        term = math.comb(wz, kz) * math.comb(wi, ki)
        sum_zi = sum_zi - term if (kz & 1) else sum_zi + term

    return (wy % 4, sum_xy * sum_zi)


def verify_pauli_q_span(n: int = 37, t: int = 3) -> int:
    """Prove by exact Gaussian elimination over Q that all weight <= 2t Pauli KL forms
    lie in the Q-span of the 3t(t+1)/2 Pollatsek-Ruskai C3 and C2 equations."""
    m = (n + 1) // 2
    d_err = 2 * t

    def comb0(N: int, k: int) -> int:
        return math.comb(N, k) if 0 <= k <= N else 0

    pr_forms = []
    for a in range(d_err + 1):
        for b in range(a, d_err + 1):
            if (b - a) % 2 == 0 and a + b < d_err:
                mat = [[0] * m for _ in range(m)]
                sh = (b - a) // 2
                for k in range(m):
                    k2 = k + sh
                    if 0 <= k2 < m:
                        c = comb0(n - d_err, 2 * k - a) - comb0(n - d_err, 2 * k - (d_err - b))
                        mat[k][k2] += c
                        mat[k2][k] += c
                pr_forms.append((f"C3_{a}_{b}", mat))

    for a in range(d_err + 1):
        for b in range(d_err + 1):
            if (b - a) % 2 == 1 and (a, b) <= (d_err - b, d_err - a):
                mat = [[0] * m for _ in range(m)]
                for k in range(m):
                    j2 = 2 * k - a + b
                    k2 = (n - j2) // 2
                    if 0 <= k2 < m:
                        c = comb0(n - d_err, 2 * k - a)
                        mat[k][k2] += c
                        mat[k2][k] += c
                pr_forms.append((f"C2_{a}_{b}", mat))

    def flatten_sym(mat):
        return [Fraction(mat[i][j]) for i in range(m) for j in range(i, m)]

    basis = []
    for lbl, mat in pr_forms:
        row = flatten_sym(mat)
        for pcol, brow in basis:
            if row[pcol] != 0:
                fac = row[pcol]
                row = [row[c] - fac * brow[c] for c in range(len(row))]
        pcol = next((c for c, val in enumerate(row) if val != 0), None)
        _require(pcol is not None, f"PR form {lbl} linearly dependent")
        inv = Fraction(1) / row[pcol]
        basis.append((pcol, [val * inv for val in row]))

    def in_span(mat) -> bool:
        row = flatten_sym(mat)
        for pcol, brow in basis:
            if row[pcol] != 0:
                fac = row[pcol]
                row = [row[c] - fac * brow[c] for c in range(len(row))]
        return all(val == 0 for val in row)

    n_classes = 0
    for wx in range(d_err + 1):
        for wy in range(d_err + 1 - wx):
            for wz in range(d_err + 1 - wx - wy):
                n_classes += 1
                mat_diag = [[0] * m for _ in range(m)]
                mat_off = [[0] * m for _ in range(m)]
                for k1 in range(m):
                    for k2 in range(m):
                        _, c00 = pauli_dicke_matrix_element(n, wx, wy, wz, 2 * k1, 2 * k2)
                        _, c11 = pauli_dicke_matrix_element(n, wx, wy, wz, n - 2 * k1, n - 2 * k2)
                        diff = c00 - c11
                        if diff != 0:
                            mat_diag[k1][k2] += diff
                            mat_diag[k2][k1] += diff
                        _, c01 = pauli_dicke_matrix_element(n, wx, wy, wz, 2 * k1, n - 2 * k2)
                        if c01 != 0:
                            mat_off[k1][k2] += c01
                            mat_off[k2][k1] += c01
                _require(in_span(mat_diag), f"Failed Q-span for <c0|P|c0>-<c1|P|c1> at {(wx, wy, wz)}")
                _require(in_span(mat_off), f"Failed Q-span for <c0|P|c1> at {(wx, wy, wz)}")

    return n_classes


def verify_banach_krawczyk_cert(cert_path: Path) -> None:
    if cert_path.suffix == ".gz":
        with gzip.open(cert_path, "rt", encoding="utf-8") as f:
            cert = json.load(f)
    else:
        cert = json.loads(cert_path.read_text(encoding="utf-8"))

    n, t, m = cert["n"], cert["t"], cert["m"]
    _require((n, t, m) == (37, 3, 19), f"Unexpected certificate parameters {(n, t, m)}")
    d_err = 2 * t
    p_shifts = cert["p_shifts"]
    z0 = [Fraction(v, 1 << cert["z0_bits"]) for v in cert["z0_ints"]]
    C = [[Fraction(cert["C_ints"][i][j], 1 << cert["C_bits"]) for j in range(m)] for i in range(m)]
    r = Fraction(cert["r_num"], cert["r_den"])

    def comb0(N: int, k: int) -> int:
        return math.comb(N, k) if 0 <= k <= N else 0

    A_exact = []
    rhs_exact = []

    A_norm = [[Fraction(0) for _ in range(m)] for _ in range(m)]
    for k in range(m):
        A_norm[k][k] = Fraction(2 * math.comb(n, 2 * k), 1 << (2 * p_shifts[k]))
    A_exact.append(A_norm)
    rhs_exact.append(Fraction(2))

    for a in range(d_err + 1):
        for b in range(a, d_err + 1):
            if (b - a) % 2 == 0 and a + b < d_err:
                mat = [[Fraction(0) for _ in range(m)] for _ in range(m)]
                sh = (b - a) // 2
                for k in range(m):
                    k2 = k + sh
                    if 0 <= k2 < m:
                        c = comb0(n - d_err, 2 * k - a) - comb0(n - d_err, 2 * k - (d_err - b))
                        val = Fraction(c, 1 << (p_shifts[k] + p_shifts[k2]))
                        mat[k][k2] += val
                        mat[k2][k] += val
                A_exact.append(mat)
                rhs_exact.append(Fraction(0))

    for a in range(d_err + 1):
        for b in range(d_err + 1):
            if (b - a) % 2 == 1 and (a, b) <= (d_err - b, d_err - a):
                mat = [[Fraction(0) for _ in range(m)] for _ in range(m)]
                for k in range(m):
                    j2 = 2 * k - a + b
                    k2 = (n - j2) // 2
                    if 0 <= k2 < m:
                        c = comb0(n - d_err, 2 * k - a)
                        val = Fraction(c, 1 << (p_shifts[k] + p_shifts[k2]))
                        mat[k][k2] += val
                        mat[k2][k] += val
                A_exact.append(mat)
                rhs_exact.append(Fraction(0))

    _require(len(A_exact) == m, f"Expected {m} equations, got {len(A_exact)}")

    F0 = []
    J0 = []
    for i in range(m):
        Az = [sum(A_exact[i][a][b] * z0[b] for b in range(m)) for a in range(m)]
        F0.append(sum(z0[a] * Az[a] for a in range(m)) - rhs_exact[i])
        J0.append([2 * Az[a] for a in range(m)])

    CF0 = [sum(C[i][j] * F0[j] for j in range(m)) for i in range(m)]
    eta = max(abs(v) for v in CF0)
    E = [
        [(Fraction(1) if i == k else Fraction(0)) - sum(C[i][j] * J0[j][k] for j in range(m)) for k in range(m)]
        for i in range(m)
    ]
    delta = max(sum(abs(E[i][k]) for k in range(m)) for i in range(m))

    K2 = Fraction(0)
    krawczyk_inf = Fraction(0)
    krawczyk_rad_max = Fraction(0)
    for i in range(m):
        m_i_sum = Fraction(0)
        row_l1_kraw = Fraction(0)
        for a in range(m):
            row_a_sum = Fraction(0)
            for b in range(m):
                v = sum(C[i][j] * A_exact[j][a][b] for j in range(m))
                row_a_sum += abs(v)
            m_i_sum += row_a_sum
            row_l1_kraw += abs(E[i][a]) + 2 * r * row_a_sum
        if m_i_sum > K2:
            K2 = m_i_sum
        if row_l1_kraw > krawczyk_inf:
            krawczyk_inf = row_l1_kraw
        rad_i = abs(CF0[i]) + row_l1_kraw * r
        if rad_i > krawczyk_rad_max:
            krawczyk_rad_max = rad_i

    _require(delta < 1, f"delta >= 1: {delta}")
    _require(eta + delta * r + K2 * r * r < r, "Banach self-map inequality failed")
    _require(delta + 2 * K2 * r < 1, "Banach contraction inequality failed")
    _require(krawczyk_inf < 1, "Krawczyk contraction inequality failed")
    _require(krawczyk_rad_max < r, "Krawczyk enclosure inequality failed")
    print(
        f"[PASS] Banach/Krawczyk ({cert_path.name}, {cert['z0_bits']}/{cert['C_bits']}-bit): "
        f"all 5 exact rational inequalities verified.",
        flush=True,
    )


def main():
    t0 = time.time()
    cert_dir = Path(__file__).resolve().parent.parent / "certificates"
    verify_banach_krawczyk_cert(cert_dir / "exact_rational_cert_n37_t3_compact.json.gz")
    verify_banach_krawczyk_cert(cert_dir / "exact_rational_cert_n37_t3.json.gz")
    n_classes = verify_pauli_q_span(37, 3)
    dt = time.time() - t0
    print(
        f"[PASS] Exact Pauli Q-span (n = 37, t = 3): all {n_classes} weight-<=6 Pauli classes "
        f"lie in the Q-span of the 18 certified PR equations (total {dt:.2f}s).",
        flush=True,
    )


if __name__ == "__main__":
    main()
