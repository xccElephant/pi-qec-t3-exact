#!/usr/bin/env python3
"""
Pure-Python-stdlib zero-float exact rational verifier for 4-copy (2,2) pure-state
wedge^2(range(P)) + L <= 4t KL + 2-vs-2 PPT Theta_34 certificates at n = 35 and n = 36
(t = 3, L <= 12) as well as the t = 2 control certificate at n = 18 (L <= 8).

Dependencies: Python 3 standard library only (`argparse`, `fractions`, `functools`,
`gzip`, `json`, `math`, `pathlib`, `time`). Zero third-party packages and zero
floating-point arithmetic anywhere in verification.

Regenerates every Racah 6j, 9j, F'_{23,K}, idempotent Pi'_K, basis V_K = Pi'_K R_K,
KL4 rational coefficient, MacWilliams f_{la}/M_{la}, and 2-vs-2 partial time reversal
T^{rat} purely from integer factorials, and verifies:
  1. y^T b = y_tr_m + 3 * y_tr_p < 0 (exact Fraction)
  2. Every scalar multiplier lam_i >= 0 (exact Fraction)
  3. Exact scalar stationarity: stat_v[a] == 0 identically for all a = 0..n
  4. Exact idempotency and rank of Pi'_K: Tr(Pi'_K) == d_K and Pi'_K^2 == Pi'_K
  5. Every PPT dual block Q_K satisfies Q_K = L_Q L_Q^T + R_Q with R_Q strictly
     diagonally dominant in exact integer arithmetic (=> Q_K strictly positive definite)
  6. Every (2,2) seed slack block S_K = V_K^T ((C_Z + C_Z^T)/2) V_K satisfies
     S_K = L_S L_S^T + R_S with R_S strictly diagonally dominant in exact integer
     arithmetic (=> S_K strictly positive definite and im(V_K) == im(Pi'_K))
"""
import argparse
import gzip
import json
import math
import time
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


_FACT = [math.factorial(k) for k in range(301)]


def _fact(k: int) -> int:
    return _FACT[k] if k < len(_FACT) else math.factorial(k)


def _tri2(a2: int, b2: int, c2: int) -> bool:
    return (
        a2 >= 0
        and b2 >= 0
        and c2 >= 0
        and ((a2 + b2 + c2) & 1) == 0
        and a2 + b2 >= c2
        and a2 + c2 >= b2
        and b2 + c2 >= a2
    )


@lru_cache(maxsize=500000)
def _d2(a2: int, b2: int, c2: int) -> Fraction:
    if not _tri2(a2, b2, c2):
        return Fraction(0)
    return Fraction(
        _fact((a2 + b2 - c2) // 2) * _fact((a2 - b2 + c2) // 2) * _fact((-a2 + b2 + c2) // 2),
        _fact((a2 + b2 + c2) // 2 + 1),
    )


@lru_cache(maxsize=500000)
def _srac(j1: int, j2: int, j3: int, j4: int, j5: int, j6: int) -> Fraction:
    if not (_tri2(j1, j2, j3) and _tri2(j1, j5, j6) and _tri2(j4, j2, j6) and _tri2(j4, j5, j3)):
        return Fraction(0)
    a1 = (j1 + j2 + j3) // 2
    a2 = (j1 + j5 + j6) // 2
    a3 = (j4 + j2 + j6) // 2
    a4 = (j4 + j5 + j3) // 2
    b1 = (j1 + j2 + j4 + j5) // 2
    b2 = (j2 + j3 + j5 + j6) // 2
    b3 = (j3 + j1 + j6 + j4) // 2
    zlo = max(a1, a2, a3, a4)
    zhi = min(b1, b2, b3)
    if zlo > zhi:
        return Fraction(0)
    s = Fraction(0)
    for z in range(zlo, zhi + 1):
        den = (
            _fact(z - a1)
            * _fact(z - a2)
            * _fact(z - a3)
            * _fact(z - a4)
            * _fact(b1 - z)
            * _fact(b2 - z)
            * _fact(b3 - z)
        )
        t = Fraction(_fact(z + 1), den)
        s = s - t if (z & 1) else s + t
    return s


@lru_cache(maxsize=500000)
def _s9j(j1: int, j2: int, j3: int, j4: int, j5: int, j6: int, j7: int, j8: int, j9: int) -> Fraction:
    if not (
        _tri2(j1, j2, j3)
        and _tri2(j4, j5, j6)
        and _tri2(j7, j8, j9)
        and _tri2(j1, j4, j7)
        and _tri2(j2, j5, j8)
        and _tri2(j3, j6, j9)
    ):
        return Fraction(0)
    xlo = max(abs(j1 - j9), abs(j4 - j8), abs(j2 - j6))
    xhi = min(j1 + j9, j4 + j8, j2 + j6)
    if xlo > xhi or ((xlo + j1 + j9) & 1) != 0:
        return Fraction(0)
    s = Fraction(0)
    for x2 in range(xlo, xhi + 1, 2):
        s1 = _srac(j1, j4, j7, j8, j9, x2)
        if s1 == 0:
            continue
        s2 = _srac(j2, j5, j8, j4, x2, j6)
        if s2 == 0:
            continue
        s3 = _srac(j3, j6, j9, x2, j1, j2)
        if s3 == 0:
            continue
        t = (x2 + 1) * _d2(j1, j9, x2) * _d2(j4, j8, x2) * _d2(j2, j6, x2) * s1 * s2 * s3
        s = s - t if (x2 & 1) else s + t
    return s


def _dyadic_qd(t_sq: Fraction):
    bl = t_sq.numerator.bit_length() - t_sq.denominator.bit_length()
    m = -(bl // 2)
    q = Fraction(1 << m, 1) if m >= 0 else Fraction(1, 1 << (-m))
    d = t_sq * q * q
    while d < 1:
        q *= 2
        d *= 4
    while d >= 4:
        q /= 2
        d /= 4
    assert 1 <= d < 4
    return q, d


def _parse_frac(s: str) -> Fraction:
    a, b = s.split("/")
    return Fraction(int(a), int(b))


def _mat_frac_to_int(M):
    den = 1
    for row in M:
        for v in row:
            if v != 0:
                den = math.lcm(den, v.denominator)
    M_int = [[v.numerator * (den // v.denominator) if v != 0 else 0 for v in row] for row in M]
    return M_int, den


def _int_matmul(A, B):
    r = len(A)
    k = len(B)
    c = len(B[0]) if k else 0
    BT = [[B[p][j] for p in range(k)] for j in range(c)]
    out = [[0] * c for _ in range(r)]
    for i in range(r):
        Ai = A[i]
        nz_i = [(p, Ai[p]) for p in range(k) if Ai[p] != 0]
        if not nz_i:
            continue
        oi = out[i]
        for j in range(c):
            BTj = BT[j]
            acc = 0
            for p, aip in nz_i:
                bpj = BTj[p]
                if bpj != 0:
                    acc += aip * bpj
            oi[j] = acc
    return out


def _int_matmul_AT_B(A, B):
    k = len(A)
    r = len(A[0]) if k else 0
    AT = [[A[p][i] for p in range(k)] for i in range(r)]
    return _int_matmul(AT, B)


def verify_exact_rational_4copy_cert(cert_path: Path, check_pi_idempotent: bool = True) -> dict:
    t0 = time.time()
    print(f"========================================================================", flush=True)
    print(f"PURE-STDLIB ZERO-FLOAT VERIFICATION: {cert_path.name}", flush=True)
    print(f"========================================================================", flush=True)

    with gzip.open(cert_path, "rt", encoding="utf-8") as f:
        cert = json.load(f)

    n = cert["n"]
    t = cert["t"]
    L_cap = cert["L_cap"]
    N = n + 1
    d_err = 2 * t
    b_Q_half = cert["b_Q_half"]
    b_S_half = cert["b_S_half"]
    b_y = cert["b_y"]
    b_R = cert["b_R"]

    A_minus = [a for a in range(N) if (n - a) % 2 == 1]
    A_minus_set = set(A_minus)
    A_plus = [a for a in range(N) if (n - a) % 2 == 0]
    max_K = 2 * max(A_minus)

    y_tr_m = _parse_frac(cert["y_tr_m"])
    y_tr_p = _parse_frac(cert["y_tr_p"])
    y_det = [_parse_frac(s) for s in cert["y_det"]]
    y_m = [_parse_frac(s) for s in cert["y_m"]]
    lam = [_parse_frac(s) for s in cert["lam"]]

    assert len(y_det) == d_err and len(y_m) == len(A_minus)
    yb = y_tr_m + 3 * y_tr_p
    assert yb < 0, f"y^T b >= 0: {yb}"
    assert all(v >= 0 for v in lam), "Negative scalar multiplier lam"

    f_mat = [[Fraction(0)] * N for _ in range(N)]
    M_mat = [[Fraction(0)] * N for _ in range(N)]
    for l in range(N):
        dl2 = _d2(n, n, 2 * l)
        sl = -1 if (l & 1) else 1
        for a in range(N):
            sr = _srac(n, n, 2 * a, n, n, 2 * l)
            if sr != 0:
                sna = -1 if ((n + a) & 1) else 1
                fv = sna * (2 * l + 1) * _d2(n, n, 2 * a) * dl2 * sr
                f_mat[l][a] = fv
                M_mat[l][a] = sl * fv

    Mf_minus = [
        [sum(M_mat[l][k] * f_mat[k][a] for k in range(N)) - f_mat[l][a] / Fraction(2) for a in range(N)]
        for l in range(N)
    ]
    Msh_f = [
        [sum(M_mat[l][k] * (-1 if (k & 1) else 1) * f_mat[k][a] for k in range(N)) for a in range(N)]
        for l in range(N)
    ]

    n_ineq_v = N
    n_ineq_A = N - 1
    n_ineq_B = N - 1 - d_err
    assert len(lam) == n_ineq_v + n_ineq_A + n_ineq_B + N
    for a in range(N):
        acc = (-y_m[A_minus.index(a)] + y_tr_m) if a in A_minus_set else y_tr_p
        for l in range(1, d_err + 1):
            acc += Mf_minus[l][a] * y_det[l - 1]
        acc -= lam[a]
        p = n_ineq_v
        for i_l, l in enumerate(range(1, N)):
            acc -= f_mat[l][a] * lam[p + i_l]
        p += n_ineq_A
        for i_l, l in enumerate(range(d_err + 1, N)):
            acc -= Mf_minus[l][a] * lam[p + i_l]
        p += n_ineq_B
        for l in range(N):
            acc -= Msh_f[l][a] * lam[p + l]
        assert acc == Fraction(0), f"stat_v[{a}] != 0: {acc}"
    print(
        f"  [1] Exact scalar check passed ({time.time()-t0:.2f}s): y^T b < 0, "
        f"all {len(lam)} lam >= 0, stat_v[0..{n}] == 0/1 identically.",
        flush=True,
    )

    t_q = time.time()
    K_all = []
    pairs_minus = {}
    pairs_plus = {}
    for K in range(max_K + 1):
        pm = [(a, b) for a in A_minus for b in A_minus if abs(a - b) <= K <= a + b]
        if pm:
            K_all.append(K)
            pairs_minus[K] = pm
            pairs_plus[K] = [(ap, bp) for ap in A_plus for bp in A_plus if abs(ap - bp) <= K <= ap + bp]

    assert len(cert["Q_blocks"]) == len(K_all)
    Q_ints_by_K = {}
    tot_Q_piv = 0
    min_Q_sdd_int = None
    scale_Q = 1 << (2 * b_Q_half)

    for blk in cert["Q_blocks"]:
        K = blk["K"]
        m = blk["m"]
        assert m == len(pairs_minus[K])
        Q_int = [[0] * m for _ in range(m)]
        idx = 0
        q_up = blk["Q_upper_ints"]
        for r in range(m):
            for c in range(r, m):
                v = q_up[idx]
                Q_int[r][c] = Q_int[c][r] = v
                idx += 1
        assert idx == len(q_up)

        L_int = [[0] * m for _ in range(m)]
        idx = 0
        l_lo = blk["L_lower_ints"]
        for r in range(m):
            for c in range(r + 1):
                L_int[r][c] = l_lo[idx]
                idx += 1
        assert idx == len(l_lo)

        for i in range(m):
            Li = L_int[i]
            R_ii = Q_int[i][i] - sum(Li[k] * Li[k] for k in range(i + 1))
            assert R_ii > 0, f"Q_{K} R_ii <= 0 at row {i}"
            off_sum = 0
            for j in range(m):
                if j == i:
                    continue
                Lj = L_int[j]
                km = i if i < j else j
                off_sum += abs(Q_int[i][j] - sum(Li[k] * Lj[k] for k in range(km + 1)))
            marg = R_ii - off_sum
            assert marg > 0, f"Q_{K} not strictly diag dominant at row {i}: marg={marg}"
            if min_Q_sdd_int is None or marg < min_Q_sdd_int:
                min_Q_sdd_int = marg
        Q_ints_by_K[K] = Q_int
        tot_Q_piv += m

    print(
        f"  [2] All {len(K_all)} Q_K blocks ({tot_Q_piv} pivots) verified exact int L_Q L_Q^T + SDD "
        f"in {time.time()-t_q:.2f}s (min SDD margin = {min_Q_sdd_int}/{scale_Q} > 0).",
        flush=True,
    )

    t_cz = time.time()
    q_map, d_map, tsq_map = {}, {}, {}
    for K in K_all:
        for a, b in pairs_minus[K] + pairs_plus[K]:
            if (K, a, b) in q_map:
                continue
            aa, bb = (a, b) if a <= b else (b, a)
            if (K, aa, bb) in q_map:
                q_map[(K, a, b)] = q_map[(K, aa, bb)]
                d_map[(K, a, b)] = d_map[(K, aa, bb)]
                tsq_map[(K, a, b)] = tsq_map[(K, aa, bb)]
            else:
                tsq = (
                    Fraction((2 * a + 1) * (2 * b + 1))
                    * _d2(n, n, 2 * a)
                    * _d2(n, n, 2 * b)
                    * _d2(2 * a, 2 * b, 2 * K)
                )
                qv, dv = _dyadic_qd(tsq)
                tsq_map[(K, a, b)] = tsq
                q_map[(K, a, b)] = qv
                d_map[(K, a, b)] = dv

    pm_idx = {K: {p: i for i, p in enumerate(pairs_minus[K])} for K in K_all}
    C_Z = {K: [[Fraction(0)] * len(pairs_minus[K]) for _ in range(len(pairs_minus[K]))] for K in K_all}

    for K in K_all:
        for idx, (a, b) in enumerate(pairs_minus[K]):
            C_Z[K][idx][idx] += y_m[A_minus.index(a)] * (2 * K + 1) * d_map[(K, a, b)]

    scale_y = 1 << b_y
    kl_by_Laap = {}
    for meta, y_int in zip(cert["kl4_meta"], cert["kl4_y_ints"]):
        l1, l2, L, a, ap, ds_str = meta
        assert 0 <= l1 <= d_err and 0 <= l2 <= d_err and abs(l1 - l2) <= L <= min(L_cap, l1 + l2)
        assert a in A_minus_set and ap in A_plus and abs(a - ap) <= L <= a + ap
        w = Fraction(y_int, scale_y) * _parse_frac(ds_str)
        kl_by_Laap.setdefault((L, a, ap), []).append((l1, l2, w))

    W_Laap = {}
    for (L, a, ap), lst in kl_by_Laap.items():
        d_bbp = {}
        for b in A_minus:
            for bp in A_plus:
                if abs(b - bp) > L or L > b + bp:
                    continue
                acc = Fraction(0)
                for l1, l2, w in lst:
                    s9 = _s9j(n, n, 2 * b, n, n, 2 * bp, 2 * l1, 2 * l2, 2 * L)
                    if s9 != 0:
                        acc += w * s9
                if acc != 0:
                    pref = (
                        (2 * b + 1)
                        * (2 * bp + 1)
                        * _d2(n, n, 2 * b)
                        * _d2(n, n, 2 * bp)
                        * _d2(2 * b, 2 * bp, 2 * L)
                    )
                    d_bbp[(b, bp)] = acc * pref
        if d_bbp:
            W_Laap[(L, a, ap)] = d_bbp
    print(
        f"  [3a] Exact rational KL4 (l1,l2)-contraction done in {time.time()-t_cz:.2f}s "
        f"({len(W_Laap)} active (L,a,ap) groups).",
        flush=True,
    )

    t_klb = time.time()
    S_K_set = {blk["K"] for blk in cert["S_blocks"]}
    for K in K_all:
        if K not in S_K_set:
            continue
        pp = pairs_plus[K]
        pm = pairs_minus[K]
        if not pp:
            continue
        G_Z = [[Fraction(0)] * len(pm) for _ in range(len(pp))]
        pp_by_ap = {}
        for ri, (ap, bp) in enumerate(pp):
            pp_by_ap.setdefault(ap, []).append((bp, ri))
        pm_by_a = {}
        for ci, (a, b) in enumerate(pm):
            pm_by_a.setdefault(a, []).append((b, ci))
        for (L, a, ap), d_bbp in W_Laap.items():
            if ap not in pp_by_ap or a not in pm_by_a:
                continue
            for bp, ri in pp_by_ap[ap]:
                d2_apbpK = _d2(2 * ap, 2 * bp, 2 * K)
                q_apbp = q_map[(K, ap, bp)]
                for b, ci in pm_by_a[a]:
                    w_val = d_bbp.get((b, bp))
                    if w_val is None:
                        continue
                    s6 = _srac(2 * ap, 2 * bp, 2 * K, 2 * b, 2 * a, 2 * L)
                    if s6 == 0:
                        continue
                    sgn = -1 if ((a + bp + K) & 1) else 1
                    A_val = (
                        sgn
                        * (2 * K + 1)
                        * q_apbp
                        * q_map[(K, a, b)]
                        * d2_apbpK
                        * _d2(2 * a, 2 * b, 2 * K)
                        * s6
                    )
                    G_Z[ri][ci] += A_val * w_val

        F_pm = [
            [
                (q_map[(K, a, b)] / q_map[(K, ap, bp)])
                * tsq_map[(K, a, b)]
                * _s9j(n, n, 2 * a, n, n, 2 * b, 2 * ap, 2 * bp, 2 * K)
                for (a, b) in pm
            ]
            for (ap, bp) in pp
        ]

        F_int, dF = _mat_frac_to_int(F_pm)
        G_int, dG = _mat_frac_to_int(G_Z)
        P_int = _int_matmul_AT_B(F_int, G_int)
        den_FG = dF * dG
        CZ_K = C_Z[K]
        m = len(pm)
        for r in range(m):
            CZr = CZ_K[r]
            Pr = P_int[r]
            for c in range(m):
                if Pr[c] != 0:
                    CZr[c] += Fraction(Pr[c], den_FG)
    print(f"  [3b] Exact rational KL4 F'_23 pullback done in {time.time()-t_klb:.2f}s.", flush=True)

    t_th = time.time()
    n_am = len(A_minus)
    for ia, a in enumerate(A_minus):
        for ic in range(ia, n_am):
            c = A_minus[ic]
            for ib, b in enumerate(A_minus):
                for idd, d in enumerate(A_minus):
                    if a == c and ib > idd:
                        continue
                    K_lo = max(abs(a - b), abs(c - d))
                    K_hi = min(a + b, c + d)
                    Kp_lo = max(abs(a - d), abs(c - b))
                    Kp_hi = min(a + d, c + b)
                    L_lo = max(abs(a - c), abs(b - d))
                    L_hi = min(a + c, b + d)
                    if K_lo > K_hi or Kp_lo > Kp_hi or L_lo > L_hi:
                        continue
                    Ks = [K for K in range(K_lo, K_hi + 1) if K in Q_ints_by_K]
                    Kps = [Kp for Kp in range(Kp_lo, Kp_hi + 1) if Kp in S_K_set]
                    if not Ks or not Kps:
                        continue

                    q_sc = []
                    any_q = False
                    for K in Ks:
                        qi = Q_ints_by_K[K][pm_idx[K][(a, b)]][pm_idx[K][(c, d)]]
                        if qi != 0:
                            any_q = True
                            val = Fraction(-qi if (K & 1) else qi, scale_Q) / (
                                q_map[(K, a, b)] * q_map[(K, c, d)]
                            )
                            q_sc.append(val)
                        else:
                            q_sc.append(Fraction(0))
                    if not any_q:
                        continue

                    Ls = list(range(L_lo, L_hi + 1))
                    u_L = []
                    for L in Ls:
                        acc = Fraction(0)
                        for iK, K in enumerate(Ks):
                            qv = q_sc[iK]
                            if qv != 0:
                                s1 = _srac(2 * a, 2 * b, 2 * K, 2 * d, 2 * c, 2 * L)
                                if s1 != 0:
                                    acc += qv * s1
                        if acc != 0:
                            wL = (
                                (-1 if (L & 1) else 1)
                                * (2 * L + 1)
                                * _d2(2 * a, 2 * c, 2 * L)
                                * _d2(2 * b, 2 * d, 2 * L)
                            )
                            u_L.append(acc * wL)
                        else:
                            u_L.append(Fraction(0))

                    do_mirror = (a, b) != (c, d) and (a < c or (a == c and ib < idd))
                    for Kp in Kps:
                        acc = Fraction(0)
                        for iL, L in enumerate(Ls):
                            uv = u_L[iL]
                            if uv != 0:
                                s2 = _srac(2 * a, 2 * d, 2 * Kp, 2 * b, 2 * c, 2 * L)
                                if s2 != 0:
                                    acc += uv * s2
                        if acc != 0:
                            pref = (
                                (-1 if (Kp & 1) else 1)
                                * (2 * Kp + 1)
                                * q_map[(Kp, a, d)]
                                * q_map[(Kp, c, b)]
                                * _d2(2 * a, 2 * d, 2 * Kp)
                                * _d2(2 * b, 2 * c, 2 * Kp)
                            )
                            delta_val = acc * pref
                            r_ad = pm_idx[Kp][(a, d)]
                            c_cb = pm_idx[Kp][(c, b)]
                            C_Z[Kp][r_ad][c_cb] -= delta_val
                            if do_mirror:
                                C_Z[Kp][c_cb][r_ad] -= delta_val

    print(f"  [3c] Exact rational factored Theta_34 pullback done in {time.time()-t_th:.2f}s.", flush=True)

    t_s = time.time()
    scale_R = 1 << b_R
    scale_S = 1 << (2 * b_S_half)
    tot_S_piv = 0
    min_S_sdd_frac = None

    for blk in cert["S_blocks"]:
        K = blk["K"]
        m = blk["m"]
        d = blk["d"]
        pm = pairs_minus[K]
        assert m == len(pm)
        F_mm = [
            [
                (q_map[(K, a, b)] / q_map[(K, ap, bp)])
                * tsq_map[(K, a, b)]
                * _s9j(n, n, 2 * a, n, n, 2 * b, 2 * ap, 2 * bp, 2 * K)
                for (a, b) in pm
            ]
            for (ap, bp) in pm
        ]
        sgn_K = Fraction(-1 if (K & 1) else 1)
        one_third = Fraction(1, 3)
        Pi = [[Fraction(0)] * m for _ in range(m)]
        for c_i, (a, b) in enumerate(pm):
            c_sw = pm_idx[K][(b, a)]
            for r_i in range(m):
                v1 = F_mm[r_i][c_i] + (Fraction(1) if r_i == c_i else Fraction(0))
                v2 = F_mm[r_i][c_sw] + (Fraction(1) if r_i == c_sw else Fraction(0))
                Pi[r_i][c_i] = one_third * (v1 + sgn_K * v2)

        tr_Pi = sum(Pi[i][i] for i in range(m))
        assert tr_Pi == Fraction(d), f"Tr(Pi'_{K}) = {tr_Pi} != {d}"

        Pi_int, dPi = _mat_frac_to_int(Pi)
        if check_pi_idempotent:
            Pi2_int = _int_matmul(Pi_int, Pi_int)
            for i in range(m):
                for j in range(m):
                    assert Pi2_int[i][j] == dPi * Pi_int[i][j], f"Pi'_{K}^2 != Pi'_{K} at ({i},{j})"

        R_int = blk["R_seed_ints"]
        V_int = _int_matmul(Pi_int, R_int)
        den_V = dPi * scale_R

        CZ_K = C_Z[K]
        CZ_sym = [[(CZ_K[i][j] + CZ_K[j][i]) / Fraction(2) for j in range(m)] for i in range(m)]
        CZ_int, dCZ = _mat_frac_to_int(CZ_sym)

        tmp_int = _int_matmul(CZ_int, V_int)
        S_int = _int_matmul_AT_B(V_int, tmp_int)
        den_S = den_V * den_V * dCZ

        L_int = [[0] * d for _ in range(d)]
        idx = 0
        l_lo = blk["L_lower_ints"]
        for r in range(d):
            for c in range(r + 1):
                L_int[r][c] = l_lo[idx]
                idx += 1
        assert idx == len(l_lo)

        for i in range(d):
            Li = L_int[i]
            ll_ii = sum(Li[k] * Li[k] for k in range(i + 1))
            R_ii = S_int[i][i] * scale_S - ll_ii * den_S
            assert R_ii > 0, f"S_{K} R_ii <= 0 at row {i}"
            off_sum = 0
            for j in range(d):
                if j == i:
                    continue
                Lj = L_int[j]
                km = i if i < j else j
                ll_ij = sum(Li[k] * Lj[k] for k in range(km + 1))
                off_sum += abs(S_int[i][j] * scale_S - ll_ij * den_S)
            marg = R_ii - off_sum
            assert marg > 0, f"S_{K} not strictly diag dominant at row {i}"
            m_frac = Fraction(marg, den_S * scale_S)
            if min_S_sdd_frac is None or m_frac < min_S_sdd_frac:
                min_S_sdd_frac = m_frac
        tot_S_piv += d

    dt = time.time() - t0
    print(
        f"  [4] All {len(cert['S_blocks'])} S_K blocks ({tot_S_piv} pivots) verified exact int L_S L_S^T + SDD "
        f"in {time.time()-t_s:.2f}s (min SDD margin > 0).",
        flush=True,
    )
    print(f"[PASS] 4-Copy (2,2) Exact Rational (n = {n}, t = {t}, L <= {L_cap}): verified in {dt:.2f}s.", flush=True)
    return {
        "n": n,
        "t": t,
        "L_cap": L_cap,
        "n_lam": len(lam),
        "n_kl4_nonzero": len(cert["kl4_y_ints"]),
        "n_Q_blocks": len(K_all),
        "tot_Q_pivots": tot_Q_piv,
        "n_S_blocks": len(cert["S_blocks"]),
        "tot_S_pivots": tot_S_piv,
        "wall_time_s": round(dt, 2),
    }


def main():
    parser = argparse.ArgumentParser(description="Pure-stdlib exact rational 4-copy (2,2) certificate verifier.")
    parser.add_argument("certs", nargs="*", help="Explicit .json.gz certificate paths to verify.")
    parser.add_argument("--control", action="store_true", help="Verify the fast t=2, n=18 control certificate (~13s).")
    parser.add_argument("--n35", action="store_true", help="Verify n=35, t=3 certificate (~13 min).")
    parser.add_argument("--n36", action="store_true", help="Verify n=36, t=3 certificate (~16 min).")
    args = parser.parse_args()

    cert_dir = Path(__file__).resolve().parent.parent / "certificates"
    paths = [Path(p) for p in args.certs]
    if args.control:
        paths.append(cert_dir / "exact_rational_4copy_cert_n18_t2.json.gz")
    if args.n35:
        paths.append(cert_dir / "exact_rational_4copy_cert_n35_t3.json.gz")
    if args.n36:
        paths.append(cert_dir / "exact_rational_4copy_cert_n36_t3.json.gz")
    if not paths:
        paths = [
            cert_dir / "exact_rational_4copy_cert_n35_t3.json.gz",
            cert_dir / "exact_rational_4copy_cert_n36_t3.json.gz",
        ]

    for p in paths:
        verify_exact_rational_4copy_cert(p, check_pi_idempotent=True)


if __name__ == "__main__":
    main()
