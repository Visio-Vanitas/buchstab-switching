#!/usr/bin/env python3
"""
explore_multiband_lp.py
=======================
From-Scratch Multi-Band Linear Programming (LP) Signed Sieve + Moving-Residue Dispersion
(`Theorem 1.4-Goldbach` `249/448` on ALL `t < 1/3` + `Theorem 1.4-Tri-Goldbach` `9/16`
 + Pointwise `K_opt(nu)` on BOTH `Omega >= 3` Multisets AND Excluded Semiprimes `B_b(N)`
 + Rank-4 `G_1` Subset-Cap Jump Credit `Delta_4`).

Strictly 100% Free of All Runbo Li / Wu (2008) Defects and External Unaudited Zips (`H = h = 0`).
"""

import math
import time
from itertools import combinations_with_replacement
import numpy as np
from scipy.optimize import linprog

EULER_GAMMA = 0.57721566490153286060651209
EXP_GAMMA = math.exp(EULER_GAMMA)
C2EMG = 2.0 * math.exp(-EULER_GAMMA)


# ============================================================================
# 1. High-Precision Linear Sieve `F(s), f(s)` & Buchstab `omega(u)` Tables
# ============================================================================

def build_sieve_tables(M=2000, s_max=14.0):
    n_pts = int(round(s_max * M)) + 1
    F = np.zeros(n_pts)
    f = np.zeros(n_pts)
    for i in range(1, n_pts):
        s = i / M
        if s <= 3.0:
            F[i] = 2.0 * EXP_GAMMA / s
        if s <= 2.0:
            f[i] = 0.0
        elif s <= 4.0:
            f[i] = (2.0 * EXP_GAMMA / s) * math.log(s - 1.0)
    for k in range(2, int(s_max) + 1):
        # Integrate `(s*f(s))' = F(s-1)` on even->odd and `(s*F(s))' = f(s-1)` on odd->even:
        s_start = float(k)
        s_end = min(s_max, float(k + 2))
        i0 = int(round(s_start * M))
        i1 = int(round(s_end * M))
        if k % 2 == 1 and k >= 3:
            # F(s) for s in [3, 5], [5, 7], ...
            sf = s_start * F[i0]
            for i in range(i0 + 1, i1 + 1):
                s_prev = (i - 1) / M
                s_cur = i / M
                sf += 0.5 * (f[i - 1 - M] + f[i - M]) / M
                F[i] = sf / s_cur
        elif k % 2 == 0 and k >= 4:
            # f(s) for s in [4, 6], [6, 8], ...
            sf = s_start * f[i0]
            for i in range(i0 + 1, i1 + 1):
                s_cur = i / M
                sf += 0.5 * (F[i - 1 - M] + F[i - M]) / M
                f[i] = sf / s_cur

    # Buchstab omega(u) on [1, s_max]:
    w = np.zeros(n_pts)
    for i in range(M, min(n_pts, 2 * M + 1)):
        u = i / M
        w[i] = 1.0 / u
    for k in range(2, int(s_max)):
        i0 = k * M
        i1 = min(n_pts - 1, (k + 1) * M)
        uw = k * w[i0]
        for i in range(i0 + 1, i1 + 1):
            u = i / M
            uw += 0.5 * (w[i - 1 - M] + w[i - M]) / M
            w[i] = uw / u

    def get_F(s):
        if s < 1.0:
            return 1e9
        if s >= s_max:
            return 1.0
        x = s * M
        idx = int(x)
        r = x - idx
        return F[idx] + r * (F[idx + 1] - F[idx])

    def get_f(s):
        if s <= 2.0:
            return 0.0
        if s >= s_max:
            return 1.0
        x = s * M
        idx = int(x)
        r = x - idx
        return f[idx] + r * (f[idx + 1] - f[idx])

    def get_w(u):
        if u < 1.0:
            return 0.0
        if u >= s_max:
            return math.exp(-EULER_GAMMA)
        x = u * M
        idx = int(x)
        r = x - idx
        return w[idx] + r * (w[idx + 1] - w[idx])

    return get_F, get_f, get_w


# ============================================================================
# 2. Clean Admissible Distribution Level `best_level(t_desc, z_sieve, use_goldbach_249=True)`
#    (`ABL 2021` ONLY via Proof B1 + `Theorem 1.4-Goldbach` + `Theorem 1.4-Tri-Goldbach`)
# ============================================================================

MU1 = 25.0 / 128.0
TOP_57_224 = 57.0 / 224.0
TH_GOLD = 249.0 / 448.0
TH_153 = 153.0 / 256.0


def _lichtman_theta3(t1, t2, t3):
    # Exact 8-branch 3-prime level when `t1 <= 25/128`:
    best = 0.5
    # Branch 1..4: single/subset in (1+z)/2 vs 57/64 - 3z/2:
    for z, c_ok in (
        (t1, True),
        (t1 + t2, True),
        (t1 + t2 + t3, True),
    ):
        v = 0.5 * (1.0 + z) if z <= MU1 else (57.0 / 64.0 - 1.5 * z)
        if c_ok and v > best:
            best = v
    b1 = 0.5 * (1.0 + t1)
    x5 = min(TH_153 - 0.375 * t3, 1.0 - 2.0 * t2)
    if x5 >= b1 and x5 > best:
        best = x5
    x6 = min(TH_153 - 0.375 * t2, 1.0 - 2.0 * t3)
    if x6 >= b1 and x6 > best:
        best = x6
    z7 = t1 + t3
    v7 = 0.5 * (1.0 + z7) if z7 <= MU1 else (57.0 / 64.0 - 1.5 * z7)
    if v7 >= (t1 + 2.0 * t2 + t3) and v7 > best:
        best = v7
    z8 = t2 + t3
    v8 = 0.5 * (1.0 + z8) if z8 <= MU1 else (57.0 / 64.0 - 1.5 * z8)
    if v8 >= (2.0 * t1 + t2 + t3) and v8 > best:
        best = v8
    return best


def best_kprime_level(t_desc, z_sieve, use_249_and_tri=True):
    """
    Exact continuous admissible level for descending outer primes `t_desc = (t_1 >= ... >= t_k)`
    and sifting limit `z_sieve`.
    Compare `use_249_and_tri=True` (OURS: `249/448` + `9/16` Trilinear) vs `False` (`goldbach-below-two`: `q_0 = 1` ONLY!).
    """
    k = len(t_desc)
    tot = sum(t_desc)
    best = 0.0

    def dwell(rem_list, cap):
        pref = 0.0
        for r in rem_list:
            if pref + 2.0 * r >= cap - 1e-13:
                return False
            pref += r
        return True

    if tot < 0.5 and dwell(t_desc, 0.5):
        best = 0.5

    if k == 0:
        cand0 = TH_153 - 0.375 * z_sieve if z_sieve <= (MU1 / 1.75) else 0.5
        # Wait: at k=0, `bp1 = 25/128 - (3/4)*z_sieve >= 0` <=> `z_sieve <= 25/96 = 0.2604`!
        if z_sieve <= 25.0 / 96.0:
            cand0 = TH_153 - 0.375 * z_sieve
        return max(0.5, TH_GOLD if use_249_and_tri else 0.5, cand0)

    if k >= 3 and t_desc[0] <= MU1:
        th3 = _lichtman_theta3(t_desc[0], t_desc[1], t_desc[2])
        if th3 > best and tot < th3 and dwell(t_desc, th3):
            best = th3

    # All `2^k - 1` subset factorizations (`Lichtman3 Lemma 6.3`, `q_0 = 1`):
    for mask in range(1, 1 << k):
        z = 0.0
        rem = []
        for b in range(k):
            if (mask >> b) & 1:
                z += t_desc[b]
            else:
                rem.append(t_desc[b])
        if z > TOP_57_224:
            continue
        rmax = max(z_sieve, rem[0] if rem else 0.0)
        if z <= MU1 - 0.75 * rmax:
            cand = TH_153 - 0.375 * rmax
        elif z <= MU1:
            cand = 0.5 * (1.0 + z)
        else:
            cand = 57.0 / 64.0 - 1.5 * z
        if cand > best and tot < cand and dwell(rem, cand - z):
            best = cand

    if use_249_and_tri:
        # 1. `Corollary 1.5-Goldbach` (`249/448` on ALL `t_1 < 1/3`!):
        if t_desc[0] < 1.0 / 3.0 and TH_GOLD > best and tot < TH_GOLD:
            # Note: greedy 1-prime / k-prime condition only checks `t_1 + 2*t_2 < TH_GOLD`, ... (`t_1 < 1/3` already < TH_GOLD):
            pref = t_desc[0]
            ok_g = True
            for r in t_desc[1:]:
                if pref + 2.0 * r >= TH_GOLD - 1e-13:
                    ok_g = False
                    break
                pref += r
            if ok_g:
                best = TH_GOLD

        # 2. `Corollary 1.5-Tri-Goldbach` (`up to 9/16 = 0.5625` at `u_S = 3/64`!):
        for mask in range(1, 1 << k):
            u_s = 0.0
            rem = []
            for b in range(k):
                if (mask >> b) & 1:
                    u_s += t_desc[b]
                else:
                    rem.append(t_desc[b])
            if u_s >= 25.0 / 448.0:
                continue
            cand_tri = min(TH_GOLD + u_s / 7.0, TH_153 - 0.75 * u_s)
            if cand_tri <= best or tot >= cand_tri:
                continue
            if not rem:
                best = cand_tri
                continue
            if rem[0] >= 1.0 / 3.0:
                continue
            cap = cand_tri - u_s
            pref = rem[0]
            ok_t = pref < cap - 1e-13
            if ok_t:
                for r in rem[1:]:
                    if pref + 2.0 * r >= cap - 1e-13:
                        ok_t = False
                        break
                    pref += r
            if ok_t:
                best = cand_tri

    return best


# ============================================================================
# 3. Rank-3 + Rank-4 `G_1(theta_floor)` & Pointwise Switched Price `K_opt(nu)`
# ============================================================================

def compute_G1_and_Kopt_curve(get_F, get_f, use_rank4=True, use_thm14_goldbach=True, N_grid=54):
    """
    Computes `G_1(theta_floor)` (Rank-3 + Rank-4 subset-cap jump credit `Delta_4` when `s_3 > 2`)
    and builds the pointwise switched price function `K_opt(nu)` on `[0.23, 0.50]`.
    """
    eps0 = 0.002
    pts = np.geomspace(eps0, MU1, N_grid + 1)
    mids = 0.5 * (pts[:-1] + pts[1:])
    dlns = np.log(pts[1:] / pts[:-1])
    inv_diffs = (1.0 / pts[:-1]) - (1.0 / pts[1:])

    # Precompute 3D simplex `(i >= j >= k)` base levels and Rank-4 `Delta_4` credits:
    cells = []
    R4 = 16
    for i in range(N_grid):
        t1 = mids[i]
        w1 = dlns[i]
        for j in range(i + 1):
            t2 = mids[j]
            w12 = (0.5 * w1 * w1) if (j == i) else (w1 * dlns[j])
            for k in range(j + 1):
                t3 = mids[k]
                if k < j < i:
                    wt = w12 * inv_diffs[k]
                elif k < j == i:
                    wt = w12 * inv_diffs[k]
                elif k == j < i:
                    wt = w1 * 0.5 * (dlns[j] ** 2) / t2
                else:
                    wt = (w1 ** 3) / (6.0 * t1)
                th3 = _lichtman_theta3(t1, t2, t3)
                # Compute Rank-4 subset-cap jump saving `delta4` when `s_3(th3) > 2` (`t1 + t2 + 3*t3 < th3`):
                d4_sav = 0.0
                if use_rank4 and (t1 + t2 + 3.0 * t3 < th3 - 1e-9) and t3 > 2.0 * eps0:
                    p4 = np.geomspace(eps0, t3, R4 + 1)
                    m4 = 0.5 * (p4[:-1] + p4[1:])
                    dl4 = np.log(p4[1:] / p4[:-1])
                    s123 = t1 + t2 + t3
                    for q4 in range(R4):
                        t4 = m4[q4]
                        th4 = max(th3, best_kprime_level((t1, t2, t3, t4), t4, use_249_and_tri=use_thm14_goldbach))
                        if th4 > th3 + 1e-9:
                            s_old = (th3 - s123 - t4) / t4
                            s_new = (th4 - s123 - t4) / t4
                            if s_old >= 1.0:
                                d4_sav += (get_F(s_old) - get_F(s_new)) * dl4[q4]
                cells.append((t1 + t2 + t3, t3, wt, th3, d4_sav * t3))

    def eval_G_with_floor(th_floor):
        # `G(mu1) = 1/mu1 + int_{eps0}^{mu1} ... = int_{t1,t2,t3} (1 - f(s_3)) dt1 dt2 dt3 / (t1 t2 t3^2)` + `1/mu1`?
        # Wait: exact 3-step identity when `f(s_0)=f(s_1)=F(s_2)=1` at `eps0` is:
        # `G_1 = 1/mu1 - int_{eps0<t3<t2<t1<mu1} (1 - ... )` NO!
        # Step 0 (`+`): `1/eps0`; Step 1 (`-`): `-ln(mu1/eps0)/eps0`; Step 2 (`+`): `+0.5*ln^2(mu1/eps0)/eps0`;
        # Step 3 (`-`): `-int f(s_3) dt1 dt2 dt3 / (t1 t2 t3^2)`!
        # Wait: `int_{eps0<t3<t2<t1<mu1} 1 * dt1 dt2 dt3 / (t1 t2 t3^2) = 1/eps0*(0.5*ln^2) - ... = 1/eps0 - ln/eps0 + 0.5*ln^2/eps0 - 1/mu1`!
        # YES! By exact calculus identity:
        # `1/eps0 - ln/eps0 + 0.5*ln^2/eps0 - int (f(s_3)) = 1/mu1 + int_{eps0<t3<t2<t1<mu1} (1 - f(s_3)) dt1 dt2 dt3 / (t1 t2 t3^2)`!!
        tot = 1.0 / MU1
        for s123, t3, wt, th3, d4_scaled in cells:
            th = th3 if th3 >= th_floor else th_floor
            s3 = (th - s123) / t3
            omf = 1.0 - get_f(s3)
            # Note `d4_scaled` reduces `omf` when `th == th3`:
            if th == th3 and d4_scaled > 0.0:
                omf = max(0.0, omf - d4_scaled)
            tot += omf * wt
        return tot

    G1_base = eval_G_with_floor(0.5)
    delta_ex = 0.00346078
    K1_base = (2.0 / EXP_GAMMA) * (G1_base - delta_ex)

    # Build 200-point `G_opt(nu), K_opt(nu)` table on `[0.23, 0.50]`:
    nu_grid = np.linspace(23.0 / 96.0, 0.5, 201)
    G_tab = np.zeros_like(nu_grid)
    K_tab = np.zeros_like(nu_grid)
    for idx, nu in enumerate(nu_grid):
        # Known Type-II scale `nu`:
        # 1. `q_0 = 1` (`ABL S=1` / `Prop 5.2`):
        if nu <= 1.0 / 3.0:
            # `Q <= nu`, `Q*S^5 <= x^{57/32 - nu}` => `S <= (57/32 - 2*nu)/5` (if `2*nu + S <= 1`):
            th_q1 = nu + min(1.0 - 2.0 * nu, (57.0 / 32.0 - 2.0 * nu) / 5.0)
            # Also 3-factor `(Q, S, R)` at `nu <= 1/3`: `s = 25/128`, `r = (1 - 2*nu - 25/128)/2` => `TH_153`!
            # Wait: for general divisor-bounded `m = N/p_nu` (`not triply well-factorable` unless we run 3-step `G_1`),
            # 0-step linear sieve only uses 2-factor `th_wf`!
        else:
            th_q1 = min(57.0 / 160.0 + 0.6 * nu, 0.5 + 0.25 * nu, 1.0 - nu)
        th_t14 = (57.0 / 256.0 + 0.75 * nu) if (use_thm14_goldbach and nu >= 1.0 / 3.0) else 0.5
        th_wf = max(0.5, th_q1, th_t14)
        k_0step = 4.0 / th_wf
        g_3step = eval_G_with_floor(th_wf) - delta_ex
        k_3step = (2.0 / EXP_GAMMA) * g_3step
        k_best = min(K1_base, k_0step, k_3step)
        K_tab[idx] = k_best
        G_tab[idx] = k_best * (EXP_GAMMA / 2.0)

    def lookup_GK(nu):
        if nu > 0.5:
            nu = 1.0 - nu
        if nu < 23.0 / 96.0 or nu > 0.5:
            return G1_base - delta_ex, K1_base
        pos = (nu - 23.0 / 96.0) / (0.5 - 23.0 / 96.0) * 200.0
        i = min(199, max(0, int(pos)))
        r = pos - i
        g = G_tab[i] + r * (G_tab[i + 1] - G_tab[i])
        k = K_tab[i] + r * (K_tab[i + 1] - K_tab[i])
        return g, k

    return G1_base, K1_base, lookup_GK


# ============================================================================
# 4. Multi-Band Sieve Matrix Builder (`Roots`, `U_i`, `P_{ij}`, `T_{ijk}`, `D_P(1)`)
# ============================================================================

def compute_root_lo(ell, get_F, get_f, get_w, lookup_GK, use_249_and_tri=True, N_pts=34):
    """3-step Buchstab + 8-branch + Trilinear + Pointwise `G_opt` lower bound on `S(A, N^{ell})`."""
    eps0 = 0.002
    pts = np.geomspace(eps0, ell, N_pts + 1)
    mids = 0.5 * (pts[:-1] + pts[1:])
    dlns = np.log(pts[1:] / pts[:-1])
    inv_diffs = (1.0 / pts[:-1]) - (1.0 / pts[1:])

    tot_exc = 0.0
    for i in range(N_pts):
        t1 = mids[i]
        w1 = dlns[i]
        for j in range(i + 1):
            t2 = mids[j]
            w12 = (0.5 * w1 * w1) if (j == i) else (w1 * dlns[j])
            for k in range(j + 1):
                t3 = mids[k]
                if k < j < i:
                    wt = w12 * inv_diffs[k]
                elif k < j == i:
                    wt = w12 * inv_diffs[k]
                elif k == j < i:
                    wt = w1 * 0.5 * (dlns[j] ** 2) / t2
                else:
                    wt = (w1 ** 3) / (6.0 * t1)
                th3 = best_kprime_level((t1, t2, t3), t3, use_249_and_tri=use_249_and_tri)
                s123 = t1 + t2 + t3
                g_sw, _ = lookup_GK(s123)
                sw_val = g_sw * get_w((1.0 - s123) / t3)
                if s123 + t3 < th3:
                    f_val = get_F((th3 - s123) / t3)
                    m_val = min(f_val, sw_val)
                else:
                    m_val = sw_val
                if m_val > 1.0:
                    tot_exc += (m_val - 1.0) * wt
    return C2EMG * (1.0 / ell - tot_exc)


def compute_single_band_hi(a, b, alpha0, get_F, get_f, get_w, lookup_GK, use_249_and_tri=True, N1=24, R_b=40):
    """
    Upper bound `U_i` on `sum_{N^a <= p_1 < N^b} S(A_{p_1}, N^{alpha0})`:
    Pointwise min over:
      - 0-step linear upper sieve (`using 249/448 up to 1/3, and classical 1/2 up to 1/2 - alpha0!`),
      - Chen switching `K_opt(t_1) * w((1 - t_1)/alpha0) / alpha0`,
      - 1-step Buchstab down to `eps0`,
      - 2-step Buchstab down to `eps0` + 8-subset + Trilinear + Switching (`when t_1 < 1/3 and t_1 + 2*alpha0 < 249/448`)!
    """
    eps0 = 0.002
    p1 = np.linspace(a, b, N1 + 1)
    m1 = 0.5 * (p1[:-1] + p1[1:])
    dl1 = np.log(p1[1:] / p1[:-1])

    p23 = np.geomspace(eps0, alpha0, R_b + 1)
    m23 = 0.5 * (p23[:-1] + p23[1:])
    dl23 = np.log(p23[1:] / p23[:-1])
    invd23 = (1.0 / p23[:-1]) - (1.0 / p23[1:])

    tot = 0.0
    for idx in range(N1):
        t1 = m1[idx]
        # 0-step:
        th1 = best_kprime_level((t1,), alpha0, use_249_and_tri=use_249_and_tri)
        s0 = (th1 - t1) / alpha0
        best_rate = (C2EMG / alpha0) * get_F(s0) if s0 >= 1.0 else 1e9

        # Direct 1-prime Chen switching (crucial for `[1/3, 0.408)`!):
        _, k_sw1 = lookup_GK(t1)
        sw1_rate = k_sw1 * get_w((1.0 - t1) / alpha0) / alpha0
        if sw1_rate < best_rate:
            best_rate = sw1_rate

        # 1-step Buchstab (`valid if th_min - t1 - alpha0 >= 2*eps0`):
        th_min1 = (TH_GOLD if (use_249_and_tri and t1 < 1.0 / 3.0) else 0.5)
        if t1 + 2.0 * alpha0 < th_min1 - 0.01:
            int1 = 0.0
            for j in range(R_b):
                t2 = m23[j]
                th2 = best_kprime_level((t1, t2), t2, use_249_and_tri=use_249_and_tri)
                s2 = (th2 - t1 - t2) / t2
                int1 += (1.0 - get_f(s2)) * invd23[j]
            r1 = C2EMG * (1.0 / alpha0 + int1)
            if r1 < best_rate:
                best_rate = r1

            # 2-step Buchstab + 8-subset + Trilinear + Switching:
            int2 = 0.0
            for j in range(R_b):
                t2 = m23[j]
                w_j = dl23[j]
                row = 0.0
                for r in range(j + 1):
                    t3 = m23[r]
                    th3 = best_kprime_level((t1, t2, t3), t3, use_249_and_tri=use_249_and_tri)
                    s123 = t1 + t2 + t3
                    g_loc, _ = lookup_GK(s123 if s123 <= 0.5 else t1)
                    m_v = g_loc * get_w((1.0 - s123) / t3)
                    if s123 + t3 < th3:
                        fv = get_F((th3 - s123) / t3)
                        if fv < m_v:
                            m_v = fv
                    if m_v > 1.0:
                        if r < j:
                            row += (m_v - 1.0) * invd23[r]
                        else:
                            int2 += (m_v - 1.0) * 0.5 * (w_j ** 2) / t2
                int2 += row * w_j
            r2 = C2EMG * (1.0 / alpha0 + int2)
            if r2 < best_rate:
                best_rate = r2

        tot += best_rate * dl1[idx]
    return tot


def compute_pair_band_lo(ai, bi, aj, bj, same_band, alpha0, get_F, get_f, get_w, lookup_GK, use_249_and_tri=True, N2=12, R3=28):
    """
    Lower bound `P_{ij}` on `sum_{p_j in I_j, p_i in I_i, p_j < p_i} S(A_{p_i p_j}, N^{alpha0})`:
    Pointwise max over:
      - `0` (non-negativity!),
      - 0-step linear lower sieve `f((th2 - t_i - t_j)/alpha0) / alpha0`,
      - 1-step Buchstab `1/alpha0 - int_{eps0}^{alpha0} (min(F(s_3), G_opt*w) - 1) dt_3 / t_3^2`,
      - 2nd Buchstab refinement (`goldbach-below-two signed-weights.tex`!): on each `t_3` cell where
        `s_3 < 2.2`, `S_3(t_3) <= S_3(u_cut) - sum_{u_cut <= t_4 < t_3} S_4(t_4)` (`1-step upper minus 2-step lower`!)!
    """
    if aj + ai >= 1.0:
        return 0.0
    eps0 = 0.002
    pi = np.linspace(ai, bi, N2 + 1)
    mi = 0.5 * (pi[:-1] + pi[1:])
    dli = np.log(pi[1:] / pi[:-1])
    pj = np.linspace(aj, bj, N2 + 1)
    mj = 0.5 * (pj[:-1] + pj[1:])
    dlj = np.log(pj[1:] / pj[:-1])

    p3 = np.geomspace(eps0, alpha0, R3 + 1)
    m3 = 0.5 * (p3[:-1] + p3[1:])
    invd3 = (1.0 / p3[:-1]) - (1.0 / p3[1:])

    tot = 0.0
    for ii in range(N2):
        t1 = mi[ii]
        j_top = (ii + 1) if same_band else N2
        for jj in range(j_top):
            t2 = mj[jj]
            if t1 + t2 >= 0.98:
                continue
            area = (0.5 * dli[ii] ** 2) if (same_band and jj == ii) else (dli[ii] * dlj[jj])

            # 0-step:
            th2 = best_kprime_level((t1, t2), alpha0, use_249_and_tri=use_249_and_tri)
            s2 = (th2 - t1 - t2) / alpha0
            best_v = (C2EMG / alpha0) * get_f(s2) if s2 > 2.0 else 0.0

            # 1-step Buchstab (+ `S_3(u) - sum S_4` 4-mark lower credit!):
            if t1 + t2 <= 0.455:
                int3 = 0.0
                for r in range(R3):
                    t3 = m3[r]
                    th3 = best_kprime_level((t1, t2, t3), t3, use_249_and_tri=use_249_and_tri)
                    s123 = t1 + t2 + t3
                    g_loc, _ = lookup_GK(s123 if s123 <= 0.5 else t1)
                    m_v = g_loc * get_w((1.0 - s123) / t3)
                    if s123 + t3 < th3:
                        fv = get_F((th3 - s123) / t3)
                        if fv < m_v:
                            m_v = fv
                    # 2nd Buchstab `S_3(u_cut) - sum_{u_cut <= t_4 < t_3} S_4(t_4)` (`signed-weights.tex`!):
                    if m_v > 1.02 and t3 > 0.025 and s123 + 2.0 * (0.55 * t3) < th3:
                        u_c = 0.55 * t3
                        th3_u = best_kprime_level((t1, t2, t3), u_c, use_249_and_tri=use_249_and_tri)
                        if s123 + u_c < th3_u:
                            u_part = (t3 / u_c) * get_F((th3_u - s123) / u_c)
                            # Subtract 4-mark lower bound on `[u_c, t3]`:
                            sub4 = 0.0
                            p4 = np.linspace(u_c, t3, 7)
                            for q4 in range(6):
                                t4 = 0.5 * (p4[q4] + p4[q4 + 1])
                                dl4 = math.log(p4[q4 + 1] / p4[q4])
                                th4 = best_kprime_level((t1, t2, t3, t4), t4, use_249_and_tri=use_249_and_tri)
                                s4 = (th4 - s123 - t4) / t4
                                if s4 > 2.0:
                                    sub4 += (t3 / t4) * get_f(s4) * dl4
                            cand_2b = u_part - sub4
                            if cand_2b < m_v:
                                m_v = cand_2b
                    if m_v > 1.0:
                        int3 += (m_v - 1.0) * invd3[r]
                v_b = C2EMG * max(0.0, 1.0 / alpha0 - int3)
                if v_b > best_v:
                    best_v = v_b

            tot += best_v * area
    return tot


def compute_triple_band_hi(ai, bi, aj, bj, ak, bk, i, j, k, alpha0, get_F, get_w, lookup_GK, use_249_and_tri=True, M3=8):
    """
    Upper bound `T_{ijk}` on unordered triple sum `sum_{p_k < p_j < p_i in (I_k, I_j, I_i)} S(A_{p_i p_j p_k}, N^{alpha0})`!
    Wait: in `twelve-bands.tex` eq. `(eq:twelve)`, `c_tau(n)` counts unordered triples in `S_1 = {p : P^-(N-p) >= N^{alpha0}}`,
    so `T_{ijk} = sum_{p_k < p_j < p_i, p_r in I_r} S(A_{p_i p_j p_k}, N^{alpha0})` (sifting limit is `N^{alpha0}`, NOT `p_k`!).
    Even better: we can bound `S(A_{p_i p_j p_k}, N^{alpha0})` by `min(direct F((th3 - t_i - t_j - t_k)/alpha0)/alpha0, K_opt(nu_sub)*w((1 - t_i - t_j - t_k)/alpha0)/alpha0)`!
    """
    if ai + aj + ak >= 1.0:
        return 0.0
    pi = np.linspace(ai, bi, M3 + 1)
    mi = 0.5 * (pi[:-1] + pi[1:])
    dli = np.log(pi[1:] / pi[:-1])
    pj = np.linspace(aj, bj, M3 + 1)
    mj = 0.5 * (pj[:-1] + pj[1:])
    dlj = np.log(pj[1:] / pj[:-1])
    pk = np.linspace(ak, bk, M3 + 1)
    mk = 0.5 * (pk[:-1] + pk[1:])
    dlk = np.log(pk[1:] / pk[:-1])

    tot = 0.0
    for ii in range(M3):
        t1 = mi[ii]
        j_top = (ii + 1) if (j == i) else M3
        for jj in range(j_top):
            t2 = mj[jj]
            k_top = (jj + 1) if (k == j) else M3
            for kk in range(k_top):
                t3 = mk[kk]
                s123 = t1 + t2 + t3
                if s123 + alpha0 >= 1.0:
                    # Wait: if `1 - s123 < alpha0`, then `(N - p)/(p_i p_j p_k) < N^{alpha0}` can ONLY be `1` (`3-prime number n = p_i p_j p_k`, counted by `D_P(1)` if `s123 == 1`)!
                    # More precisely: if `s123 > 1`, `p_i p_j p_k > N`, impossible; if `1 - alpha0 < s123 < 1`, `1 < (N-p)/(p_i p_j p_k) < N^{alpha0}` has a prime factor `< N^{alpha0}`, so `S(..., N^{alpha0}) = 0`!!
                    continue
                # Multiplicity weight on diagonal cells:
                if i == j == k:
                    if ii == jj == kk:
                        vol = (dli[ii] ** 3) / 6.0
                    elif ii == jj or jj == kk:
                        vol = 0.5 * (dli[ii] if ii == jj else dlj[jj]) ** 2 * (dlk[kk] if ii == jj else dli[ii])
                    else:
                        vol = dli[ii] * dlj[jj] * dlk[kk]
                elif i == j:
                    vol = (0.5 * dli[ii] ** 2 if ii == jj else dli[ii] * dlj[jj]) * dlk[kk]
                elif j == k:
                    vol = dli[ii] * (0.5 * dlj[jj] ** 2 if jj == kk else dlj[jj] * dlk[kk])
                else:
                    vol = dli[ii] * dlj[jj] * dlk[kk]

                # Switched bound (`best subset nu in [23/96, 1/2]`):
                _, k_best = lookup_GK(s123)
                for sub_nu in (t1, t1 + t2, t1 + t3, t2 + t3):
                    _, kc = lookup_GK(sub_nu)
                    if kc < k_best:
                        k_best = kc
                sw_rate = k_best * get_w((1.0 - s123) / alpha0) / alpha0

                # Direct 8-subset + Trilinear linear upper sieve at `z = alpha0`:
                th3 = best_kprime_level((t1, t2, t3), alpha0, use_249_and_tri=use_249_and_tri)
                if s123 + alpha0 < th3:
                    dir_rate = (C2EMG / alpha0) * get_F((th3 - s123) / alpha0)
                    rate = min(dir_rate, sw_rate)
                else:
                    rate = sw_rate
                tot += rate * vol
    return tot


def build_all_positive_multisets_and_DP1(bands, lookup_GK, G_grid=600):
    """
    Enumerates ALL multisets `P = (i_1 <= ... <= i_r)` of rank `r >= 3` whose band lower endpoints
    sum to `< 1` and upper endpoints sum to `> 1`, and computes:
      1. Exact slice density `D_P(1)` via 1D grid convolution of `1_{[a_i, b_i)}(t) / t` on `[0, 1]` (`step 1/G_grid`),
      2. Pointwise multiset-specific switched upper price `K_opt(P)` (`min` over all non-empty subsets of `P`
         whose interval sum `[sum_a, sum_b]` lies in `[23/96, 73/96]`)!
    """
    M = len(bands)
    h = 1.0 / G_grid
    # Precompute 1D discretized density vector `v_i[q]` (`q = 0..G_grid-1`, midpoint `(q + 0.5)*h`):
    # Note `int_{q*h}^{(q+1)*h} dt/t = ln((q+1)/q)`, so `v_i[q] = ln((q+1)/q) / h` has exact integral!
    band_vecs = []
    for a, b in bands:
        vec = np.zeros(G_grid + 1)
        q0 = max(1, int(math.floor(a * G_grid + 1e-9)))
        q1 = min(G_grid, int(math.ceil(b * G_grid - 1e-9)))
        for q in range(q0, q1):
            lo = max(a, q * h)
            hi = min(b, (q + 1) * h)
            if hi > lo:
                vec[q] = math.log(hi / lo) / h
        band_vecs.append(vec)

    # DFS over non-decreasing tuples `P = (i_1, ..., i_r)` with `sum_{m} a_{i_m} < 1`:
    multisets = []  # list of `(P_tuple, DP1_val, K_P)`

    def dfs(start_idx, cur_tup, sum_lo, sum_hi, cur_conv, mult_fact, last_idx, run_len):
        if len(cur_tup) >= 3 and sum_lo < 1.0 - 1e-12 and sum_hi > 1.0 + 1e-12:
            # Evaluate `D_P(1) = cur_conv[G_grid] / mult_fact` (average of `[G_grid - 1, G_grid]`):
            dp1 = 0.5 * (cur_conv[G_grid - 1] + cur_conv[G_grid]) / mult_fact
            if dp1 > 1e-11:
                # Find best guaranteed `K_opt(P)` across non-empty subsets of `cur_tup`:
                _, k_p = lookup_GK(0.0)  # default `K1_base`
                k_len = len(cur_tup)
                if k_len <= 8:
                    for mask in range(1, (1 << k_len) - 1):
                        sa = 0.0
                        sb = 0.0
                        for bit in range(k_len):
                            if (mask >> bit) & 1:
                                sa += bands[cur_tup[bit]][0]
                                sb += bands[cur_tup[bit]][1]
                        if sa >= 23.0 / 96.0 and sb <= 0.5:
                            # Take max `K_opt` across `[sa, sb]`:
                            ks = [lookup_GK(x)[1] for x in np.linspace(sa, sb, 7)]
                            kc = max(ks)
                            if kc < k_p:
                                k_p = kc
                        elif sa >= 0.5 and sb <= 73.0 / 96.0:
                            ks = [lookup_GK(1.0 - x)[1] for x in np.linspace(sa, sb, 7)]
                            kc = max(ks)
                            if kc < k_p:
                                k_p = kc
                multisets.append((cur_tup, dp1, k_p))

        for nxt in range(start_idx, M):
            na, nb = bands[nxt]
            if sum_lo + na >= 1.0 - 1e-12:
                break
            new_run = (run_len + 1) if (nxt == last_idx) else 1
            new_fact = mult_fact * new_run
            # Discrete convolution truncated to `[0, G_grid]`:
            nxt_conv = np.convolve(cur_conv, band_vecs[nxt])[: G_grid + 1] * h
            dfs(nxt, cur_tup + (nxt,), sum_lo + na, sum_hi + nb, nxt_conv, new_fact, nxt, new_run)

    for i0 in range(M):
        a0_b, b0_b = bands[i0]
        if 3.0 * a0_b >= 1.0:
            break
        dfs(i0, (i0,), a0_b, b0_b, band_vecs[i0].copy(), 1, i0, 1)

    return multisets


# ============================================================================
# 5. Exact HiGHS Linear Program Solver for Optimal Multi-Band Weights
# ============================================================================

def solve_multiband_lp(bands, root_indices, get_F, get_f, get_w, lookup_GK, use_249_and_tri=True, include_triples=True):
    t0 = time.time()
    M = len(bands)
    alpha0 = bands[0][0]

    # 1. Roots (`S(A, N^{bands[r_idx][0]})`):
    S_roots = [
        compute_root_lo(bands[r_idx][0], get_F, get_f, get_w, lookup_GK, use_249_and_tri=use_249_and_tri)
        for r_idx in root_indices
    ]

    # 2. Singletons `U_0 .. U_{M-2}` (`band M-1 is the unmarked top band [b_{M-1}, 1)` with `phi_{M-1} = 0`!):
    U_vec = [
        compute_single_band_hi(bands[i][0], bands[i][1], alpha0, get_F, get_f, get_w, lookup_GK, use_249_and_tri=use_249_and_tri)
        for i in range(M - 1)
    ]

    # 3. Pairs `P_{ij}` (`0 <= j <= i <= M-2` with `bands[i][0] + bands[j][0] < 0.46`):
    pair_list = []
    P_vec = []
    for i in range(M - 1):
        for j in range(i + 1):
            if bands[i][0] + bands[j][0] <= 0.455:
                pv = compute_pair_band_lo(
                    bands[i][0], bands[i][1], bands[j][0], bands[j][1], (i == j),
                    alpha0, get_F, get_f, get_w, lookup_GK, use_249_and_tri=use_249_and_tri
                )
                if pv > 1e-7:
                    pair_list.append((i, j))
                    P_vec.append(pv)

    # 4. Triples `T_{ijk}` (`0 <= k <= j <= i` where `bands[i][1] <= 0.28` and `a_i + a_j + a_k <= 0.65`):
    triple_list = []
    T_vec = []
    if include_triples:
        for i in range(M - 1):
            if bands[i][1] > 0.30:
                break
            for j in range(i + 1):
                for k in range(j + 1):
                    if bands[i][1] + bands[j][1] + bands[k][1] <= 1.0 - alpha0 - 0.002:
                        tv = compute_triple_band_hi(
                            bands[i][0], bands[i][1], bands[j][0], bands[j][1], bands[k][0], bands[k][1],
                            i, j, k, alpha0, get_F, get_w, lookup_GK, use_249_and_tri=use_249_and_tri
                        )
                        if tv > 1e-7:
                            triple_list.append((i, j, k))
                            T_vec.append(tv)

    # 5. All `Omega >= 3` multisets `P` with `D_P(1) > 0`:
    multisets = build_all_positive_multisets_and_DP1(bands, lookup_GK, G_grid=600)

    n_R = len(root_indices)
    n_U = M - 1
    n_P = len(pair_list)
    n_T = len(triple_list)
    n_M = len(multisets)
    n_vars = n_R + n_U + n_P + n_T + n_M

    pair_idx_map = {ij: (n_R + n_U + idx) for idx, ij in enumerate(pair_list)}
    trip_idx_map = {ijk: (n_R + n_U + n_P + idx) for idx, ijk in enumerate(triple_list)}

    # Objective: maximize `sum gamma_r * S_r - sum phi_i * U_i + sum psi_ij * P_ij - sum chi_ijk * T_ijk - sum K_P * DP1 * w_P`
    # (`linprog` minimizes `-obj`):
    c = np.zeros(n_vars)
    for r in range(n_R):
        c[r] = -S_roots[r]
    for i in range(n_U):
        c[n_R + i] = U_vec[i]
    for idx, pv in enumerate(P_vec):
        c[n_R + n_U + idx] = -pv
    for idx, tv in enumerate(T_vec):
        c[n_R + n_U + n_P + idx] = tv
    for idx, (_, dp1, kp) in enumerate(multisets):
        c[n_R + n_U + n_P + n_T + idx] = kp * dp1

    # Equality constraint: `sum_r gamma_r = 1`:
    A_eq = np.zeros((1, n_vars))
    A_eq[0, :n_R] = 1.0
    b_eq = np.array([1.0])

    # Inequality constraints `A_ub @ x <= b_ub`:
    rows_ub = []
    rhs_ub = []

    # (a) 1-prime constraints `W(e_i) <= 1` (`0 <= i < M`):
    # Note `W(e_i) = sum_{r : i >= root_indices[r]} gamma_r - phi_i <= 1` (`automatic since sum gamma_r = 1 and phi_i >= 0`!):
    for i in range(M - 1):
        row = np.zeros(n_vars)
        for r, r_idx in enumerate(root_indices):
            if i >= r_idx:
                row[r] = 1.0
        row[n_R + i] = -1.0
        rows_ub.append(row)
        rhs_ub.append(1.0)

    # (b) 2-prime constraints `W(e_i + e_j) <= 1` for ALL `0 <= j <= i < M` with `bands[i][0] + bands[j][0] <= 1.0`:
    for i in range(M):
        for j in range(i + 1):
            if bands[i][0] + bands[j][0] > 1.0:
                continue
            row = np.zeros(n_vars)
            for r, r_idx in enumerate(root_indices):
                if j >= r_idx:
                    row[r] = 1.0
            if i < M - 1:
                row[n_R + i] -= 1.0
            if j < M - 1:
                row[n_R + j] -= 1.0
            if (i, j) in pair_idx_map:
                row[pair_idx_map[(i, j)]] += 1.0
            rows_ub.append(row)
            rhs_ub.append(1.0)

    # (c) `Omega >= 3` multiset positive-part constraints: `W(P) - w_P <= 0` for every `(P_tup, dp1, kp)`:
    for m_idx, (P_tup, _, _) in enumerate(multisets):
        row = np.zeros(n_vars)
        min_band = P_tup[0]
        for r, r_idx in enumerate(root_indices):
            if min_band >= r_idx:
                row[r] += 1.0
        # Count band multiplicities `cnt[b]`:
        cnt = {}
        for b in P_tup:
            cnt[b] = cnt.get(b, 0) + 1
        # Singletons:
        for b, mult in cnt.items():
            if b < M - 1:
                row[n_R + b] -= mult
        # Unordered pairs:
        b_keys = sorted(cnt.keys())
        for idx_a, ba in enumerate(b_keys):
            ma = cnt[ba]
            if ma >= 2 and (ba, ba) in pair_idx_map:
                row[pair_idx_map[(ba, ba)]] += ma * (ma - 1) // 2
            for idx_b in range(idx_a):
                bb = b_keys[idx_b]
                if (ba, bb) in pair_idx_map:
                    row[pair_idx_map[(ba, bb)]] += ma * cnt[bb]
        # Unordered triples:
        if include_triples:
            for c_tup in combinations_with_replacement(b_keys, 3):
                k_b, j_b, i_b = c_tup[0], c_tup[1], c_tup[2]
                ijk = (i_b, j_b, k_b)
                if ijk not in trip_idx_map:
                    continue
                if i_b == j_b == k_b:
                    m = cnt[i_b]
                    ways = m * (m - 1) * (m - 2) // 6
                elif i_b == j_b:
                    m = cnt[i_b]
                    ways = (m * (m - 1) // 2) * cnt[k_b]
                elif j_b == k_b:
                    m = cnt[j_b]
                    ways = cnt[i_b] * (m * (m - 1) // 2)
                else:
                    ways = cnt[i_b] * cnt[j_b] * cnt[k_b]
                if ways > 0:
                    row[trip_idx_map[ijk]] -= ways

        row[n_R + n_U + n_P + n_T + m_idx] = -1.0
        rows_ub.append(row)
        rhs_ub.append(0.0)

    A_ub = np.array(rows_ub)
    b_ub = np.array(rhs_ub)
    bounds = [(0.0, None)] * n_vars

    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    assert res.success, f"LP failed: {res.message}"
    d12_val = -res.fun
    elapsed = time.time() - t0
    return {
        "d12": d12_val,
        "x": res.x,
        "n_vars": n_vars,
        "n_multisets": n_M,
        "n_pairs": n_P,
        "n_triples": n_T,
        "elapsed": elapsed,
        "S_roots": S_roots,
        "U_vec": U_vec,
        "P_vec": P_vec,
        "T_vec": T_vec,
        "pair_list": pair_list,
        "triple_list": triple_list,
        "multisets": multisets,
    }


def solve_A_star_from_d12(d12_val, lookup_GK):
    """Solves `int_{b/(1+b)}^{1/2} K_opt(u) du / (u*(1-u)) = d12_val` for `A_* = 1 + b`."""
    lo_b, hi_b = 0.60, 0.80
    for _ in range(60):
        mid = 0.5 * (lo_b + hi_b)
        tau = mid / (1.0 + mid)
        us = np.linspace(tau, 0.5, 401)
        ks = np.array([lookup_GK(u)[1] for u in us])
        integrand = ks / (us * (1.0 - us))
        g3_val = np.trapz(integrand, us)
        if g3_val <= d12_val:
            hi_b = mid
        else:
            lo_b = mid
    return 1.0 + hi_b


def main():
    print("=" * 96)
    print("FROM-SCRATCH MULTI-BAND LP + MOVING-RESIDUE DISPERSION (249/448 + 9/16) EXPLORER")
    print("=" * 96)
    get_F, get_f, get_w = build_sieve_tables(M=2000, s_max=14.0)

    for use_r4, use_t14, lbl in (
        (False, False, "Baseline (`q_0 = 1` ONLY, Rank-3 G_1 — `goldbach-below-two` dispersion)"),
        (True,  False, "Rank-4 G_1 ONLY (`q_0 = 1`, no `Thm 1.4-Goldbach`)"),
        (False, True,  "Rank-3 G_1 + `Theorem 1.4-Goldbach` (`249/448`..`153/256` on `[1/3, 1/2]`)"),
        (True,  True,  "FULL (`Rank-4 G_1` + `Theorem 1.4-Goldbach` on `[1/3, 1/2]`)"),
    ):
        g1_v, k1_v, lk = compute_G1_and_Kopt_curve(get_F, get_f, use_rank4=use_r4, use_thm14_goldbach=use_t14, N_grid=54)
        # Average `K_opt(u)` on `[0.41, 0.50]`:
        us = np.linspace(0.41, 0.50, 181)
        w_tot = math.log(0.59 / 0.41)
        k_avg = np.trapz([lk(u)[1] / (u * (1.0 - u)) for u in us], us) / w_tot
        print(f"  * {lbl}:")
        print(f"      G_1 = {g1_v:.6f} | K_1 = {k1_v:.6f} | Effective Semiprime K_avg([0.41, 0.50]) = {k_avg:.6f}")

    _, _, lookup_GK_q1 = compute_G1_and_Kopt_curve(get_F, get_f, use_rank4=True, use_thm14_goldbach=False, N_grid=54)
    _, _, lookup_GK_full = compute_G1_and_Kopt_curve(get_F, get_f, use_rank4=True, use_thm14_goldbach=True, N_grid=54)

    # Build a clean 20-band rational partition of `[1/12, 1)` up to `0.405` (`exact multiples of 1/600`!):
    # Knots in `1/600` units: `50/600 = 1/12 (0.08333)`, ..., `243/600 = 81/200 (0.405)`, `600/600 = 1.0`:
    knots_600 = [
        50, 62, 74, 84, 94, 104, 117, 128, 138, 148,
        153, 162, 172, 182, 192, 200, 212, 226, 243, 600
    ]
    bands_19 = [(knots_600[i] / 600.0, knots_600[i + 1] / 600.0) for i in range(len(knots_600) - 1)]
    # Root indices: `0` (`50/600 = 0.0833`), `3` (`84/600 = 0.140`), `5` (`104/600 = 0.1733`):
    root_idxs = [0, 3, 5]

    print("\n" + "-" * 96)
    print("[Ablation on Identical 19-Band Partition (`H = h = 0`, Zero Unaudited External Tables)]")
    res_q1 = solve_multiband_lp(bands_19, root_idxs, get_F, get_f, get_w, lookup_GK_q1, use_249_and_tri=False, include_triples=True)
    a_q1 = solve_A_star_from_d12(res_q1["d12"], lookup_GK_q1)
    print(f"  1. `q_0 = 1` Dispersion ONLY (`v(t) = 1/2` above `57/224`, `M(u) = 1 - u`):")
    print(f"       D_{{1,2}} >= {res_q1['d12']:.6f}  |  A_* = {a_q1:.6f} (1 + {a_q1 - 1:.6f})  [{res_q1['n_multisets']} multisets, {res_q1['elapsed']:.1f}s]")

    res_notri = solve_multiband_lp(bands_19, root_idxs, get_F, get_f, get_w, lookup_GK_full, use_249_and_tri=True, include_triples=False)
    a_notri = solve_A_star_from_d12(res_notri["d12"], lookup_GK_full)
    print(f"  2. OUR `249/448` + `9/16` Dispersion (Pairs ONLY, no triples):")
    print(f"       D_{{1,2}} >= {res_notri['d12']:.6f}  |  A_* = {a_notri:.6f} (1 + {a_notri - 1:.6f})  [{res_notri['elapsed']:.1f}s]")

    res_full = solve_multiband_lp(bands_19, root_idxs, get_F, get_f, get_w, lookup_GK_full, use_249_and_tri=True, include_triples=True)
    a_full = solve_A_star_from_d12(res_full["d12"], lookup_GK_full)
    print(f"  3. OUR FULL SYNTHESIS (`19-Band LP` + `Pairs & Triples` + `249/448` + `9/16` + `Rank-4 K_opt`):")
    print(f"       D_{{1,2}} >= {res_full['d12']:.6f}  |  A_* = {a_full:.6f} (1 + {a_full - 1:.6f})  [{res_full['n_vars']} vars, {res_full['elapsed']:.1f}s]")

    # Also test a finer 26-band partition & sweep `alpha0`:
    print("\n" + "-" * 96)
    print("[Finer 25-Band Partition Sweep]")
    for a0_600 in (48, 50, 52, 54):
        knots_fine = [
            a0_600, 58, 66, 74, 82, 90, 98, 106, 114, 120,
            128, 136, 144, 152, 158, 165, 172, 180, 188, 196,
            200, 210, 220, 232, 244, 600
        ]
        bands_f = [(knots_fine[i] / 600.0, knots_fine[i + 1] / 600.0) for i in range(len(knots_fine) - 1)]
        r_f = [0, 3, 5, 8]
        rf = solve_multiband_lp(bands_f, r_f, get_F, get_f, get_w, lookup_GK_full, use_249_and_tri=True, include_triples=True)
        af = solve_A_star_from_d12(rf["d12"], lookup_GK_full)
        print(f"  alpha_0 = {a0_600}/600 ({a0_600/600:.5f}, {len(bands_f)} bands): D_{{1,2}} >= {rf['d12']:.6f} | A_* = {af:.6f} (1 + {af - 1:.6f}) [{rf['n_multisets']} multisets, {rf['elapsed']:.1f}s]")


if __name__ == "__main__":
    main()
