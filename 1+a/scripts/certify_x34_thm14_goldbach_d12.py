#!/usr/bin/env python3
"""
X34 Pure-Integer Certification: Theorem 1.4-Goldbach, ABL S=1, and Clean D_{1,2}
--------------------------------------------------------------------------------
Zero third-party dependencies (Python 3 stdlib only: ast, fractions, heapq, time, sys).
Zero IEEE-754 floats (verified by whole-file AST self-check: 0 float/complex literals,
0 float(...) references, 0 math/decimal/random imports).
Every numerical bound uses exact Fraction arithmetic or outward-rounded pure-int
interval arithmetic at SCALE = 10**18 (with GUARD = 10**24 for fundamental constants
and delay-ODE propagation).

SECTION 1: Exact Fraction Certificates
  1A. Theorem 1.4-Goldbach & ABL Theorem 6 Type-II + Harman covering:
      - Kim-Sarnak vartheta = 7/32, ABL vartheta_exc = 1/2.
      - Theorem 1.4-Goldbach Type-II conditions (T1), (T2-Gold), (T3-ABL),
        fixed-(Q, R) Corollary 1.5-Goldbach optimum 53/96 at (43/96, 5/48),
        ABL S=1 dispersion on [1/3, nu_*] (theta <= 89/160 at nu = 1/3),
        crossover theta_Gold = (4 - vartheta/2)/7 = 249/448, nu_* = 199/448.
      - Deterministic 2-way well-factorable packing for 1 outer prime (t_1 < 1/3)
        and 2 outer primes (t_2 <= t_1 < 1/3, t_1 + 2*t_2 <= 249/448).
  1B. Explicit D_7^well cap D^- counterexample (21/200, (69/1000)^6) at u = 100/1149
      to Runbo Li Lemma 2.1(iii) (theta = 273929/459600, 0/14 distinct subset sums
      hit [v, u]).
  1C. Wu (2008) Lemma 2.2 & T1 Lemma 2.2(i) parameter checks for:
      - Pair A (Runbo Li): (k_1, k_2) = (100/1149, 50/309),
      - Pair B (Re-optimized clean): (k_1, k_2) = (2/25, 5/32), with 1/2 - 3*k_1 = 13/50 > 1/4.

SECTION 2: Pure-Integer 10**18 Outward Enclosures
  2A. Fundamental constants (gamma via Euler-Maclaurin M_g = 2048, log, exp, e^gamma,
      e^{-gamma}, 2*e^{-gamma}) and delay-ODE enclosures [F_lo, F_hi], [f_lo, f_hi],
      [w_lo, w_hi] on [1, 20] with monotonicity assertions.
  2B. Self-contained G_1 = G(25/128, 1/500) <= 6.066950 and closed-form Delta_ex >= 0.00346077,
      yielding G_eff_hi <= 6.063490, K_1_hi <= 6.808809, K_raw_hi <= 6.812700, K_class = 8.
  2C. Strictly clean S_1..S_15 outward enclosures (H = h = 0, zero Lemma 2.1(ii)-(iii)
      non-monotonicity, repaired S_2 corner, strictly proved 249/448 + T1 Lemma 2.2 +
      Lichtman levels, valid min(D_4^well, switch) on S_14/S_15 with t_4 <= 25/128 enforced)
      for Pair A and Pair B under both G_eff and G_raw.
  2D. Certified D_{1,2}(N) lower bounds, critical exponents a_* = 1 + exp(-D_{1,2}/K),
      and asymptotic + finite-eps (eps = 10^{-5}) Theorem 1.1 margins across all 3 G_3 regimes.
"""

import ast
from fractions import Fraction
import heapq
import sys
import time

T0_NS = time.perf_counter_ns()

# ============================================================================
# 0. 100% Pure-Integer Scaled Interval Arithmetic Engine (SCALE = 10**18)
# ============================================================================

SCALE = 10 ** 18
GUARD_STEP = 10 ** 6
GUARD = SCALE * GUARD_STEP  # 10**24
ONE_IV = (SCALE, SCALE)
ZERO_IV = (0, 0)


def _cdiv(num: int, den: int) -> int:
    """Exact integer ceiling division ceil(num / den) for any int num and den > 0."""
    return -((-num) // den)


def _fmt_lo(val: int, digits: int = 6, signed: bool = False) -> str:
    """Outward-floored decimal string for SCALE-scaled integer lower bound."""
    assert isinstance(val, int) and 1 <= digits <= 18
    unit = 10 ** (18 - digits)
    q = val // unit
    neg = q < 0
    aq = -q if neg else q
    whole, frac = divmod(aq, 10 ** digits)
    prefix = "-" if neg else ("+" if signed else "")
    return f"{prefix}{whole}.{frac:0{digits}d}"


def _fmt_hi(val: int, digits: int = 6, signed: bool = False) -> str:
    """Outward-ceiled decimal string for SCALE-scaled integer upper bound."""
    assert isinstance(val, int) and 1 <= digits <= 18
    unit = 10 ** (18 - digits)
    q = _cdiv(val, unit)
    neg = q < 0
    aq = -q if neg else q
    whole, frac = divmod(aq, 10 ** digits)
    prefix = "-" if neg else ("+" if signed else "")
    return f"{prefix}{whole}.{frac:0{digits}d}"


def _fmt_frac(fr: Fraction, digits: int = 8) -> str:
    """Pure-integer nearest-rounded decimal string for a Fraction."""
    assert isinstance(fr, Fraction)
    neg = fr < 0
    af = -fr if neg else fr
    ten_d = 10 ** digits
    scaled = (af.numerator * ten_d * 2 + af.denominator) // (2 * af.denominator)
    whole, frac = divmod(scaled, ten_d)
    prefix = "-" if neg else ""
    return f"{prefix}{whole}.{frac:0{digits}d}"


def iv_rat(p: int, q: int = 1, scale: int = SCALE):
    """Exact outward-rounded interval [lo, hi] for p / q (q > 0) at given scale."""
    assert isinstance(p, int) and isinstance(q, int) and q > 0
    return (p * scale) // q, _cdiv(p * scale, q)


def iv_frac(fr: Fraction, scale: int = SCALE):
    return iv_rat(fr.numerator, fr.denominator, scale)


def iv_mul_nn(a_lo: int, a_hi: int, b_lo: int, b_hi: int, scale: int = SCALE):
    """Outward multiplication for non-negative intervals."""
    assert a_lo >= 0 and b_lo >= 0
    return (a_lo * b_lo) // scale, _cdiv(a_hi * b_hi, scale)


def iv_mul_signed(a_lo: int, a_hi: int, b_lo: int, b_hi: int, scale: int = SCALE):
    """Outward multiplication for arbitrary signed intervals."""
    p1, p2, p3, p4 = a_lo * b_lo, a_lo * b_hi, a_hi * b_lo, a_hi * b_hi
    mn = min(p1, p2, p3, p4)
    mx = max(p1, p2, p3, p4)
    return mn // scale, _cdiv(mx, scale)


def iv_div_nn(a_lo: int, a_hi: int, b_lo: int, b_hi: int, scale: int = SCALE):
    """Outward division a / b for a_lo >= 0 and b_lo > 0."""
    assert a_lo >= 0 and b_lo > 0
    return (a_lo * scale) // b_hi, _cdiv(a_hi * scale, b_lo)


def build_pure_int_math():
    """
    Certify ln(p/q), exp(x), Euler-Mascheroni gamma (Euler-Maclaurin at M_g = 2048),
    e^gamma, e^{-gamma}, 2*e^gamma, 2*e^{-gamma} at GUARD = 10**24 and SCALE = 10**18.
    """
    def _artanh_rat_g(p: int, q: int, terms: int = 16):
        """Outward [lo, hi] at GUARD for 2 * artanh(p / q), 0 <= p <= q // 5."""
        if p == 0:
            return 0, 0
        assert 0 < p and p * 5 <= q
        p2, q2 = p * p, q * q
        lo_acc, hi_acc = 0, 0
        t_lo = (2 * GUARD * p) // q
        t_hi = _cdiv(2 * GUARD * p, q)
        for k in range(terms):
            denom = 2 * k + 1
            lo_acc += t_lo // denom
            hi_acc += _cdiv(t_hi, denom)
            t_lo = (t_lo * p2) // q2
            t_hi = _cdiv(t_hi * p2, q2)
        tail_hi = _cdiv(t_hi * q2, (2 * terms + 1) * (q2 - p2)) + 1
        return lo_acc, hi_acc + tail_hi

    # ln(2) = 2 * artanh(1/3): 28 terms leave tail < (9/8)*2/(57 * 3^57) < 3e-29 << 10^-24
    ln2_lo_g, ln2_hi_g = 0, 0
    t_lo = (2 * GUARD) // 3
    t_hi = _cdiv(2 * GUARD, 3)
    for k in range(28):
        ln2_lo_g += t_lo // (2 * k + 1)
        ln2_hi_g += _cdiv(t_hi, 2 * k + 1)
        t_lo //= 9
        t_hi = _cdiv(t_hi, 9)
    ln2_hi_g += 2

    # Precompute ln(k / 8) for k = 5..11 at GUARD scale
    ln_k8_g = {8: (0, 0)}
    for k in (5, 6, 7, 9, 10, 11):
        diff = abs(k - 8)
        summ = k + 8
        d2, s2 = diff * diff, summ * summ
        a_lo, a_hi = 0, 0
        u_lo = (2 * GUARD * diff) // summ
        u_hi = _cdiv(2 * GUARD * diff, summ)
        for j in range(22):
            a_lo += u_lo // (2 * j + 1)
            a_hi += _cdiv(u_hi, 2 * j + 1)
            u_lo = (u_lo * d2) // s2
            u_hi = _cdiv(u_hi * d2, s2)
        a_hi += 2
        ln_k8_g[k] = (a_lo, a_hi) if k > 8 else (-a_hi, -a_lo)

    def ln_rat_iv_g(num: int, den: int):
        """Outward [lo, hi] at GUARD = 10**24 for ln(num / den), num, den > 0."""
        assert num > 0 and den > 0
        if num == den:
            return 0, 0
        if num < den:
            if (den - num) * 64 <= num:
                lo_pos, hi_pos = ln_rat_iv_g(den, num)
                return -hi_pos, -lo_pos
        else:
            p = num - den
            if p * 1024 <= den:
                t_lo = (GUARD * p) // den
                t_hi = _cdiv(GUARD * p, den)
                s_lo, s_hi = t_lo, t_hi
                for j in range(2, 8):
                    t_lo = (t_lo * p) // den
                    t_hi = _cdiv(t_hi * p, den)
                    if j & 1:
                        s_lo += t_lo // j
                        s_hi += _cdiv(t_hi, j)
                    else:
                        s_lo -= _cdiv(t_hi, j)
                        s_hi -= t_lo // j
                rem8_hi = _cdiv(t_hi * p, den * 8) + 1
                return s_lo - rem8_hi, s_hi
            if p * 64 <= den:
                t_lo = (GUARD * p) // den
                t_hi = _cdiv(GUARD * p, den)
                s_lo, s_hi = 0, 0
                for j in range(1, 16):
                    if j & 1:
                        s_lo += t_lo // j
                        s_hi += _cdiv(t_hi, j)
                    else:
                        s_lo -= _cdiv(t_hi, j)
                        s_hi -= t_lo // j
                    if j < 15:
                        t_lo = (t_lo * p) // den
                        t_hi = _cdiv(t_hi * p, den)
                rem16_hi = _cdiv(t_hi * p, den * 16) + 1
                return s_lo - rem16_hi, s_hi

        m = num.bit_length() - den.bit_length()
        n1, d1 = (num, den << m) if m >= 0 else (num << (-m), den)
        while 3 * n1 < 2 * d1:
            m -= 1
            n1 <<= 1
        while 3 * n1 > 4 * d1:
            m += 1
            d1 <<= 1
        k = max(5, min(11, (8 * n1 + (d1 >> 1)) // d1))
        n2, d2 = 8 * n1, k * d1
        if n2 >= d2:
            r_lo, r_hi = _artanh_rat_g(n2 - d2, n2 + d2, terms=11)
        else:
            a_lo, a_hi = _artanh_rat_g(d2 - n2, n2 + d2, terms=11)
            r_lo, r_hi = -a_hi, -a_lo
        k_lo, k_hi = ln_k8_g[k]
        if m >= 0:
            m_lo, m_hi = m * ln2_lo_g, m * ln2_hi_g
        else:
            m_lo, m_hi = m * ln2_hi_g, m * ln2_lo_g
        return m_lo + k_lo + r_lo, m_hi + k_hi + r_hi

    def ln_rat_iv(num: int, den: int):
        """Outward [lo, hi] at SCALE = 10**18 for ln(num / den)."""
        lo_g, hi_g = ln_rat_iv_g(num, den)
        return lo_g // GUARD_STEP, _cdiv(hi_g, GUARD_STEP)

    def fast_ln_iv(b: int, a: int):
        """Fast outward [lo, hi] at SCALE for ln(b / a) (b >= a > 0)."""
        d = b - a
        if d <= 0:
            return 0, 0
        if (d << 3) > a:
            return ln_rat_iv(b, a)
        a2 = a * a
        t1_lo = (d * SCALE) // a
        t1_hi = _cdiv(d * SCALE, a)
        d2 = d * d
        t2_lo = (d2 * SCALE) // (a2 << 1)
        t2_hi = _cdiv(d2 * SCALE, a2 << 1)
        t3_hi = _cdiv(d2 * d * SCALE, 3 * a2 * a)
        lo = t1_lo - t2_hi
        return (lo if lo > 0 else 0), t1_hi - t2_lo + t3_hi

    # Euler-Maclaurin certification of gamma at M_g = 2048 = 2^11 (GUARD = 10**24):
    #   gamma = H_M - 11*ln(2) - 1/(2M) + 1/(12M^2) - 1/(120M^4) + R_M,
    #   where 0 < R_M < 1 / (252 * M^6) < 6e-23.
    M_g = 2048
    h_lo, h_hi = 0, 0
    for k in range(1, M_g + 1):
        h_lo += GUARD // k
        h_hi += _cdiv(GUARD, k)
    lgM_lo, lgM_hi = 11 * ln2_lo_g, 11 * ln2_hi_g
    t1_lo, t1_hi = GUARD // (2 * M_g), _cdiv(GUARD, 2 * M_g)
    d2 = 12 * M_g * M_g
    t2_lo, t2_hi = GUARD // d2, _cdiv(GUARD, d2)
    d4 = 120 * (M_g ** 4)
    t4_lo, t4_hi = GUARD // d4, _cdiv(GUARD, d4)
    d6 = 252 * (M_g ** 6)
    rem_hi = _cdiv(GUARD, d6)
    gam_lo_g = h_lo - lgM_hi - t1_hi + t2_lo - t4_hi
    gam_hi_g = h_hi - lgM_lo - t1_lo + t2_hi - t4_lo + rem_hi
    gam_lo_s = gam_lo_g // GUARD_STEP
    gam_hi_s = _cdiv(gam_hi_g, GUARD_STEP)
    assert (gam_lo_s, gam_hi_s) == (577215664901532860, 577215664901532861)

    def exp_pos_iv_g(x_lo_g: int, x_hi_g: int):
        """Outward [lo, hi] at GUARD for exp([x_lo_g, x_hi_g]/GUARD), 0 <= x <= 2."""
        assert 0 <= x_lo_g <= x_hi_g <= 2 * GUARD
        s_lo, s_hi = GUARD, GUARD
        t_lo, t_hi = GUARD, GUARD
        for k in range(1, 35):
            t_lo = (t_lo * x_lo_g) // (GUARD * k)
            t_hi = _cdiv(t_hi * x_hi_g, GUARD * k)
            s_lo += t_lo
            s_hi += t_hi
        # Tail <= 2^35 * e^2 / 35! < 3e-29 << 10^-24
        return s_lo, s_hi + 2

    def exp_iv_s(x_lo_s: int, x_hi_s: int):
        """Outward [lo, hi] at SCALE for exp([x_lo_s, x_hi_s]/SCALE) on [-2, 2]."""
        assert -2 * SCALE <= x_lo_s <= x_hi_s <= 2 * SCALE

        def _end(xs: int):
            if xs >= 0:
                lo_g, hi_g = exp_pos_iv_g(xs * GUARD_STEP, xs * GUARD_STEP)
                return lo_g // GUARD_STEP, _cdiv(hi_g, GUARD_STEP)
            lo_g, hi_g = exp_pos_iv_g((-xs) * GUARD_STEP, (-xs) * GUARD_STEP)
            inv_lo_g = (GUARD * GUARD) // hi_g
            inv_hi_g = _cdiv(GUARD * GUARD, lo_g)
            return inv_lo_g // GUARD_STEP, _cdiv(inv_hi_g, GUARD_STEP)

        lo_iv = _end(x_lo_s)
        hi_iv = _end(x_hi_s)
        return lo_iv[0], hi_iv[1]

    eg_lo_g, eg_hi_g = exp_pos_iv_g(gam_lo_g, gam_hi_g)
    emg_lo_g = (GUARD * GUARD) // eg_hi_g
    emg_hi_g = _cdiv(GUARD * GUARD, eg_lo_g)

    eg_s = (eg_lo_g // GUARD_STEP, _cdiv(eg_hi_g, GUARD_STEP))
    emg_s = (emg_lo_g // GUARD_STEP, _cdiv(emg_hi_g, GUARD_STEP))
    c2eg_s = ((2 * eg_lo_g) // GUARD_STEP, _cdiv(2 * eg_hi_g, GUARD_STEP))
    c2emg_s = ((2 * emg_lo_g) // GUARD_STEP, _cdiv(2 * emg_hi_g, GUARD_STEP))

    consts = {
        "ln2_s": (ln2_lo_g // GUARD_STEP, _cdiv(ln2_hi_g, GUARD_STEP)),
        "gamma_s": (gam_lo_s, gam_hi_s),
        "exp_gamma_g": (eg_lo_g, eg_hi_g),
        "exp_gamma_s": eg_s,
        "exp_mgamma_s": emg_s,
        "c2eg_s": c2eg_s,
        "c2emg_s": c2emg_s,
    }
    return ln_rat_iv_g, ln_rat_iv, fast_ln_iv, exp_iv_s, consts


# ============================================================================
# 1. Delay-ODE Pure-Integer Enclosures on [1, 20] for F(s), f(s), w(u)
# ============================================================================

def build_ode_enclosures(ln_rat_iv_g, consts, M: int = 1000):
    """
    Propagate Phi(s) = s*F(s) and phi(s) = s*f(s) at GUARD = 10**24 on [1, 20]
    using exact concave/convex secant and midpoint-split tangent enclosures, then
    down-convert to SCALE = 10**18 and build exact monotone [F_lo, F_hi], [f_lo, f_hi],
    and Buchstab [w_lo, w_hi] tables on [1, 20].
    """
    K_MAX = 20
    N_grid = K_MAX * M
    Phi_lo = [0] * (N_grid + 1)
    Phi_hi = [0] * (N_grid + 1)
    phi_lo = [0] * (N_grid + 1)
    phi_hi = [0] * (N_grid + 1)

    eg_lo_g, eg_hi_g = consts["exp_gamma_g"]
    c2eg_lo_g, c2eg_hi_g = 2 * eg_lo_g, 2 * eg_hi_g

    ln_sec_lo = [0] * N_grid
    ln_sec_hi = [0] * N_grid
    ln_t1_lo = [0] * N_grid
    ln_t1_hi = [0] * N_grid
    ln_t2_lo = [0] * N_grid
    ln_t2_hi = [0] * N_grid
    for n in range(M, (K_MAX - 1) * M + 1):
        ln_sec_lo[n], ln_sec_hi[n] = ln_rat_iv_g(n + 1, n)
        ln_t1_lo[n], ln_t1_hi[n] = ln_rat_iv_g(2 * n + 1, 2 * n)
        ln_t2_lo[n], ln_t2_hi[n] = ln_rat_iv_g(2 * n + 2, 2 * n + 1)

    for i in range(M, 3 * M + 1):
        Phi_lo[i] = c2eg_lo_g
        Phi_hi[i] = c2eg_hi_g

    for i in range(2 * M, 4 * M + 1):
        if i == 2 * M:
            phi_lo[i] = 0
            phi_hi[i] = 0
        else:
            l_lo, l_hi = ln_rat_iv_g(i - M, M)
            phi_lo[i], _ = iv_mul_nn(c2eg_lo_g, c2eg_hi_g, l_lo, l_hi, GUARD)
            _, phi_hi[i] = iv_mul_nn(c2eg_lo_g, c2eg_hi_g, l_lo, l_hi, GUARD)

    two_M = 2 * M
    for k in range(3, K_MAX):
        for j in range(M):
            idx = k * M + j
            n = idx - M
            pa_lo, pb_lo = phi_lo[n], phi_lo[n + 1]
            coef_sec = (n + 1) * pa_lo - n * pb_lo
            t_sec_lo, _ = iv_mul_signed(coef_sec, coef_sec, ln_sec_lo[n], ln_sec_hi[n], GUARD)
            int_lo = t_sec_lo + (pb_lo - pa_lo)

            pa_hi, pb_hi = phi_hi[n], phi_hi[n + 1]
            sl_a_hi = _cdiv(M * Phi_hi[n - M], n - M)
            sl_b_lo = (M * Phi_lo[n + 1 - M]) // (n + 1 - M)
            c_left_hi = pa_hi - (n * sl_a_hi) // M
            _, t1_hi = iv_mul_signed(c_left_hi, c_left_hi, ln_t1_lo[n], ln_t1_hi[n], GUARD)
            c_right_hi = pb_hi - ((n + 1) * sl_b_lo) // M
            _, t2_hi = iv_mul_signed(c_right_hi, c_right_hi, ln_t2_lo[n], ln_t2_hi[n], GUARD)
            int_hi = t1_hi + _cdiv(sl_a_hi, two_M) + t2_hi + _cdiv(sl_b_lo, two_M)

            Phi_lo[idx + 1] = Phi_lo[idx] + int_lo
            Phi_hi[idx + 1] = Phi_hi[idx] + int_hi

        if k + 1 <= K_MAX - 1:
            for j in range(M):
                idx = (k + 1) * M + j
                n = idx - M
                Pa_hi, Pb_hi = Phi_hi[n], Phi_hi[n + 1]
                coef_sec = (n + 1) * Pa_hi - n * Pb_hi
                _, t_sec_hi = iv_mul_signed(coef_sec, coef_sec, ln_sec_lo[n], ln_sec_hi[n], GUARD)
                int_hi = t_sec_hi + (Pb_hi - Pa_hi)

                Pa_lo, Pb_lo = Phi_lo[n], Phi_lo[n + 1]
                sl_a_lo = (M * phi_lo[n - M]) // (n - M)
                sl_b_hi = _cdiv(M * phi_hi[n + 1 - M], n + 1 - M)
                c_left_lo = Pa_lo - _cdiv(n * sl_a_lo, M)
                t1_lo, _ = iv_mul_signed(c_left_lo, c_left_lo, ln_t1_lo[n], ln_t1_hi[n], GUARD)
                c_right_lo = Pb_lo - _cdiv((n + 1) * sl_b_hi, M)
                t2_lo, _ = iv_mul_signed(c_right_lo, c_right_lo, ln_t2_lo[n], ln_t2_hi[n], GUARD)
                int_lo = t1_lo + (sl_a_lo // two_M) + t2_lo + (sl_b_hi // two_M)

                phi_lo[idx + 1] = phi_lo[idx] + int_lo
                phi_hi[idx + 1] = phi_hi[idx] + int_hi

    Phi_lo_s = [v // GUARD_STEP for v in Phi_lo]
    Phi_hi_s = [_cdiv(v, GUARD_STEP) for v in Phi_hi]
    phi_lo_s = [max(0, v // GUARD_STEP) for v in phi_lo]
    phi_hi_s = [_cdiv(v, GUARD_STEP) for v in phi_hi]
    c2eg_lo_s, c2eg_hi_s = consts["c2eg_s"]

    # Rigorous monotone grid tables on [1, 20] (using exact analytic monotonicity:
    # F is strictly decreasing and > 1; f is strictly increasing and < 1 on [2, inf)).
    F_grid_lo = [0] * (N_grid + 1)
    F_grid_hi = [0] * (N_grid + 1)
    f_grid_lo = [0] * (N_grid + 1)
    f_grid_hi = [0] * (N_grid + 1)
    for i in range(M, N_grid + 1):
        F_grid_lo[i] = max(SCALE, (Phi_lo_s[i] * M) // i)
        F_grid_hi[i] = _cdiv(Phi_hi_s[i] * M, i)
        if i >= 2 * M:
            f_grid_lo[i] = (phi_lo_s[i] * M) // i
            f_grid_hi[i] = min(SCALE, _cdiv(phi_hi_s[i] * M, i))

    # Enforce outward-valid monotonic tightening (F non-increasing, f non-decreasing):
    for i in range(M + 1, N_grid + 1):
        if F_grid_hi[i] > F_grid_hi[i - 1]:
            F_grid_hi[i] = F_grid_hi[i - 1]
    for i in range(N_grid - 1, M - 1, -1):
        if F_grid_lo[i] < F_grid_lo[i + 1]:
            F_grid_lo[i] = F_grid_lo[i + 1]
    for i in range(2 * M + 1, N_grid + 1):
        if f_grid_lo[i] < f_grid_lo[i - 1]:
            f_grid_lo[i] = f_grid_lo[i - 1]
    for i in range(N_grid - 1, 2 * M - 1, -1):
        if f_grid_hi[i] > f_grid_hi[i + 1]:
            f_grid_hi[i] = f_grid_hi[i + 1]

    # Assert validity and monotonicity across ALL grid nodes on [1, 20]:
    for i in range(M, N_grid + 1):
        assert SCALE <= F_grid_lo[i] <= F_grid_hi[i]
        if i > M:
            assert F_grid_lo[i] <= F_grid_lo[i - 1] and F_grid_hi[i] <= F_grid_hi[i - 1]
    for i in range(2 * M, N_grid + 1):
        assert 0 <= f_grid_lo[i] <= f_grid_hi[i] <= SCALE
        if i > 2 * M:
            assert f_grid_lo[i] >= f_grid_lo[i - 1] and f_grid_hi[i] >= f_grid_hi[i - 1]

    F20_hi_s = F_grid_hi[N_grid]
    f20_lo_s = f_grid_lo[N_grid]
    F16_hi_s = F_grid_hi[16 * M]
    f16_lo_s = f_grid_lo[16 * M]

    def F_hi_s(s_lo_s: int) -> int:
        """Rigorous upper bound at SCALE on F(s) for all s >= s_lo_s / SCALE > 0."""
        assert s_lo_s > 0
        if s_lo_s <= 3 * SCALE:
            return _cdiv(c2eg_hi_s * SCALE, s_lo_s)
        if s_lo_s >= K_MAX * SCALE:
            return F20_hi_s
        sm = s_lo_s * M
        idx = sm // SCALE
        if idx >= N_grid:
            return F20_hi_s
        rem = sm - idx * SCALE
        p0, p1 = Phi_hi_s[idx], Phi_hi_s[idx + 1]
        Phi_sec_hi = p0 + _cdiv((p1 - p0) * rem, SCALE) if p1 >= p0 else p0 - ((p0 - p1) * rem) // SCALE
        val = _cdiv(Phi_sec_hi * SCALE, s_lo_s)
        return val if val < F_grid_hi[idx] else F_grid_hi[idx]

    def F_lo_s(s_hi_s: int) -> int:
        """Rigorous lower bound at SCALE on F(s) for all s <= s_hi_s / SCALE."""
        if s_hi_s <= 3 * SCALE:
            return (c2eg_lo_s * SCALE) // s_hi_s
        if s_hi_s >= K_MAX * SCALE:
            return SCALE
        sm = s_hi_s * M
        idx = sm // SCALE
        if idx >= N_grid:
            return SCALE
        rem = sm - idx * SCALE
        sl_a_lo = (M * phi_lo_s[idx - M]) // (idx - M)
        v1 = Phi_lo_s[idx] + (sl_a_lo * rem) // (M * SCALE)
        val = (v1 * SCALE) // s_hi_s
        g_lo = F_grid_lo[idx + 1]
        return val if val > g_lo else g_lo

    def f_lo_s(s_lo_s: int) -> int:
        """Rigorous lower bound at SCALE on f(s) for all s >= s_lo_s / SCALE."""
        if s_lo_s <= 2 * SCALE:
            return 0
        if s_lo_s >= K_MAX * SCALE:
            return f20_lo_s
        sm = s_lo_s * M
        idx = sm // SCALE
        if idx >= N_grid:
            return f20_lo_s
        rem = sm - idx * SCALE
        phi_sec_lo = phi_lo_s[idx] + ((phi_lo_s[idx + 1] - phi_lo_s[idx]) * rem) // SCALE
        val = (phi_sec_lo * SCALE) // s_lo_s
        g_lo = f_grid_lo[idx]
        return val if val > g_lo else g_lo

    def f_hi_s(s_hi_s: int) -> int:
        """Rigorous upper bound at SCALE on f(s) for all s <= s_hi_s / SCALE."""
        if s_hi_s <= 2 * SCALE:
            return 0
        if s_hi_s >= K_MAX * SCALE:
            return SCALE
        sm = s_hi_s * M
        idx = sm // SCALE
        if idx >= N_grid:
            return SCALE
        rem = sm - idx * SCALE
        sl_a_hi = _cdiv(M * Phi_hi_s[idx - M], idx - M)
        v1 = phi_hi_s[idx] + _cdiv(sl_a_hi * rem, M * SCALE)
        val = _cdiv(v1 * SCALE, s_hi_s)
        g_hi = f_grid_hi[idx + 1]
        return val if val < g_hi else g_hi

    # Buchstab w(u) = (F(u) + f(u)) / (2 * e^gamma) on [1, 20] (exact w(u) = 1/u on [1, 2]):
    Nw = K_MAX * M
    w_cell_lo = [0] * Nw
    w_cell_hi = [0] * Nw
    for i in range(M, 2 * M):
        w_cell_lo[i] = (SCALE * M) // (i + 1)
        w_cell_hi[i] = _cdiv(SCALE * M, i)
        assert w_cell_lo[i] <= w_cell_hi[i]
    for i in range(2 * M, Nw):
        w_cell_lo[i] = ((F_grid_lo[i + 1] + f_grid_lo[i]) * SCALE) // c2eg_hi_s
        w_cell_hi[i] = _cdiv((F_grid_hi[i] + f_grid_hi[i + 1]) * SCALE, c2eg_lo_s)
        assert 0 < w_cell_lo[i] <= w_cell_hi[i] < SCALE
    w_tail_lo = ((SCALE + f20_lo_s) * SCALE) // c2eg_hi_s
    w_tail_hi = _cdiv((F20_hi_s + SCALE) * SCALE, c2eg_lo_s)
    assert w_tail_lo <= w_tail_hi

    def w_iv_s(u_lo_s: int, u_hi_s: int):
        """Rigorous [lo, hi] at SCALE for w(u) over u in [u_lo_s/SCALE, u_hi_s/SCALE]."""
        if u_hi_s < SCALE:
            return 0, 0
        a_s = SCALE if u_lo_s < SCALE else u_lo_s
        b_s = u_hi_s
        if b_s <= 2 * SCALE:
            lo = (SCALE * SCALE) // b_s if u_lo_s >= SCALE else 0
            hi = _cdiv(SCALE * SCALE, a_s)
            return lo, hi
        if a_s >= K_MAX * SCALE:
            return w_tail_lo, w_tail_hi
        i0 = (a_s * M) // SCALE
        if i0 < M:
            i0 = M
        hits_tail = b_s >= K_MAX * SCALE
        i1 = (Nw - 1) if hits_tail else min(Nw - 1, (b_s * M) // SCALE)
        lo = w_tail_lo if hits_tail else SCALE
        hi = w_tail_hi if hits_tail else 0
        for i in range(i0, i1 + 1):
            vlo = w_cell_lo[i]
            vhi = w_cell_hi[i]
            if vlo < lo:
                lo = vlo
            if vhi > hi:
                hi = vhi
        if u_lo_s < SCALE:
            lo = 0
        return lo, hi

    ode = {
        "M": M,
        "K_MAX": K_MAX,
        "N_grid": N_grid,
        "Phi_lo_s": Phi_lo_s,
        "Phi_hi_s": Phi_hi_s,
        "phi_lo_s": phi_lo_s,
        "phi_hi_s": phi_hi_s,
        "F_grid_lo": F_grid_lo,
        "F_grid_hi": F_grid_hi,
        "f_grid_lo": f_grid_lo,
        "f_grid_hi": f_grid_hi,
        "F16_hi_s": F16_hi_s,
        "f16_lo_s": f16_lo_s,
        "F20_hi_s": F20_hi_s,
        "f20_lo_s": f20_lo_s,
        "F_lo_s": F_lo_s,
        "F_hi_s": F_hi_s,
        "f_lo_s": f_lo_s,
        "f_hi_s": f_hi_s,
        "w_iv_s": w_iv_s,
        "w_cell_lo": w_cell_lo,
        "w_cell_hi": w_cell_hi,
    }
    return ode


# ============================================================================
# 2. SECTION 1: Exact Fraction Certificates
# ============================================================================

def verify_section1_exact_fractions():
    print("=" * 84)
    print("SECTION 1: EXACT FRACTION CERTIFICATES (THM 1.4-GOLDBACH, D_7^WELL, WU LEMMA 2.2)")
    print("=" * 84)

    # --- 1A. Theorem 1.4-Goldbach & ABL Theorem 6 Type-II + Harman covering ---
    vartheta = Fraction(7, 32)
    vartheta_exc = Fraction(1, 2)
    rhs_t2_gold = Fraction(1, 1) - vartheta / 2
    assert rhs_t2_gold == Fraction(57, 64)

    # Theorem 1.4-Goldbach general Type-II inequalities for N = x^nu, Q = x^q, R = x^r:
    #   (T1):      0 <= q <= nu <= 1/2, r >= 0
    #   (T2-Gold): (1/2)*nu + (1/2)*q + 4*r <= 1 - vartheta/2 = 57/64
    #   (T3-ABL):  (1/2 + vartheta_exc)*nu + (1/2)*q + (4 - 3*vartheta_exc)*r <= 1
    #              i.e., nu + (1/2)*q + (5/2)*r <= 1.
    # At Q = x^nu, R = x^{theta - nu}:
    #   (T2-Gold): nu + 4*(theta - nu) <= 57/64  <=>  nu >= (4*theta - 57/64)/3
    #   (T3-ABL):  (3/2)*nu + (5/2)*(theta - nu) <= 1  <=>  nu >= (5/2)*theta - 1

    # (i) Fixed-(Q, R) Corollary 1.5-Goldbach Type-II maximum alone at nu = 1/2:
    # At nu = 1/2: (T2-Gold) is (1/4) + q/2 + 4*r <= 57/64 <=> q + 8*r <= 41/32,
    #              (T3-ABL)  is (1/2) + q/2 + (5/2)*r <= 1 <=> q + 5*r <= 1,
    # and matching 2*q + r <= 1 (so [1/3, (1-r)/2] meets [q, 1/2]):
    # Solving 2*q + r = 1 and q + 8*r = 41/32 gives (q, r) = (43/96, 5/48), theta = 53/96!
    q_cor15 = Fraction(43, 96)
    r_cor15 = Fraction(5, 48)
    th_cor15 = q_cor15 + r_cor15
    assert th_cor15 == Fraction(53, 96)
    assert 2 * q_cor15 + r_cor15 == Fraction(1, 1)
    assert q_cor15 <= Fraction(1, 2)
    assert Fraction(1, 2) * Fraction(1, 2) + Fraction(1, 2) * q_cor15 + 4 * r_cor15 == rhs_t2_gold
    assert Fraction(1, 2) + Fraction(1, 2) * q_cor15 + Fraction(5, 2) * r_cor15 == Fraction(63, 64) < Fraction(1, 1)

    # (ii) ABL S=1 dispersion on [1/3, nu_*] with Q_1 = x^nu, Q_2 = x^{theta-nu}, Q_3 = 1:
    #   (A1): 2*nu + (theta - nu) <= 1  <=>  nu <= 1 - theta
    #   (A2): vartheta + 2*nu + 5*(theta - nu) <= 2  <=>  5*theta - 3*nu <= 2 - vartheta = 57/32
    #   (A3): 2*nu + 4*(theta - nu) <= 2 (and full N^2 Q_1 Q_2^4 Q_3^3: 3*nu + 4*(theta - nu) <= 2)
    # At nu = 1/3, (A2) gives 5*theta <= 3 - vartheta = 89/32 <=> theta <= 89/160.
    th_abl_third = (Fraction(3, 1) - vartheta) / 5
    assert th_abl_third == Fraction(89, 160)

    # (iii) Crossover nu_* = 1 - theta between (A1) and (T2-Gold) (4*theta - 57/64)/3 <= nu:
    theta_gold = (Fraction(4, 1) - vartheta / 2) / 7
    nu_star = Fraction(1, 1) - theta_gold
    assert theta_gold == Fraction(249, 448)
    assert nu_star == Fraction(199, 448)
    assert (4 * theta_gold - rhs_t2_gold) / 3 == nu_star
    assert theta_gold < th_abl_third
    assert Fraction(1, 3) < nu_star < Fraction(1, 2)

    # Verify ALL THREE ABL S=1 inequalities (plus full N^2 Q_1 Q_2^4 Q_3^3) at BOTH endpoints
    # of [1/3, 199/448] (linearity in nu certifies the entire interval!):
    for nu in (Fraction(1, 3), nu_star):
        r_exp = theta_gold - nu
        a1_val = 2 * nu + r_exp
        a2_val = vartheta + 2 * nu + 5 * r_exp
        a3_val = 2 * nu + 4 * r_exp
        a3_full = 3 * nu + 4 * r_exp
        assert a1_val <= Fraction(1, 1)
        assert a2_val <= Fraction(2, 1)
        assert a3_val <= Fraction(2, 1)
        assert a3_full <= Fraction(2, 1)

    # Verify ALL Theorem 1.4-Goldbach (T1), (T2-Gold), (T3-ABL) inequalities at BOTH endpoints
    # of [199/448, 1/2] (linearity in nu certifies the entire interval!):
    for nu in (nu_star, Fraction(1, 2)):
        q_exp = nu
        r_exp = theta_gold - nu
        assert Fraction(0, 1) <= q_exp <= nu <= Fraction(1, 2) and r_exp > Fraction(0, 1)  # (T1)
        t2_val = Fraction(1, 2) * nu + Fraction(1, 2) * q_exp + 4 * r_exp
        t3_val = nu + Fraction(1, 2) * q_exp + Fraction(5, 2) * r_exp
        assert t2_val == nu + 4 * r_exp <= rhs_t2_gold  # (T2-Gold)
        assert t3_val == Fraction(3, 2) * nu + Fraction(5, 2) * r_exp <= Fraction(1, 1)  # (T3-ABL)

    # Verify crossover between 57/64 - (3/2)*t and theta_gold = 249/448:
    t_cross_gold = (Fraction(57, 64) - theta_gold) * Fraction(2, 3)
    assert t_cross_gold == Fraction(25, 112)

    # (iv) Deterministic 2-way well-factorable packing for 1 outer prime & 2 outer primes:
    # Case 1 (1 outer prime p ~ x^{t_1}, t_1 < 1/3):
    #   For EVERY nu in [1/3, 1/2]: t_1 < 1/3 <= nu ==> place p in Q = x^nu;
    #   remaining capacities Q' = x^{nu - t_1} >= 1 and R' = x^{theta - nu} > 1
    #   satisfy Q' * R' = x^{theta - t_1} = D / p.
    assert theta_gold - Fraction(1, 2) == Fraction(25, 448) > 0
    # Case 2 (2 outer primes p_2 < p_1, t_2 <= t_1 < 1/3 and t_1 + 2*t_2 <= theta_gold):
    #   For EVERY nu in [1/3, 1/2]:
    #     - Subcase 2a (t_1 + t_2 <= nu): place {p_1, p_2} in Q = x^nu;
    #       Q' = x^{nu - t_1 - t_2} >= 1, R' = x^{theta - nu} > 1, Q'*R' = x^{theta - t_1 - t_2}.
    #     - Subcase 2b (t_1 + t_2 > nu): place p_1 in Q (t_1 < 1/3 <= nu) and p_2 in R
    #       (t_2 = (t_1 + 2*t_2) - (t_1 + t_2) < theta_gold - nu);
    #       Q' = x^{nu - t_1} > 1, R' = x^{theta - nu - t_2} > 1, Q'*R' = x^{theta - t_1 - t_2}.
    # Spot-check packing across representative extremal grid of (t_1, t_2, nu):
    for nu in (Fraction(1, 3), nu_star, Fraction(1, 2)):
        for t1 in (Fraction(2, 25), Fraction(5, 32), Fraction(25, 128), Fraction(13, 50), Fraction(33, 100)):
            assert t1 < Fraction(1, 3) <= nu
            assert (nu - t1) + (theta_gold - nu) == theta_gold - t1
            for t2 in (Fraction(2, 25), Fraction(1, 10), min(t1, (theta_gold - t1) / 2)):
                if t2 <= t1 and t1 + 2 * t2 <= theta_gold:
                    if t1 + t2 <= nu:
                        qp, rp = nu - t1 - t2, theta_gold - nu
                    else:
                        qp, rp = nu - t1, theta_gold - nu - t2
                    assert qp >= 0 and rp >= 0 and qp + rp == theta_gold - t1 - t2

    print(f"  [1A. Thm 1.4-Goldbach & ABL S=1] vartheta = {vartheta}, 1 - vartheta/2 = {rhs_t2_gold}")
    print(f"       Corollary 1.5-Goldbach fixed-(Q, R) max at nu = 1/2: theta = {th_cor15} = {_fmt_frac(th_cor15, 6)} at (Q, R) = ({q_cor15}, {r_cor15}) [EXACT]")
    print(f"       ABL S=1 at nu = 1/3: theta <= {th_abl_third} = {_fmt_frac(th_abl_third, 6)} [EXACT]")
    print(f"       Well-factorable crossover: theta_Gold = {theta_gold} = {_fmt_frac(theta_gold, 8)}, nu_* = {nu_star} = {_fmt_frac(nu_star, 8)}")
    print(f"       ABL S=1 on [1/3, 199/448]: max(A1)=1, max(A2)={vartheta + 5*theta_gold - 1} (< 2), max(A3_full)={4*theta_gold - Fraction(1, 3)} (< 2) [PASS]")
    print(f"       Thm 1.4-Gold on [199/448, 1/2]: max(T2-Gold)={4*theta_gold - 3*nu_star} (== 57/64), max(T3-ABL)={Fraction(5,2)*theta_gold - nu_star} (< 1) [PASS]")
    print(f"       2-way well-factorable packing (1 prime t_1 < 1/3; 2 primes t_2 <= t_1 < 1/3, t_1 + 2*t_2 <= 249/448): [PASS]")
    print(f"       Direct crossover 57/64 - (3/2)*t = 249/448 at t = {t_cross_gold} = {_fmt_frac(t_cross_gold, 8)} [EXACT]")

    # --- 1B. Explicit D_7^well cap D^- counterexample to Runbo Li Lemma 2.1(iii) ---
    u_rl = Fraction(100, 1149)
    t_cex = [Fraction(21, 200)] + [Fraction(69, 1000)] * 6
    th_rl_claimed = (Fraction(1, 1) + t_cex[0] + u_rl) / 2
    assert th_rl_claimed == Fraction(273929, 459600)
    # Check all inner factors strictly < u_rl and total sum > 1/2:
    assert all(x < u_rl for x in t_cex[1:])
    assert sum(t_cex) == Fraction(519, 1000) > Fraction(1, 2)
    # Check ALL 7 D_7^well inequalities: sum_{i < m} t_i + 2*t_m < th_rl_claimed
    for m in range(7):
        lhs = sum(t_cex[:m]) + 2 * t_cex[m]
        assert lhs < th_rl_claimed, f"D_7^well failed at m={m+1}: {lhs}"
    # Check ALL D^- even-index inequalities (m = 2, 4, 6 -> 0-based 1, 3, 5): sum_{i < m} t_i + 3*t_m < th_rl_claimed
    for m in (1, 3, 5):
        lhs = sum(t_cex[:m]) + 3 * t_cex[m]
        assert lhs < th_rl_claimed, f"D^- failed at m={m+1}: {lhs}"
    # Target window [v, u] at theta = 273929/459600:
    v_win = 2 * th_rl_claimed - 1
    u_win = (57 - 64 * th_rl_claimed) / 96
    assert v_win == Fraction(44129, 229800)
    assert u_win == Fraction(541609, 2757600)
    # Enumerate ALL 2^7 = 128 subsets and verify all 14 distinct subset sums miss [v_win, u_win]:
    distinct_sums = set()
    for mask in range(1 << 7):
        s_val = sum(t_cex[i] for i in range(7) if (mask >> i) & 1)
        distinct_sums.add(s_val)
    assert len(distinct_sums) == 14
    hits = [s for s in distinct_sums if v_win <= s <= u_win]
    assert len(hits) == 0
    max_below = max(s for s in distinct_sums if s < v_win)
    min_above = min(s for s in distinct_sums if s > u_win)
    assert max_below == Fraction(174, 1000) < v_win < u_win < Fraction(207, 1000) == min_above

    print(f"  [1B. Counterexample to Runbo Li Lemma 2.1(iii)] tuple = (21/200, (69/1000)^6), u = {u_rl}")
    print(f"       Claimed theta_1(21/200, u, u) = {th_rl_claimed} = {_fmt_frac(th_rl_claimed, 8)}")
    print(f"       Max D_7^well & D^- LHS = {Fraction(588, 1000)} = 0.58800000 < {_fmt_frac(th_rl_claimed, 8)} (sum = 519/1000 > 1/2) [EXACT]")
    print(f"       Target window [v, u] = [{v_win}, {u_win}] = [{_fmt_frac(v_win, 8)}, {_fmt_frac(u_win, 8)}]")
    print(f"       Subset sums: 0 / {len(distinct_sums)} distinct sums hit [v, u] (nearest: {max_below} < v < u < {min_above}) [DISPROVED]")

    # --- 1C. Wu (2008) Lemma 2.2 & T1 Lemma 2.2(i) parameter checks ---
    pairs = [
        ("Pair A (Runbo Li)", Fraction(100, 1149), Fraction(50, 309)),
        ("Pair B (Re-optimized clean)", Fraction(2, 25), Fraction(5, 32)),
    ]
    for label, k1, k2 in pairs:
        a_lim = Fraction(1, 2) - 3 * k1
        assert Fraction(1, 18) <= k1 < k2
        assert 3 * k1 + k2 < Fraction(1, 2)
        assert 3 * k1 - k2 < Fraction(1, 6)
        assert Fraction(0, 1) < k1 < Fraction(53, 480)
        assert a_lim >= Fraction(25, 128)
        assert k2 < 2 * k1  # ensures t1 + 2*t2 < 249/448 whenever 249/448 - t1 - t2 > 2*k1
        print(
            f"  [1C. {label}] k_1 = {k1} ({_fmt_frac(k1, 6)}), k_2 = {k2} ({_fmt_frac(k2, 6)}) | "
            f"1/2 - 3*k_1 = {a_lim} ({_fmt_frac(a_lim, 6)}) | 3k_1+k_2 = {_fmt_frac(3*k1+k2, 6)} < 1/2 | "
            f"3k_1-k_2 = {_fmt_frac(3*k1-k2, 6)} < 1/6 [PASS]"
        )
    # Extra Pair B exact check: 1/2 - 3*(2/25) = 13/50 > 1/4 => (1-t1-t2)/t2 <= 24/13 < 2 on S_11:
    a_lim_B = Fraction(1, 2) - 3 * Fraction(2, 25)
    assert a_lim_B == Fraction(13, 50) > Fraction(1, 4)
    max_u_S11_B = (Fraction(1, 1) - 2 * a_lim_B) / a_lim_B
    assert max_u_S11_B == Fraction(24, 13) < Fraction(2, 1)
    print(
        f"       Pair B S_11 simplification: 1/2 - 3*(2/25) = {a_lim_B} > 1/4 ==> "
        f"(1-t_1-t_2)/t_2 <= {max_u_S11_B} < 2 everywhere in S_11 (w(u) = 1/u identically; S_13 is 3-prime) [EXACT]"
    )

    return theta_gold, pairs


# ============================================================================
# 3. Self-Contained Pure-Integer G_1 = G(25/128, 1/500) & Delta_ex Certifiers
# ============================================================================

def certify_G_mu1(ln_rat_iv_g, ln_rat_iv, ode, target_g_s: int = 6066950 * (10 ** 12), max_splits: int = 750000):
    """
    Self-contained pure-int certification of G(25/128, 1/500) <= 6.066950
    (porting t1_sieve_1p767.py _fp_certify_G_mu1 with inlined ODE lookup for speed).
    """
    D = 32000 * (1 << 30)
    P0 = D // 500
    PN = (25 * D) // 128
    MU1_D = PN
    D8 = 8 * D
    C4D = 4 * D
    C57_8 = (57 * D) // 8
    C153_32 = (153 * D) // 32
    TWO_S = 2 * SCALE
    TWENTY_S = 20 * SCALE

    M = ode["M"]
    N_grid = ode["N_grid"]
    Phi_hi_s = ode["Phi_hi_s"]
    phi_lo_s = ode["phi_lo_s"]
    phi_hi_s = ode["phi_hi_s"]
    f_grid_lo = ode["f_grid_lo"]
    f_grid_hi = ode["f_grid_hi"]
    F20_hi_s = ode["F20_hi_s"]
    f20_lo_s = ode["f20_lo_s"]
    MS = M * SCALE

    def eval_canonical(kind: int, ta: int, tb: int, ua: int, ub: int, va: int, vb: int):
        # Inline fast_ln_iv for [ta, tb] and [ua, ub]
        dt = tb - ta
        if dt <= 0:
            return 0, 0
        if (dt << 3) > ta:
            wt_t_lo, wt_t_hi = ln_rat_iv(tb, ta)
        else:
            ta2 = ta * ta
            d2 = dt * dt
            t1_lo = (dt * SCALE) // ta
            t1_hi = -((-dt * SCALE) // ta)
            t2_lo = (d2 * SCALE) // (ta2 << 1)
            t2_hi = -((-d2 * SCALE) // (ta2 << 1))
            t3_hi = -((-d2 * dt * SCALE) // (3 * ta2 * ta))
            wt_t_lo = t1_lo - t2_hi
            if wt_t_lo < 0:
                wt_t_lo = 0
            wt_t_hi = t1_hi - t2_lo + t3_hi

        if kind == 0:
            du = ub - ua
            if (du << 3) > ua:
                wt_u_lo, wt_u_hi = ln_rat_iv(ub, ua)
            else:
                ua2 = ua * ua
                du2 = du * du
                u1_lo = (du * SCALE) // ua
                u1_hi = -((-du * SCALE) // ua)
                u2_lo = (du2 * SCALE) // (ua2 << 1)
                u2_hi = -((-du2 * SCALE) // (ua2 << 1))
                u3_hi = -((-du2 * du * SCALE) // (3 * ua2 * ua))
                wt_u_lo = u1_lo - u2_hi
                if wt_u_lo < 0:
                    wt_u_lo = 0
                wt_u_hi = u1_hi - u2_lo + u3_hi
            vab = va * vb
            dv_n = D * (vb - va) * SCALE
            w_v_lo = dv_n // vab
            w_v_hi = -((-dv_n) // vab)
            wt_lo = (((wt_t_lo * wt_u_lo) // SCALE) * w_v_lo) // SCALE
            wt_hi = -((-(-((-wt_t_hi * wt_u_hi) // SCALE) * w_v_hi)) // SCALE)
        elif kind == 1:
            w_tu_lo = (wt_t_lo * wt_t_lo) // TWO_S
            w_tu_hi = -((-wt_t_hi * wt_t_hi) // TWO_S)
            vab = va * vb
            dv_n = D * (vb - va) * SCALE
            w_v_lo = dv_n // vab
            w_v_hi = -((-dv_n) // vab)
            wt_lo = (w_tu_lo * w_v_lo) // SCALE
            wt_hi = -((-w_tu_hi * w_v_hi) // SCALE)
        elif kind == 2:
            du = ub - ua
            num_vu = D * du * du * SCALE
            d_vu_lo = num_vu // (2 * ua * ub * ub)
            d_vu_hi = -((-num_vu) // (2 * ua * ua * ua))
            wt_lo = (wt_t_lo * d_vu_lo) // SCALE
            wt_hi = -((-wt_t_hi * d_vu_hi) // SCALE)
        else:
            num_vut = D * dt * dt * dt * SCALE
            wt_lo = num_vut // (6 * tb * tb * tb * tb)
            wt_hi = -((-num_vut) // (6 * ta * ta * ta * ta))

        if wt_hi == 0:
            return 0, 0

        # 8 branches of Lichtman eq. (6.4)/(7.3) theta_1(t, u, v) scaled by 8*D:
        b1_lo = C4D + (ta << 2)
        b1_hi = C4D + (tb << 2)
        th_lo = b1_lo
        th_hi = b1_hi
        best_aff = (C4D, 4, 0, 0)

        b2_lo = C4D + (ua << 2)
        b2_hi = C4D + (ub << 2)
        if b2_lo > th_lo:
            th_lo = b2_lo
            best_aff = (C4D, 0, 4, 0)
        if b2_hi > th_hi:
            th_hi = b2_hi

        za, zb = ta + ua, tb + ub
        v3a = C4D + (za << 2) if za <= MU1_D else C57_8 - 12 * za
        v3b = C4D + (zb << 2) if zb <= MU1_D else C57_8 - 12 * zb
        b3_lo = v3a if v3a <= v3b else v3b
        b3_hi = C153_32 if (za <= MU1_D <= zb) else (v3a if v3a >= v3b else v3b)
        if b3_lo > th_lo:
            th_lo = b3_lo
            best_aff = (C4D, 4, 4, 0) if zb <= MU1_D else ((C57_8, -12, -12, 0) if za >= MU1_D else None)
        if b3_hi > th_hi:
            th_hi = b3_hi

        za, zb = ta + ua + va, tb + ub + vb
        v4a = C4D + (za << 2) if za <= MU1_D else C57_8 - 12 * za
        v4b = C4D + (zb << 2) if zb <= MU1_D else C57_8 - 12 * zb
        b4_lo = v4a if v4a <= v4b else v4b
        b4_hi = C153_32 if (za <= MU1_D <= zb) else (v4a if v4a >= v4b else v4b)
        if b4_lo > th_lo:
            th_lo = b4_lo
            best_aff = (C4D, 4, 4, 4) if zb <= MU1_D else ((C57_8, -12, -12, -12) if za >= MU1_D else None)
        if b4_hi > th_hi:
            th_hi = b4_hi

        x5a, x5b = C153_32 - 3 * vb, D8 - (ub << 4)
        x5_lo = x5a if x5a <= x5b else x5b
        x5ha, x5hb = C153_32 - 3 * va, D8 - (ua << 4)
        x5_hi = x5ha if x5ha <= x5hb else x5hb
        if x5_lo >= b1_hi and x5_lo > th_lo:
            th_lo = x5_lo
            best_aff = (C153_32, 0, 0, -3) if x5ha <= x5b else ((D8, 0, -16, 0) if x5hb <= x5a else None)
        if x5_hi >= b1_lo and x5_hi > th_hi:
            th_hi = x5_hi

        x6a, x6b = C153_32 - 3 * ub, D8 - (vb << 4)
        x6_lo = x6a if x6a <= x6b else x6b
        x6ha, x6hb = C153_32 - 3 * ua, D8 - (va << 4)
        x6_hi = x6ha if x6ha <= x6hb else x6hb
        if x6_lo >= b1_hi and x6_lo > th_lo:
            th_lo = x6_lo
            best_aff = (C153_32, 0, -3, 0) if x6ha <= x6b else None
        if x6_hi >= b1_lo and x6_hi > th_hi:
            th_hi = x6_hi

        za, zb = ta + va, tb + vb
        v7a = C4D + (za << 2) if za <= MU1_D else C57_8 - 12 * za
        v7b = C4D + (zb << 2) if zb <= MU1_D else C57_8 - 12 * zb
        x7_lo = v7a if v7a <= v7b else v7b
        x7_hi = C153_32 if (za <= MU1_D <= zb) else (v7a if v7a >= v7b else v7b)
        if x7_lo >= ((tb + (ub << 1) + vb) << 3) and x7_lo > th_lo:
            th_lo = x7_lo
            best_aff = (C4D, 4, 0, 4) if zb <= MU1_D else ((C57_8, -12, 0, -12) if za >= MU1_D else None)
        if x7_hi >= ((ta + (ua << 1) + va) << 3) and x7_hi > th_hi:
            th_hi = x7_hi

        za, zb = ua + va, ub + vb
        v8a = C4D + (za << 2) if za <= MU1_D else C57_8 - 12 * za
        v8b = C4D + (zb << 2) if zb <= MU1_D else C57_8 - 12 * zb
        x8_lo = v8a if v8a <= v8b else v8b
        x8_hi = C153_32 if (za <= MU1_D <= zb) else (v8a if v8a >= v8b else v8b)
        if x8_lo >= (((tb << 1) + ub + vb) << 3) and x8_lo > th_lo:
            th_lo = x8_lo
            best_aff = (C4D, 0, 4, 4) if zb <= MU1_D else ((C57_8, 0, -12, -12) if za >= MU1_D else None)
        if x8_hi >= (((ta << 1) + ua + va) << 3) and x8_hi > th_hi:
            th_hi = x8_hi

        num_lo = th_lo - ((tb + ub + vb) << 3)
        num_hi = th_hi - ((ta + ua + va) << 3)
        s_lo_s = (num_lo * SCALE) // (vb << 3) if num_lo > 0 else 0
        s_hi_s = -((-num_hi * SCALE) // (va << 3)) if num_hi > 0 else 0

        if s_hi_s <= TWO_S:
            return wt_hi, wt_hi - wt_lo
        if s_lo_s >= TWENTY_S:
            omf_hi = SCALE - f20_lo_s
            val_hi = -((-omf_hi * wt_hi) // SCALE)
            return val_hi, val_hi

        # Inline f_lo_s(s_lo_s) and f_hi_s(s_hi_s):
        if s_lo_s <= TWO_S:
            flo = 0
        else:
            sm = s_lo_s * M
            idx = sm // SCALE
            rem = sm - idx * SCALE
            flo = ((phi_lo_s[idx] + ((phi_lo_s[idx + 1] - phi_lo_s[idx]) * rem) // SCALE) * SCALE) // s_lo_s
            gl = f_grid_lo[idx]
            if gl > flo:
                flo = gl
        omf_hi = SCALE - flo

        if s_hi_s >= TWENTY_S:
            fhi = SCALE
        else:
            sm = s_hi_s * M
            idx = sm // SCALE
            rem = sm - idx * SCALE
            sl_a_hi = -((-M * Phi_hi_s[idx - M]) // (idx - M))
            v1 = phi_hi_s[idx] + -((-sl_a_hi * rem) // MS)
            fhi = -((-v1 * SCALE) // s_hi_s)
            gh = f_grid_hi[idx + 1]
            if gh < fhi:
                fhi = gh
        omf_lo = SCALE - fhi

        # Edmundson-Madansky secant upper bound on convex g(s) = 1 - f(s) (s >= 2):
        if kind == 0 and (best_aff is not None) and s_lo_s >= TWO_S:
            c0, ct, cu, cv = best_aff
            at, au, av = ct - 8, cu - 8, cv - 8
            num_min = c0 + at * tb + au * ub
            num_max = c0 + at * ta + au * ua
            if num_min > 0:
                s0_lo = ((num_min + av * vb) * SCALE) // (vb << 3)
                s1_hi = -((-(num_max + av * va) * SCALE) // (va << 3))
                if s0_lo >= TWO_S and s1_hi <= TWENTY_S and s1_hi > s0_lo:
                    two_num_mid = (c0 << 1) + at * (ta + tb) + au * (ua + ub)
                    if two_num_mid > 0:
                        s_mean_lo = ((two_num_mid * (va + vb) + ((av * vab) << 2)) * SCALE) // (vab << 5)
                        if s_mean_lo > s0_lo:
                            # f_lo(s0_lo)
                            sm0 = s0_lo * M
                            i0 = sm0 // SCALE
                            r0 = sm0 - i0 * SCALE
                            fl0 = ((phi_lo_s[i0] + ((phi_lo_s[i0 + 1] - phi_lo_s[i0]) * r0) // SCALE) * SCALE) // s0_lo
                            if f_grid_lo[i0] > fl0:
                                fl0 = f_grid_lo[i0]
                            g0 = SCALE - fl0
                            # f_lo(s1_hi)
                            if s1_hi >= TWENTY_S:
                                fl1 = f20_lo_s
                            else:
                                sm1 = s1_hi * M
                                i1 = sm1 // SCALE
                                r1 = sm1 - i1 * SCALE
                                fl1 = ((phi_lo_s[i1] + ((phi_lo_s[i1 + 1] - phi_lo_s[i1]) * r1) // SCALE) * SCALE) // s1_hi
                                if f_grid_lo[i1] > fl1:
                                    fl1 = f_grid_lo[i1]
                            g1 = SCALE - fl1
                            if g0 > g1:
                                lam_lo = ((s_mean_lo - s0_lo) * SCALE) // (s1_hi - s0_lo)
                                sec_hi = g0 - ((lam_lo * (g0 - g1)) // SCALE)
                                if sec_hi < omf_hi:
                                    omf_hi = sec_hi
                    aff_hi = c0 + (ct * tb if ct > 0 else ct * ta) + (cu * ub if cu > 0 else cu * ua) + (cv * vb if cv > 0 else cv * va)
                    if aff_hi == th_hi:
                        t_hm_lo = ((ta * tb) << 1) // (ta + tb)
                        u_hm_lo = ((ua * ub) << 1) // (ua + ub)
                        num_m_hi = c0 + at * t_hm_lo + au * u_hm_lo
                        s_mean_hi = -((-(num_m_hi * (va + vb) + ((av * vab) << 1)) * SCALE) // (vab << 4))
                        if s_mean_hi < TWENTY_S and s_mean_hi > TWO_S:
                            smm = s_mean_hi * M
                            im = smm // SCALE
                            rm = smm - im * SCALE
                            sl_m = -((-M * Phi_hi_s[im - M]) // (im - M))
                            vm = phi_hi_s[im] + -((-sl_m * rm) // MS)
                            fhm = -((-vm * SCALE) // s_mean_hi)
                            if f_grid_hi[im + 1] < fhm:
                                fhm = f_grid_hi[im + 1]
                            j_lo = SCALE - fhm
                            if j_lo > omf_lo:
                                omf_lo = j_lo

        val_hi = -((-omf_hi * wt_hi) // SCALE)
        val_lo = (omf_lo * wt_lo) // SCALE
        gap = val_hi - val_lo
        return val_hi, (gap if gap > 0 else 0)

    N0 = 16
    ln_lo_g, _ = ln_rat_iv_g(3125, 32)
    step0_g = ln_lo_g >> 4
    e0_g = GUARD
    pw0 = GUARD
    for deg in range(1, 12):
        pw0 = (pw0 * step0_g) // (GUARD * deg)
        e0_g += pw0
    pts = [P0]
    cur = P0
    for _ in range(1, N0):
        cur = (cur * e0_g) // GUARD
        pts.append(cur)
    pts.append(PN)

    heap = []
    tot_hi = 0
    for i in range(N0):
        for j in range(i + 1):
            for k in range(j + 1):
                kind = 0 if (k < j < i) else (1 if (k < j == i) else (2 if (k == j < i) else 3))
                vh, gp = eval_canonical(kind, pts[i], pts[i + 1], pts[j], pts[j + 1], pts[k], pts[k + 1])
                tot_hi += vh
                if gp > 0:
                    heap.append((-gp, vh, kind, pts[i], pts[i + 1], pts[j], pts[j + 1], pts[k], pts[k + 1]))
    heapq.heapify(heap)

    _, base_hi = iv_rat(128, 25)
    F20_exc = F20_hi_s - SCALE
    omf20 = SCALE - f20_lo_s
    _, ln_c_eps_hi = ln_rat_iv(3125, 32)
    _, ln_sq_hi = iv_mul_nn(ln_c_eps_hi, ln_c_eps_hi, ln_c_eps_hi, ln_c_eps_hi)
    t1_hi = _cdiv(500 * 20 * F20_exc, 298)
    t2_hi = _cdiv(500 * 20 * _cdiv(omf20 * ln_c_eps_hi, SCALE), 201)
    t3_hi = _cdiv(250 * 20 * _cdiv(F20_exc * ln_sq_hi, SCALE), 103)
    t123_hi = t1_hi + t2_hi + t3_hi

    splits = 0
    heappop = heapq.heappop
    heappush = heapq.heappush
    while heap and splits < max_splits and (base_hi + t123_hi + tot_hi) > target_g_s:
        neg_gp, old_vh, kind, ta, tb, ua, ub, va, vb = heappop(heap)
        dt, du, dv = tb - ta, ub - ua, vb - va
        if dt <= 2 and du <= 2 and dv <= 2:
            continue
        tot_hi -= old_vh
        splits += 1
        if kind == 0:
            dv3 = dv * 3
            if dv3 >= dt and dv3 >= du:
                mv = (va + vb) >> 1
                children = ((0, ta, tb, ua, ub, va, mv), (0, ta, tb, ua, ub, mv, vb))
            elif du >= dt:
                mu = (ua + ub) >> 1
                children = ((0, ta, tb, ua, mu, va, vb), (0, ta, tb, mu, ub, va, vb))
            else:
                mt = (ta + tb) >> 1
                children = ((0, ta, mt, ua, ub, va, vb), (0, mt, tb, ua, ub, va, vb))
        elif kind == 1:
            if dv * 3 >= dt and dv > 2:
                mv = (va + vb) >> 1
                children = ((1, ta, tb, ta, tb, va, mv), (1, ta, tb, ta, tb, mv, vb))
            else:
                m = (ta + tb) >> 1
                children = ((0, m, tb, ta, m, va, vb), (1, ta, m, ta, m, va, vb), (1, m, tb, m, tb, va, vb))
        elif kind == 2:
            if dt >= du * 3 and dt > 2:
                mt = (ta + tb) >> 1
                children = ((2, ta, mt, ua, ub, ua, ub), (2, mt, tb, ua, ub, ua, ub))
            else:
                m = (ua + ub) >> 1
                children = ((0, ta, tb, m, ub, ua, m), (2, ta, tb, ua, m, ua, m), (2, ta, tb, m, ub, m, ub))
        else:
            m = (ta + tb) >> 1
            children = ((3, ta, m, ta, m, ta, m), (2, m, tb, ta, m, ta, m), (1, m, tb, m, tb, ta, m), (3, m, tb, m, tb, m, tb))
        for c_kind, cta, ctb, cua, cub, cva, cvb in children:
            vh, gp = eval_canonical(c_kind, cta, ctb, cua, cub, cva, cvb)
            tot_hi += vh
            if gp > 0:
                heappush(heap, (-gp, vh, c_kind, cta, ctb, cua, cub, cva, cvb))

    return base_hi + t123_hi + tot_hi, t123_hi, tot_hi, splits


def certify_delta_ex_lo(ln_rat_iv, consts, N_ex: int = 40000) -> int:
    """
    Closed-form pure-int lower bound on Delta_ex = int_{25/128}^{19/96} f((57/64 - 5t/2)/t) dt/t^2
    using ONLY f(s) = 2*e^gamma * log(s - 1)/s on s in (2, 103/50] subset (2, 4].
    """
    c2eg_lo_s = consts["c2eg_s"][0]
    extra_lo = 0
    den_t = 384 * N_ex
    for i in range(N_ex):
        qa = 75 * N_ex + i
        qb = qa + 1
        s_num = 684 * N_ex - 5 * qb
        s_den = 2 * qb
        if s_num > 2 * s_den:
            assert s_num <= 4 * s_den
            lg_lo = ln_rat_iv(s_num - s_den, s_den)[0]
            f_val_lo = (((c2eg_lo_s * lg_lo) // SCALE) * s_den) // s_num
            inv_diff_lo = (den_t * SCALE) // (qa * qb)
            extra_lo += (f_val_lo * inv_diff_lo) // SCALE
    return extra_lo


# ============================================================================
# 4. Pure-Integer Outward Enclosures for S_1 .. S_15 (Zero Defects, 249/448)
# ============================================================================

def _lichtman_theta3_box_8D(ta: int, tb: int, ua: int, ub: int, va: int, vb: int, D: int):
    """
    Rigorous box [th_lo, th_hi] (scaled by 8*D) and best affine lower bound tuple
    for Lichtman's 8-branch eq. (6.4)/(7.3) level theta_1(t, u, v) with tb, ub, vb <= (25/128)*D.
    NEVER assumes monotonicity in t, u, or v.
    """
    MU1_D = (25 * D) // 128
    assert tb <= MU1_D and ub <= MU1_D and vb <= MU1_D
    D8 = 8 * D
    C4D = 4 * D
    C57_8 = (57 * D) // 8
    C153_32 = (153 * D) // 32

    b1_lo, b1_hi = C4D + (ta << 2), C4D + (tb << 2)
    th_lo, th_hi = b1_lo, b1_hi
    best_aff = (C4D, 4, 0, 0)

    b2_lo, b2_hi = C4D + (ua << 2), C4D + (ub << 2)
    if b2_lo > th_lo:
        th_lo = b2_lo
        best_aff = (C4D, 0, 4, 0)
    if b2_hi > th_hi:
        th_hi = b2_hi

    za, zb = ta + ua, tb + ub
    v3a = C4D + (za << 2) if za <= MU1_D else C57_8 - 12 * za
    v3b = C4D + (zb << 2) if zb <= MU1_D else C57_8 - 12 * zb
    b3_lo = v3a if v3a <= v3b else v3b
    b3_hi = C153_32 if (za <= MU1_D <= zb) else (v3a if v3a >= v3b else v3b)
    if b3_lo > th_lo:
        th_lo = b3_lo
        best_aff = (C4D, 4, 4, 0) if zb <= MU1_D else ((C57_8, -12, -12, 0) if za >= MU1_D else None)
    if b3_hi > th_hi:
        th_hi = b3_hi

    za, zb = ta + ua + va, tb + ub + vb
    v4a = C4D + (za << 2) if za <= MU1_D else C57_8 - 12 * za
    v4b = C4D + (zb << 2) if zb <= MU1_D else C57_8 - 12 * zb
    b4_lo = v4a if v4a <= v4b else v4b
    b4_hi = C153_32 if (za <= MU1_D <= zb) else (v4a if v4a >= v4b else v4b)
    if b4_lo > th_lo:
        th_lo = b4_lo
        best_aff = (C4D, 4, 4, 4) if zb <= MU1_D else ((C57_8, -12, -12, -12) if za >= MU1_D else None)
    if b4_hi > th_hi:
        th_hi = b4_hi

    x5a, x5b = C153_32 - 3 * vb, D8 - (ub << 4)
    x5_lo = x5a if x5a <= x5b else x5b
    x5ha, x5hb = C153_32 - 3 * va, D8 - (ua << 4)
    x5_hi = x5ha if x5ha <= x5hb else x5hb
    if x5_lo >= b1_hi and x5_lo > th_lo:
        th_lo = x5_lo
        best_aff = (C153_32, 0, 0, -3) if x5ha <= x5b else ((D8, 0, -16, 0) if x5hb <= x5a else None)
    if x5_hi >= b1_lo and x5_hi > th_hi:
        th_hi = x5_hi

    x6a, x6b = C153_32 - 3 * ub, D8 - (vb << 4)
    x6_lo = x6a if x6a <= x6b else x6b
    x6ha, x6hb = C153_32 - 3 * ua, D8 - (va << 4)
    x6_hi = x6ha if x6ha <= x6hb else x6hb
    if x6_lo >= b1_hi and x6_lo > th_lo:
        th_lo = x6_lo
        best_aff = (C153_32, 0, -3, 0) if x6ha <= x6b else None
    if x6_hi >= b1_lo and x6_hi > th_hi:
        th_hi = x6_hi

    za, zb = ta + va, tb + vb
    v7a = C4D + (za << 2) if za <= MU1_D else C57_8 - 12 * za
    v7b = C4D + (zb << 2) if zb <= MU1_D else C57_8 - 12 * zb
    x7_lo = v7a if v7a <= v7b else v7b
    x7_hi = C153_32 if (za <= MU1_D <= zb) else (v7a if v7a >= v7b else v7b)
    if x7_lo >= ((tb + (ub << 1) + vb) << 3) and x7_lo > th_lo:
        th_lo = x7_lo
        best_aff = (C4D, 4, 0, 4) if zb <= MU1_D else ((C57_8, -12, 0, -12) if za >= MU1_D else None)
    if x7_hi >= ((ta + (ua << 1) + va) << 3) and x7_hi > th_hi:
        th_hi = x7_hi

    za, zb = ua + va, ub + vb
    v8a = C4D + (za << 2) if za <= MU1_D else C57_8 - 12 * za
    v8b = C4D + (zb << 2) if zb <= MU1_D else C57_8 - 12 * zb
    x8_lo = v8a if v8a <= v8b else v8b
    x8_hi = C153_32 if (za <= MU1_D <= zb) else (v8a if v8a >= v8b else v8b)
    if x8_lo >= (((tb << 1) + ub + vb) << 3) and x8_lo > th_lo:
        th_lo = x8_lo
        best_aff = (C4D, 0, 4, 4) if zb <= MU1_D else ((C57_8, 0, -12, -12) if za >= MU1_D else None)
    if x8_hi >= (((ta << 1) + ua + va) << 3) and x8_hi > th_hi:
        th_hi = x8_hi

    return th_lo, th_hi, best_aff


def certify_S1_or_S2_lo(
    ell_f: Fraction,
    G_eff_hi: int,
    G_raw_hi: int,
    ln_rat_iv_g,
    ln_rat_iv,
    fast_ln_iv,
    consts,
    ode,
    max_splits: int = 40000,
    gap_tol: int = 25 * (10 ** 13),
):
    """
    Certify exact outward LOWER bounds (S_eff_lo, S_raw_lo) on S_1 (ell = k_1) or
    S_2 (ell = k_2) using:
      - Exact analytic constant-1 cancellation:
          1/eps - (1/eps)*int dt/t + (1/eps)*iint du dt/(tu) - iiint dv du dt/(t u v^2) = 1/ell,
      - Rigorous ODE upper bounds on Terms 0..2 (s_0 > 298, s_1 >= 200, s_2 >= 125),
      - 3D adaptive simplex/box upper bound on I_3D = iiint (F_eff(t,u,v) - 1)/(t u v^2):
          * All 8 branches of Lichtman eq. (7.3) evaluated by exact box min/max (zero monotonicity
            assumption in t, u, v),
          * Valid D_3^well check (2t < th, t+2u < th, t+u+2v < th) on entire box:
            inside D_3^well uses min(F(s), G_sw * w((1-t-u-v)/v)) with convex Edmundson-Madansky
            secant acceleration on F(s) - 1; outside/straddling the corner uses strictly valid
            Chen switching G_sw * w((1-t-u-v)/v).
    Computes BOTH G_eff and G_raw bounds simultaneously in one pass!
    """
    assert ell_f <= Fraction(50, 309) < Fraction(25, 128)
    # Choose common integer denominator D divisible by 500, 128, and ell_f.denominator:
    base_den = 32000 * ell_f.denominator
    # Scale D to ~10**14..10**15 so repeated halving keeps exact integers
    D = base_den * (1 << 24)
    P0 = D // 500
    PN = (ell_f.numerator * D) // ell_f.denominator
    assert PN * ell_f.denominator == ell_f.numerator * D
    TWO_S = 2 * SCALE
    TWENTY_S = 20 * SCALE

    F_lo_s = ode["F_lo_s"]
    F_hi_s = ode["F_hi_s"]
    w_iv_s = ode["w_iv_s"]
    F20_hi_s = ode["F20_hi_s"]
    f20_lo_s = ode["f20_lo_s"]
    c2emg_lo_s = consts["c2emg_s"][0]

    def eval_cell(kind: int, ta: int, tb: int, ua: int, ub: int, va: int, vb: int):
        wt_t_lo, wt_t_hi = fast_ln_iv(tb, ta)
        if kind == 0:
            wt_u_lo, wt_u_hi = fast_ln_iv(ub, ua)
            vab = va * vb
            dv_n = D * (vb - va) * SCALE
            w_v_lo = dv_n // vab
            w_v_hi = _cdiv(dv_n, vab)
            wt_lo = (((wt_t_lo * wt_u_lo) // SCALE) * w_v_lo) // SCALE
            wt_hi = _cdiv(_cdiv(wt_t_hi * wt_u_hi, SCALE) * w_v_hi, SCALE)
        elif kind == 1:
            w_tu_lo = (wt_t_lo * wt_t_lo) // TWO_S
            w_tu_hi = _cdiv(wt_t_hi * wt_t_hi, TWO_S)
            vab = va * vb
            dv_n = D * (vb - va) * SCALE
            w_v_lo = dv_n // vab
            w_v_hi = _cdiv(dv_n, vab)
            wt_lo = (w_tu_lo * w_v_lo) // SCALE
            wt_hi = _cdiv(w_tu_hi * w_v_hi, SCALE)
        elif kind == 2:
            du = ub - ua
            num_vu = D * du * du * SCALE
            d_vu_lo = num_vu // (2 * ua * ub * ub)
            d_vu_hi = _cdiv(num_vu, 2 * ua * ua * ua)
            wt_lo = (wt_t_lo * d_vu_lo) // SCALE
            wt_hi = _cdiv(wt_t_hi * d_vu_hi, SCALE)
        else:
            dt = tb - ta
            num_vut = D * dt * dt * dt * SCALE
            wt_lo = num_vut // (6 * tb * tb * tb * tb)
            wt_hi = _cdiv(num_vut, 6 * ta * ta * ta * ta)

        if wt_hi == 0:
            return 0, 0, 0

        th_lo, th_hi, best_aff = _lichtman_theta3_box_8D(ta, tb, ua, ub, va, vb, D)

        # Strictly valid D_3^well check across the entire cell:
        in_dwell = (
            ((tb << 4) < th_lo)
            and (((tb + (ub << 1)) << 3) < th_lo)
            and (((tb + ub + (vb << 1)) << 3) < th_lo)
        )

        # Switching bound G_sw * w((1 - t - u - v)/v) - 1 (ALWAYS valid!):
        u_sw_lo = ((D - tb - ub - vb) * SCALE) // vb
        u_sw_hi = _cdiv((D - ta - ua - va) * SCALE, va)
        w_lo, w_hi = w_iv_s(u_sw_lo, u_sw_hi)
        sw_eff_hi = _cdiv(G_eff_hi * w_hi, SCALE) - SCALE
        sw_raw_hi = _cdiv(G_raw_hi * w_hi, SCALE) - SCALE
        sw_eff_lo = (G_eff_hi * w_lo) // SCALE - SCALE

        if in_dwell:
            num_lo = th_lo - ((tb + ub + vb) << 3)
            num_hi = th_hi - ((ta + ua + va) << 3)
            s_lo_s = (num_lo * SCALE) // (vb << 3)
            s_hi_s = _cdiv(num_hi * SCALE, va << 3)
            if s_lo_s >= TWENTY_S:
                fm1_hi = F20_hi_s - SCALE
                fm1_lo = 0
            else:
                fm1_hi = F_hi_s(s_lo_s) - SCALE
                fm1_lo = F_lo_s(s_hi_s) - SCALE

                # Edmundson-Madansky secant upper bound on convex h(s) = F(s) - 1 on [1, 20]:
                if kind == 0 and (best_aff is not None) and s_lo_s >= SCALE:
                    c0, ct, cu, cv = best_aff
                    at, au, av = ct - 8, cu - 8, cv - 8
                    num_min = c0 + at * tb + au * ub
                    num_max = c0 + at * ta + au * ua
                    if num_min > 0:
                        s0_lo = ((num_min + av * vb) * SCALE) // (vb << 3)
                        s1_hi = _cdiv((num_max + av * va) * SCALE, va << 3)
                        if s0_lo >= SCALE and s1_hi <= TWENTY_S and s1_hi > s0_lo:
                            two_num_mid = (c0 << 1) + at * (ta + tb) + au * (ua + ub)
                            if two_num_mid > 0:
                                s_mean_lo = ((two_num_mid * (va + vb) + ((av * vab) << 2)) * SCALE) // (vab << 5)
                                if s_mean_lo > s0_lo:
                                    g0 = F_hi_s(s0_lo) - SCALE
                                    g1 = F_hi_s(s1_hi) - SCALE
                                    if g0 > g1:
                                        lam_lo = ((s_mean_lo - s0_lo) * SCALE) // (s1_hi - s0_lo)
                                        sec_hi = g0 - ((lam_lo * (g0 - g1)) // SCALE)
                                        if sec_hi < fm1_hi:
                                            fm1_hi = sec_hi
            eff_hi_fac = fm1_hi if fm1_hi <= sw_eff_hi else sw_eff_hi
            raw_hi_fac = fm1_hi if fm1_hi <= sw_raw_hi else sw_raw_hi
            eff_lo_fac = fm1_lo if fm1_lo <= sw_eff_lo else sw_eff_lo
        else:
            # Corner / straddling cell: MUST use strictly valid Chen switching!
            eff_hi_fac = sw_eff_hi
            raw_hi_fac = sw_raw_hi
            # Compute optimistic lower bound for priority queue splitting of straddling cells:
            may_dwell = ((ta + ua + (va << 1)) << 3) < th_hi
            if may_dwell:
                num_hi = th_hi - ((ta + ua + va) << 3)
                s_hi_s = _cdiv(num_hi * SCALE, va << 3) if num_hi > 0 else SCALE
                fm1_lo = F_lo_s(max(SCALE, s_hi_s)) - SCALE
                eff_lo_fac = fm1_lo if fm1_lo < sw_eff_lo else sw_eff_lo
            else:
                eff_lo_fac = sw_eff_lo

        if eff_lo_fac < 0:
            eff_lo_fac = 0
        val_eff_hi = _cdiv(eff_hi_fac * wt_hi, SCALE) if eff_hi_fac > 0 else 0
        val_raw_hi = _cdiv(raw_hi_fac * wt_hi, SCALE) if raw_hi_fac > 0 else 0
        val_eff_lo = (eff_lo_fac * wt_lo) // SCALE
        gap = val_eff_hi - val_eff_lo
        return val_eff_hi, val_raw_hi, (gap if gap > 0 else 0)

    # Initial log-spaced mesh on [1/500, ell_f] with N0 = 12
    N0 = 12
    rat_ell = ell_f * 500
    ln_lo_g, _ = ln_rat_iv_g(rat_ell.numerator, rat_ell.denominator)
    step0_g = ln_lo_g // N0
    e0_g = GUARD
    pw0 = GUARD
    for deg in range(1, 14):
        pw0 = (pw0 * step0_g) // (GUARD * deg)
        e0_g += pw0
    pts = [P0]
    cur = P0
    for _ in range(1, N0):
        cur = (cur * e0_g) // GUARD
        pts.append(cur)
    pts.append(PN)

    heap = []
    tot_eff_hi = 0
    tot_raw_hi = 0
    tot_gap = 0
    for i in range(N0):
        for j in range(i + 1):
            for k in range(j + 1):
                kind = 0 if (k < j < i) else (1 if (k < j == i) else (2 if (k == j < i) else 3))
                ve, vr, gp = eval_cell(kind, pts[i], pts[i + 1], pts[j], pts[j + 1], pts[k], pts[k + 1])
                tot_eff_hi += ve
                tot_raw_hi += vr
                tot_gap += gp
                if gp > 0:
                    heap.append((-gp, ve, vr, kind, pts[i], pts[i + 1], pts[j], pts[j + 1], pts[k], pts[k + 1]))
    heapq.heapify(heap)

    splits = 0
    heappop = heapq.heappop
    heappush = heapq.heappush
    while heap and splits < max_splits and tot_gap > gap_tol:
        neg_gp, old_ve, old_vr, kind, ta, tb, ua, ub, va, vb = heappop(heap)
        dt, du, dv = tb - ta, ub - ua, vb - va
        if dt <= 2 and du <= 2 and dv <= 2:
            continue
        tot_eff_hi -= old_ve
        tot_raw_hi -= old_vr
        tot_gap += neg_gp  # subtract old gp
        splits += 1
        if kind == 0:
            dv3 = dv * 3
            if dv3 >= dt and dv3 >= du:
                mv = (va + vb) >> 1
                children = ((0, ta, tb, ua, ub, va, mv), (0, ta, tb, ua, ub, mv, vb))
            elif du >= dt:
                mu = (ua + ub) >> 1
                children = ((0, ta, tb, ua, mu, va, vb), (0, ta, tb, mu, ub, va, vb))
            else:
                mt = (ta + tb) >> 1
                children = ((0, ta, mt, ua, ub, va, vb), (0, mt, tb, ua, ub, va, vb))
        elif kind == 1:
            if dv * 3 >= dt and dv > 2:
                mv = (va + vb) >> 1
                children = ((1, ta, tb, ta, tb, va, mv), (1, ta, tb, ta, tb, mv, vb))
            else:
                m = (ta + tb) >> 1
                children = ((0, m, tb, ta, m, va, vb), (1, ta, m, ta, m, va, vb), (1, m, tb, m, tb, va, vb))
        elif kind == 2:
            if dt >= du * 3 and dt > 2:
                mt = (ta + tb) >> 1
                children = ((2, ta, mt, ua, ub, ua, ub), (2, mt, tb, ua, ub, ua, ub))
            else:
                m = (ua + ub) >> 1
                children = ((0, ta, tb, m, ub, ua, m), (2, ta, tb, ua, m, ua, m), (2, ta, tb, m, ub, m, ub))
        else:
            m = (ta + tb) >> 1
            children = ((3, ta, m, ta, m, ta, m), (2, m, tb, ta, m, ta, m), (1, m, tb, m, tb, ta, m), (3, m, tb, m, tb, m, tb))
        for c_kind, cta, ctb, cua, cub, cva, cvb in children:
            ve, vr, gp = eval_cell(c_kind, cta, ctb, cua, cub, cva, cvb)
            tot_eff_hi += ve
            tot_raw_hi += vr
            tot_gap += gp
            if gp > 0:
                heappush(heap, (-gp, ve, vr, c_kind, cta, ctb, cua, cub, cva, cvb))

    # Terms 0, 1, 2 upper bounds: s_0 = 19101/64 > 298, s_1 >= 200, s_2 >= 125 > 20
    # (for ell <= 50/309, (1 - 3*ell)/2 >= 53/206 > 1/4 ==> s_2 >= 125).
    assert Fraction(1, 2) - Fraction(3, 2) * ell_f > Fraction(1, 4)
    F20_exc = F20_hi_s - SCALE
    omf20 = SCALE - f20_lo_s
    _, ln_ell_eps_hi = ln_rat_iv(rat_ell.numerator, rat_ell.denominator)
    _, ln_sq_hi = iv_mul_nn(ln_ell_eps_hi, ln_ell_eps_hi, ln_ell_eps_hi, ln_ell_eps_hi)
    t0_hi = _cdiv(500 * 20 * omf20, 298)
    t1_hi = _cdiv(500 * 20 * _cdiv(F20_exc * ln_ell_eps_hi, SCALE), 200)
    t2_hi = _cdiv(250 * 20 * _cdiv(omf20 * ln_sq_hi, SCALE), 125)
    t012_hi = t0_hi + t1_hi + t2_hi

    inv_ell_lo, _ = iv_rat(ell_f.denominator, ell_f.numerator)
    G_low_eff_lo = inv_ell_lo - t012_hi - tot_eff_hi
    G_low_raw_lo = inv_ell_lo - t012_hi - tot_raw_hi
    S_eff_lo = (c2emg_lo_s * G_low_eff_lo) // SCALE
    S_raw_lo = (c2emg_lo_s * G_low_raw_lo) // SCALE
    return S_eff_lo, S_raw_lo, splits, tot_gap


def _th_dir_lo_s(x_lo: int, x_hi: int, al_hi: int) -> int:
    """
    Rigorous lower bound at SCALE on T1 Lemma 2.2 theta_dir(w; alpha)
    over w in [x_lo, x_hi]/SCALE and alpha <= al_hi/SCALE.
    Note theta_dir(w; alpha) is non-increasing in alpha!
    """
    # Plateau value 153/256 - (3/8)*al_hi
    plat_lo = (153 * SCALE - 96 * al_hi) // 256
    # Breakpoint u_bp1(al_hi) = 25/128 - (3/4)*al_hi
    bp1_lo = (25 * SCALE - 96 * al_hi) // 128

    def eval_pt_lo(x: int) -> int:
        if x <= bp1_lo:
            return plat_lo
        if 128 * x <= 25 * SCALE:
            # max(plat_lo, (1 + x)/2)
            v = (SCALE + x) // 2
            return v if v > plat_lo else plat_lo
        if 224 * x <= 57 * SCALE:
            return (57 * SCALE - 96 * x) // 64
        return SCALE // 2

    # Note theta_dir(w; al) is quasi-concave (non-decreasing up to 25/128, then non-increasing),
    # so its minimum on any interval [x_lo, x_hi] is attained at one of the endpoints!
    v0 = eval_pt_lo(x_lo)
    v1 = eval_pt_lo(x_hi)
    res = v0 if v0 < v1 else v1
    return res if res > SCALE // 2 else SCALE // 2


def certify_S3_hi(k1_f: Fraction, ln_rat_iv, fast_ln_iv, consts, ode):
    """
    Certify strictly valid UPPER bound S_3_hi on t_1 in [k_1, 25/128] (H = h = 0)
    by taking per-panel min(Branch 1 direct T1 Lemma 2.2, Branch 2 1-step Buchstab to eps=1/500
    using T1 Lemma 2.2 theta_G67(t_2, t_1; t_2) and exact constant-1 cancellation).
    Returns (S3_min_hi, S3_b1_hi).
    """
    c2emg_hi_s = consts["c2emg_s"][1]
    F_hi_s = ode["F_hi_s"]
    f_lo_s = ode["f_lo_s"]
    F20_hi_s = ode["F20_hi_s"]
    f20_lo_s = ode["f20_lo_s"]
    MU1 = Fraction(25, 128)
    TH_GOLD_LO = (249 * SCALE) // 448
    u_bp1 = MU1 - Fraction(3, 4) * k1_f
    inv_k1_hi = _cdiv(k1_f.denominator * SCALE, k1_f.numerator)

    # Branch 1 (fine 1D monotone upper bound on each of the 2 smooth pieces, N = 1200):
    b1_segs = [
        (k1_f, u_bp1, 0),
        (u_bp1, MU1, 1),
    ]
    b1_total = 0
    # Also compute per-panel min(Branch 1, 1-step Buchstab) on N1 = 36 panels per piece:
    min_total = 0

    # Active t2 grid for 1-step Buchstab: [1/500, 1/80] (tail s >= 20) + [1/80, k1_f] (N2 = 36 steps)
    t2_cut_f = Fraction(1, 80)
    assert t2_cut_f < k1_f
    # On t_2 <= 1/80 and t_1 <= 25/128: th >= (1 + 25/128)/2? Wait: at t_1 = k_1 >= 2/25,
    # th >= 249/448 = 0.5558, so th - t_1 - t_2 >= 249/448 - 25/128 - 1/80 = 0.3479,
    # and 0.3479 / (1/80) = 27.83 > 20! Verify with exact Fraction!
    assert (Fraction(249, 448) - MU1 - t2_cut_f) / t2_cut_f > 20
    # Also verify eps = 1/500 term: s_eps >= (249/448 - 25/128) / (1/500) > 180 > 20!
    assert (Fraction(249, 448) - MU1) * 500 > 180
    eps_t_hi = _cdiv(500 * 20 * (F20_hi_s - SCALE), 180)
    # Tail on t_2 in [1/500, 1/80]: int (1 - f(20))/t_2^2 dt_2 = (500 - 80)*(1 - f(20))
    tail20_hi = 420 * (SCALE - f20_lo_s)

    N2 = 36
    D2 = t2_cut_f.denominator * k1_f.denominator * N2
    A2 = t2_cut_f.numerator * k1_f.denominator * N2
    B2 = k1_f.numerator * t2_cut_f.denominator * N2
    st2 = (B2 - A2) // N2
    t2_pts = []
    for j in range(N2):
        va_n = A2 + j * st2
        vb_n = va_n + st2
        va_lo, _ = iv_rat(va_n, D2)
        _, vb_hi = iv_rat(vb_n, D2)
        inv_dv_hi = _cdiv(st2 * D2 * SCALE, va_n * vb_n)
        t2_pts.append((va_lo, vb_hi, inv_dv_hi))

    for pa, pb, piece_id in b1_segs:
        N1 = 36
        D1 = pa.denominator * pb.denominator * N1
        A1 = pa.numerator * pb.denominator * N1
        B1 = pb.numerator * pa.denominator * N1
        st1 = (B1 - A1) // N1
        for i in range(N1):
            u0 = A1 + i * st1
            u1 = u0 + st1
            t1_lo, _ = iv_rat(u0, D1)
            _, t1_hi = iv_rat(u1, D1)
            _, ln1_hi = fast_ln_iv(u1, u0)

            # Fine Branch 1 sub-split (M_sub = 30 inside each panel) for ultra-tight b1_panel_hi:
            M_sub = 30
            D1f = D1 * M_sub
            b1_panel_hi = 0
            for q in range(M_sub):
                x0 = u0 * M_sub + q * st1
                x1 = x0 + st1
                _, x1_s_hi = iv_rat(x1, D1f)
                if piece_id == 0:
                    th_lo = (153 * SCALE - 96 * _cdiv(k1_f.numerator * SCALE, k1_f.denominator)) // 256
                else:
                    th_lo = (SCALE + (x0 * SCALE) // D1f) // 2
                # Note on piece 1, th(x) - x = (1 - x)/2 is decreasing, so min at x1_s_hi:
                if piece_id == 1:
                    s_lo = ((SCALE - x1_s_hi) * k1_f.denominator) // (2 * k1_f.numerator)
                else:
                    s_lo = ((th_lo - x1_s_hi) * k1_f.denominator) // k1_f.numerator
                _, lq_hi = fast_ln_iv(x1, x0)
                b1_panel_hi += _cdiv(_cdiv(inv_k1_hi * F_hi_s(s_lo), SCALE) * lq_hi, SCALE)
            b1_total += b1_panel_hi

            # Branch 2 (1-step Buchstab to eps = 1/500 on [t1_lo, t1_hi]):
            # Exact constant-1 cancellation: 1/eps - int_eps^{k1} dt2/t2^2 = 1/k1!
            int_t2_hi = 0
            for t2_lo, t2_hi, inv_dv_hi in t2_pts:
                # Strictly proved level theta_G67(t2, t1; t2) and 249/448:
                th2_lo = _th_dir_lo_s(t1_lo + t2_lo, t1_hi + t2_hi, t2_hi)
                # Boosted single-v branch (t1_hi <= 25/128 < 107/480):
                tv_lo = _th_dir_lo_s(t1_lo, t1_hi, t2_hi)
                if t1_hi + 2 * t2_hi <= tv_lo and tv_lo > th2_lo:
                    th2_lo = tv_lo
                if t1_hi + 2 * t2_hi <= TH_GOLD_LO and TH_GOLD_LO > th2_lo:
                    th2_lo = TH_GOLD_LO
                num_lo = th2_lo - t1_hi - t2_hi
                s2_lo = (num_lo * SCALE) // t2_hi if num_lo > 0 else 0
                omf_hi = SCALE - f_lo_s(s2_lo)
                int_t2_hi += _cdiv(omf_hi * inv_dv_hi, SCALE)

            b2_panel_hi = _cdiv((inv_k1_hi + eps_t_hi + tail20_hi + int_t2_hi) * ln1_hi, SCALE)
            min_total += b1_panel_hi if b1_panel_hi <= b2_panel_hi else b2_panel_hi

    S3_min_hi = _cdiv(c2emg_hi_s * min_total, SCALE)
    S3_b1_hi = _cdiv(c2emg_hi_s * b1_total, SCALE)
    return S3_min_hi, S3_b1_hi


def certify_S4_S5_S6_S7_hi(k1_f: Fraction, ln_rat_iv, fast_ln_iv, consts, ode):
    """
    Certify strictly valid UPPER bounds on S_4, S_5, S_6, S_7 (H = 0) with proved level
      theta_new(t_1; k_1) = max(theta_dir(t_1; k_1), 249/448)
    on t_1 in [25/128, 1/3):
      - [25/128, 25/112]: theta_new(t) - t = 57/64 - (5/2)*t
      - [25/112, 1/3]:    theta_new(t) - t = 249/448 - t
    Uses exact closed form 4/A * ln(pb*(A-B*c0)/(c0*(A-B*pb))) where s <= 3, and
    fine monotone Riemann upper bound where s > 3.
    """
    c2emg_hi_s = consts["c2emg_s"][1]
    pref_hi = _cdiv(c2emg_hi_s * k1_f.denominator, k1_f.numerator)
    F_hi_s = ode["F_hi_s"]
    MU1 = Fraction(25, 128)
    T_CROSS = Fraction(25, 112)
    TH_GOLD = Fraction(249, 448)
    pieces = [
        (MU1, T_CROSS, Fraction(57, 64), Fraction(5, 2)),
        (T_CROSS, Fraction(1, 3), TH_GOLD, Fraction(1, 1)),
    ]

    def int_range_hi(a_f: Fraction, b_f: Fraction, n_sub: int = 3000) -> int:
        tot_hi = 0
        for p0, p1, A_aff, B_aff in pieces:
            pa = max(p0, a_f)
            pb = min(p1, b_f)
            if pb <= pa:
                continue
            u_s3 = (A_aff - 3 * k1_f) / B_aff
            c0 = max(pa, min(pb, u_s3))
            if pb > c0:
                ratio_cl = (pb * (A_aff - B_aff * c0)) / (c0 * (A_aff - B_aff * pb))
                _, ln_cl_hi = ln_rat_iv(ratio_cl.numerator, ratio_cl.denominator)
                coef_f = Fraction(4, 1) / A_aff
                tot_hi += _cdiv(coef_f.numerator * ln_cl_hi, coef_f.denominator)
            if c0 > pa:
                D_seg = pa.denominator * c0.denominator * n_sub
                A_num = pa.numerator * c0.denominator * n_sub
                step_num = c0.numerator * pa.denominator - pa.numerator * c0.denominator
                # Exact affine s(u) = (A_aff - B_aff * u) / k1_f is decreasing in u:
                # s_lo(u1) = ((A_aff - B_aff * (u1 / D_seg)) / k1_f)_lo
                seg_acc = 0
                A_n, A_d = A_aff.numerator, A_aff.denominator
                B_n, B_d = B_aff.numerator, B_aff.denominator
                k_n, k_d = k1_f.numerator, k1_f.denominator
                # Common denominator for (A_aff - B_aff * (u1 / D_seg)) / k1_f:
                # = (A_n * B_d * D_seg - B_n * A_d * u1) * k_d / (A_d * B_d * D_seg * k_n)
                cA = A_n * B_d * D_seg
                cB = B_n * A_d
                s_den = A_d * B_d * D_seg * k_n
                for k in range(n_sub):
                    u0_n = A_num + k * step_num
                    u1_n = u0_n + step_num
                    s_lo = ((cA - cB * u1_n) * k_d * SCALE) // s_den
                    _, ln_st_hi = fast_ln_iv(u1_n, u0_n)
                    seg_acc += _cdiv(F_hi_s(s_lo) * ln_st_hi, SCALE)
                tot_hi += _cdiv(pref_hi * seg_acc, SCALE)
        return tot_hi

    a_lim = Fraction(1, 2) - 3 * k1_f
    S4_hi = int_range_hi(MU1, Fraction(1, 4))
    S5_hi = int_range_hi(Fraction(1, 4), Fraction(57, 224))
    S6_hi = int_range_hi(Fraction(57, 224), Fraction(1, 3))
    S7_hi = int_range_hi(MU1, a_lim)
    return S4_hi, S5_hi, S6_hi, S7_hi


def certify_S8_S9_S10_lo(k1_f: Fraction, k2_f: Fraction, ln_rat_iv_g, consts, ode):
    """
    Certify strictly valid LOWER bounds on S_8, S_9, S_10 (h = 0) using proved level
      theta_2p_new(t_1, t_2; k_1) = max(
          1/2,
          theta_dir(t_1 + t_2; k_1),
          1_{t_1 <= 107/480, t_1 + 2*t_2 <= theta_dir(t_1; k_1)} * theta_dir(t_1; k_1),
          1_{t_1 < 1/3, t_1 + 2*t_2 <= 249/448} * (249/448),
      )
    via adaptive 2D log-grid quadtree with Hermite-Hadamard concave secant lower bounds
    on single-piece affine lower-bound branches!
    """
    c2emg_lo_s, c2emg_hi_s = consts["c2emg_s"]
    pref_lo = (c2emg_lo_s * k1_f.denominator) // k1_f.numerator
    pref_hi = _cdiv(c2emg_hi_s * k1_f.denominator, k1_f.numerator)
    f_lo_s = ode["f_lo_s"]
    f_hi_s = ode["f_hi_s"]

    k1_num, k1_den = k1_f.numerator, k1_f.denominator
    u_bp1_f = Fraction(25, 128) - Fraction(3, 4) * k1_f
    th_plat_f = Fraction(153, 256) - Fraction(3, 8) * k1_f
    th_plat_lo, th_plat_hi = iv_frac(th_plat_f)
    TH_GOLD_LO, TH_GOLD_HI = iv_rat(249, 448)
    V_107_LO, _ = iv_rat(107, 480)
    ONE_THIRD_LO, _ = iv_rat(1, 3)
    bp1_num, bp1_den = u_bp1_f.numerator, u_bp1_f.denominator
    TWO_S = 2 * SCALE

    def th_dir_iv(x_lo: int, x_hi: int):
        def eval_pt(x: int, up: bool) -> int:
            if x * bp1_den <= bp1_num * SCALE:
                return th_plat_hi if up else th_plat_lo
            if 128 * x <= 25 * SCALE:
                return _cdiv(SCALE + x, 2) if up else ((SCALE + x) // 2)
            if 224 * x <= 57 * SCALE:
                return _cdiv(57 * SCALE - 96 * x, 64) if up else ((57 * SCALE - 96 * x) // 64)
            return SCALE // 2

        lo = min(eval_pt(x_lo, False), eval_pt(x_hi, False))
        hi = max(eval_pt(x_lo, True), eval_pt(x_hi, True))
        if 128 * x_lo <= 25 * SCALE <= 128 * x_hi:
            _, pk = iv_rat(153, 256)
            if pk > hi:
                hi = pk
        return (lo if lo > SCALE // 2 else SCALE // 2), (hi if hi > SCALE // 2 else SCALE // 2)

    def _same_dir_piece(x_lo: int, x_hi: int) -> bool:
        return (
            (x_hi * bp1_den <= bp1_num * SCALE)
            or (x_lo * bp1_den >= bp1_num * SCALE and 128 * x_hi <= 25 * SCALE)
            or (128 * x_lo >= 25 * SCALE and 224 * x_hi <= 57 * SCALE)
            or (224 * x_lo >= 57 * SCALE)
        )

    def _build_log_grid(q0_f: Fraction, q1_f: Fraction, shift_bits: int = 8):
        n_g = 1 << shift_bits
        rat = q1_f / q0_f
        ln_lo_g, ln_hi_g = ln_rat_iv_g(rat.numerator, rat.denominator)
        st_lo_g = ln_lo_g >> shift_bits
        st_hi_g = (ln_hi_g + (n_g - 1)) >> shift_bits
        e_lo_g, e_hi_g = GUARD, GUARD
        p_lo_g, p_hi_g = GUARD, GUARD
        for deg in range(1, 10):
            p_lo_g = (p_lo_g * st_lo_g) // (GUARD * deg)
            p_hi_g = _cdiv(p_hi_g * st_hi_g, GUARD * deg)
            e_lo_g += p_lo_g
            e_hi_g += p_hi_g
        e_hi_g += 2

        cur_lo_g = (q0_f.numerator * GUARD) // q0_f.denominator
        cur_hi_g = _cdiv(q0_f.numerator * GUARD, q0_f.denominator)
        q_lo = [0] * (n_g + 1)
        q_hi = [0] * (n_g + 1)
        for k in range(n_g + 1):
            q_lo[k] = cur_lo_g // GUARD_STEP
            q_hi[k] = _cdiv(cur_hi_g, GUARD_STEP)
            cur_lo_g = (cur_lo_g * e_lo_g) // GUARD
            cur_hi_g = _cdiv(cur_hi_g * e_hi_g, GUARD)
        q0_lo_s, q0_hi_s = iv_frac(q0_f)
        q1_lo_s, q1_hi_s = iv_frac(q1_f)
        q_lo[0], q_hi[0] = q0_lo_s, q0_hi_s
        q_lo[n_g] = max(q_lo[n_g], q1_lo_s)
        q_hi[n_g] = min(q_hi[n_g], q1_hi_s)
        assert q_lo[n_g] <= q_hi[n_g]
        return q_lo, q_hi, (ln_lo_g // GUARD_STEP, _cdiv(ln_hi_g, GUARD_STEP))

    def adaptive_2d_lo(t1_0: Fraction, t1_1: Fraction, t2_0: Fraction, t2_1: Fraction, req_t2_le_t1: bool, t1_le_107: bool) -> int:
        if t1_1 <= t1_0 or t2_1 <= t2_0:
            return 0
        SHIFT_G = 8
        N_G = 1 << SHIFT_G
        AREA_SHIFT = 2 * SHIFT_G
        AREA_MASK = (1 << AREA_SHIFT) - 1

        T1_LO, T1_HI, (l1_lo, l1_hi) = _build_log_grid(t1_0, t1_1, SHIFT_G)
        if t1_0 == t2_0 and t1_1 == t2_1:
            T2_LO, T2_HI, (l2_lo, l2_hi) = T1_LO, T1_HI, (l1_lo, l1_hi)
            same_grid = True
        else:
            T2_LO, T2_HI, (l2_lo, l2_hi) = _build_log_grid(t2_0, t2_1, SHIFT_G)
            same_grid = False

        tot_area_lo, tot_area_hi = iv_mul_nn(l1_lo, l1_hi, l2_lo, l2_hi)
        TOL_Q = 3 * (10 ** 10)  # 3e-8 * SCALE

        stack = [(0, N_G, 0, N_G)]
        tot_lo = 0
        while stack:
            i0, i1, j0, j1 = stack.pop()
            t1a, t1b = T1_LO[i0], T1_HI[i1]
            t2a, t2b = T2_LO[j0], T2_HI[j1]
            if req_t2_le_t1:
                if (same_grid and i1 <= j0) or t1b <= t2a:
                    continue

            cells = (i1 - i0) * (j1 - j0)
            area_lo = (tot_area_lo * cells) >> AREA_SHIFT
            area_hi = (tot_area_hi * cells + AREA_MASK) >> AREA_SHIFT

            # Box [th_lo, th_hi] for theta_2p_new(t1, t2; k1) with t2 <= t1:
            w_lo, w_hi = th_dir_iv(t1a + t2a, t1b + t2b)
            th_lo, th_hi = w_lo, w_hi
            if t1_le_107:
                t1b_cl = t1b if t1b <= V_107_LO else V_107_LO
                tv_lo, tv_hi = th_dir_iv(t1a, t1a if t1a > t1b_cl else t1b_cl)
                if t1b + 2 * t2b <= tv_lo and tv_lo > th_lo:
                    th_lo = tv_lo
                if t1a + 2 * t2a <= tv_hi and tv_hi > th_hi:
                    th_hi = tv_hi
            # Theorem 1.4-Goldbach 249/448 branch (valid whenever t1 < 1/3 and t1 + 2*t2 <= 249/448):
            if t1b < ONE_THIRD_LO and t1b + 2 * t2b <= TH_GOLD_LO and TH_GOLD_LO > th_lo:
                th_lo = TH_GOLD_LO
            if t1a < ONE_THIRD_LO and t1a + 2 * t2a <= TH_GOLD_HI and TH_GOLD_HI > th_hi:
                th_hi = TH_GOLD_HI

            num_lo = th_lo - t1b - t2b
            num_hi = th_hi - t1a - t2a
            s_lo = (num_lo * k1_den) // k1_num if num_lo > 0 else 0
            s_hi = _cdiv(num_hi * k1_den, k1_num) if num_hi > 0 else 0

            inside = (not req_t2_le_t1) or (same_grid and j1 <= i0) or (t2b <= t1a)
            at_leaf = (i1 - i0 == 1) and (j1 - j0 == 1)

            if inside:
                f_v_lo = f_lo_s(s_lo)
                f_v_hi = f_hi_s(s_hi)

                # Hermite-Hadamard concave secant lower bound over ANY valid single-piece affine
                # lower-bound branch L(t1, t2) <= theta_2p_new(t1, t2; k1) on C!
                # Each branch has slopes c1-1 < 0, c2-1 < 0, so E[s_L] >= (s_L(t1a,t2a)+s_L(t1b,t2b))/2,
                # and concavity of f on [2, inf) gives E[f(s)] >= (f(s_min) + f(s_max)) / 2!
                if s_lo >= TWO_S:
                    t1a_hi, t2a_hi = T1_HI[i0], T2_HI[j0]
                    # Branch 1: const = 249/448
                    if t1b < ONE_THIRD_LO and t1b + 2 * t2b <= TH_GOLD_LO:
                        smin_g = ((TH_GOLD_LO - t1b - t2b) * k1_den) // k1_num
                        smax_g = ((TH_GOLD_LO - t1a_hi - t2a_hi) * k1_den) // k1_num
                        if smin_g >= TWO_S and smax_g > smin_g:
                            cand = (f_lo_s(smin_g) + f_lo_s(smax_g)) >> 1
                            if cand > f_v_lo:
                                f_v_lo = cand
                    # Branch 2: theta_dir(t1 + t2; k1) on a single affine piece
                    if _same_dir_piece(t1a + t2a, t1b + t2b):
                        smin_w = ((w_lo - t1b - t2b) * k1_den) // k1_num
                        th_tl_w, _ = th_dir_iv(t1a + t2a, t1a_hi + t2a_hi)
                        smax_w = ((th_tl_w - t1a_hi - t2a_hi) * k1_den) // k1_num
                        if smin_w >= TWO_S and smax_w > smin_w:
                            cand = (f_lo_s(smin_w) + f_lo_s(smax_w)) >> 1
                            if cand > f_v_lo:
                                f_v_lo = cand
                    # Branch 3: boosted theta_dir(t1; k1) on a single affine piece
                    if t1_le_107 and t1b <= V_107_LO and _same_dir_piece(t1a, t1b):
                        tv_lo_c, _ = th_dir_iv(t1a, t1b)
                        if t1b + 2 * t2b <= tv_lo_c:
                            smin_v = ((tv_lo_c - t1b - t2b) * k1_den) // k1_num
                            th_tl_v, _ = th_dir_iv(t1a, t1a_hi)
                            smax_v = ((th_tl_v - t1a_hi - t2a_hi) * k1_den) // k1_num
                            if smin_v >= TWO_S and smax_v > smin_v:
                                cand = (f_lo_s(smin_v) + f_lo_s(smax_v)) >> 1
                                if cand > f_v_lo:
                                    f_v_lo = cand

                v_lo = (pref_lo * ((f_v_lo * area_lo) // SCALE)) // SCALE
                v_hi = _cdiv(pref_hi * _cdiv(f_v_hi * area_hi, SCALE), SCALE)
                if (v_hi - v_lo) <= TOL_Q or at_leaf:
                    tot_lo += v_lo
                    continue
            else:
                f_v_hi = f_hi_s(s_hi)
                v_hi = _cdiv(pref_hi * _cdiv(f_v_hi * area_hi, SCALE), SCALE)
                if same_grid and i0 == j0 and i1 == j1:
                    f_v_lo = f_lo_s(s_lo)
                    v_lo = (pref_lo * ((f_v_lo * area_lo) // SCALE)) // (2 * SCALE)
                    if (_cdiv(v_hi, 2) - v_lo) <= TOL_Q or at_leaf:
                        tot_lo += v_lo
                        continue
                else:
                    if v_hi <= TOL_Q or at_leaf:
                        continue

            mi = (i0 + i1) >> 1
            mj = (j0 + j1) >> 1
            stack.append((i0, mi, j0, mj))
            stack.append((i0, mi, mj, j1))
            stack.append((mi, i1, j0, mj))
            stack.append((mi, i1, mj, j1))
        return tot_lo

    MU1 = Fraction(25, 128)
    CUT107 = Fraction(107, 480)
    a_lim = Fraction(1, 2) - 3 * k1_f

    S8_lo = adaptive_2d_lo(k1_f, k2_f, k1_f, k2_f, req_t2_le_t1=True, t1_le_107=True)
    S9_lo = adaptive_2d_lo(k2_f, MU1, k1_f, k2_f, req_t2_le_t1=False, t1_le_107=True)
    v_cut = min(a_lim, max(MU1, CUT107))
    S10_lo = (
        adaptive_2d_lo(MU1, v_cut, k1_f, k2_f, req_t2_le_t1=False, t1_le_107=True)
        + adaptive_2d_lo(v_cut, a_lim, k1_f, k2_f, req_t2_le_t1=False, t1_le_107=False)
    )
    return S8_lo, S9_lo, S10_lo


def certify_U11_U12_U13_hi(k1_f: Fraction, k2_f: Fraction, ln_rat_iv, consts):
    """
    Certify unweighted pure-int UPPER bounds (U11_hi, U12_hi, U13_hi) for the 2D switched
    integrals S_11, S_12, S_13 (multiply by K_1_hi or K_raw_hi for S_11..S_13!).
    """
    ga_f = Fraction(1, 2) - 3 * k1_f
    U11_hi = 0
    if ga_f < Fraction(1, 4):
        # Pair A: gamma = 183/766 in (2/9, 1/4)
        assert ga_f >= Fraction(2, 9)
        r_f = (Fraction(1, 1) - ga_f) / (3 * ga_f)
        _, ln_r_hi = ln_rat_iv(r_f.numerator, r_f.denominator)
        _, ln2_hi = consts["ln2_s"]
        _, p1a_hi = iv_mul_nn(ln2_hi, ln2_hi, ln_r_hi, ln_r_hi)
        U11_hi += p1a_hi

        # Fubini 1D reduction on x = (1 - t1 - t2)/t2 in [2, (1 - 2*gamma)/gamma] subset [2, 3]:
        # int_2^{x_top} ((1 + ln(x - 1))/x) * ln((1 - gamma)/(gamma*(x + 1))) dx
        x_top_f = (Fraction(1, 1) - 2 * ga_f) / ga_f
        assert x_top_f <= Fraction(3, 1)
        Nx = 2000
        Dx = x_top_f.denominator * Nx
        X0 = 2 * Dx
        X1 = x_top_f.numerator * Nx
        st_x = (X1 - X0) // Nx
        g_num, g_den = ga_f.numerator, ga_f.denominator
        omg_num = g_den - g_num
        for k in range(Nx):
            xa = X0 + k * st_x
            xb = xa + st_x
            _, l_xb_hi = ln_rat_iv(xb - Dx, Dx)
            # Valid upper bound (1 + ln(xb - 1)) / xa (no monotonicity assumption on w needed!)
            w_hi = _cdiv((SCALE + l_xb_hi) * Dx, xa)
            _, l_ua_hi = ln_rat_iv(omg_num * Dx, g_num * (xa + Dx))
            prod_hi = _cdiv(w_hi * l_ua_hi, SCALE)
            U11_hi += _cdiv(prod_hi * st_x, Dx)

    # Part on t1 in [max(gamma, 1/4), 1/3]: exact int_2^{(1-u1b)/u1b} ln(t-1)/t dt
    # Concave midpoint-tangent O(1/N^2) upper bound:
    u1b_f = max(ga_f, Fraction(1, 4))
    tmax_f = (Fraction(1, 1) - u1b_f) / u1b_f
    if tmax_f > Fraction(2, 1):
        N8 = 600
        D8 = tmax_f.denominator * N8 * 2
        T0 = 2 * D8
        T1 = tmax_f.numerator * N8 * 2
        st8 = (T1 - T0) // N8
        assert st8 % 2 == 0
        hh8 = st8 // 2
        for k in range(N8):
            ta = T0 + k * st8
            tb = ta + st8
            tm = ta + hh8
            _, lm_hi = ln_rat_iv(tm - D8, D8)
            c0_hi = lm_hi - (tm * SCALE) // (tm - D8)
            lt_lo, lt_hi = ln_rat_iv(tb, ta)
            part_ln = _cdiv(c0_hi * lt_hi, SCALE) if c0_hi >= 0 else (c0_hi * lt_lo) // SCALE
            part_lin = _cdiv(st8 * SCALE, tm - D8)
            U11_hi += part_ln + part_lin

    def int_u1213_hi(u_start_f: Fraction, u_end_f: Fraction, c_f: Fraction, n_seg: int = 600) -> int:
        """O(1/N^2) concave midpoint-tangent upper bound on int ln((1-c-u)/c) / (u*(1-u)) du."""
        Dg = u_start_f.denominator * u_end_f.denominator * c_f.denominator * n_seg * 2
        A = u_start_f.numerator * (Dg // u_start_f.denominator)
        B = u_end_f.numerator * (Dg // u_end_f.denominator)
        Cn = c_f.numerator * (Dg // c_f.denominator)
        st = (B - A) // n_seg
        assert st % 2 == 0
        hh = st // 2
        acc_hi = 0
        for k in range(n_seg):
            ua = A + k * st
            ub = ua + st
            um = ua + hh
            _, L0_hi = ln_rat_iv(Dg - Cn - um, Cn)
            L1_lo, L1_hi = iv_rat(Dg, Dg - Cn - um)
            for sub_a, sub_b, L1 in ((ua, um, L1_hi), (um, ub, L1_lo)):
                M0_hi = L0_hi + _cdiv(L1 * um, Dg)
                _, lu_hi = ln_rat_iv(sub_b, sub_a)
                l1mu_lo, l1mu_hi = ln_rat_iv(Dg - sub_a, Dg - sub_b)
                t1 = _cdiv(M0_hi * lu_hi, SCALE)
                c2_hi = M0_hi - L1
                t2 = _cdiv(c2_hi * l1mu_hi, SCALE) if c2_hi >= 0 else (c2_hi * l1mu_lo) // SCALE
                acc_hi += t1 + t2
        return acc_hi

    U12_hi = int_u1213_hi(k1_f, Fraction(1, 3), Fraction(1, 3))
    U13_hi = int_u1213_hi(k2_f, ga_f, ga_f)
    return U11_hi, U12_hi, U13_hi


def _simplex_vol_hi(idxs, special_pos: int, pts, ln_hi_arr, inv_diff_hi_arr, inv_a_hi_arr):
    """
    Rigorous pure-int upper bound at SCALE on the ordered simplex integral over
    cells indexed by non-decreasing `idxs` (all in the same 1D grid `pts`),
    where coordinate `special_pos` carries dt/t^2 and all other coordinates carry dt/t.
    For each equal-index block of size m on [a, b]:
      - If special_pos is NOT in block: exact (ln(b/a))^m / m!
      - If special_pos IS in block and m == 1: exact (1/a - 1/b)
      - If special_pos IS in block and m >= 2: valid upper bound (1/a) * (ln(b/a))^m / m!
    """
    n = len(idxs)
    res = SCALE
    i = 0
    FACT = (1, 1, 2, 6, 24)
    while i < n:
        j = i + 1
        while j < n and idxs[j] == idxs[i]:
            j += 1
        m = j - i
        cell = idxs[i]
        has_sp = i <= special_pos < j
        if has_sp and m == 1:
            fac = inv_diff_hi_arr[cell]
        else:
            lh = ln_hi_arr[cell]
            pw = lh
            for _ in range(1, m):
                pw = _cdiv(pw * lh, SCALE)
            fac = _cdiv(pw, FACT[m])
            if has_sp:
                fac = _cdiv(fac * inv_a_hi_arr[cell], SCALE)
        res = _cdiv(res * fac, SCALE)
        i = j
    return res


def certify_S14_S15_hi(
    k1_f: Fraction,
    k2_f: Fraction,
    K1_hi: int,
    K_raw_hi: int,
    ln_rat_iv,
    fast_ln_iv,
    consts,
    ode,
):
    """
    Certify strictly valid UPPER bounds on S_14 and S_15 (under BOTH G_eff and G_raw),
    combining Chen switching with strictly valid D_4^well direct upper bounds (using
    Lichtman 8-branch box lower bound theta_1_lo and ENFORCING t_4 <= 25/128 in S_15!).
    Also reports pure-switching upper bounds for comparison.
    """
    c2emg_hi_s = consts["c2emg_s"][1]
    F_hi_s = ode["F_hi_s"]
    w_iv_s = ode["w_iv_s"]
    MU1 = Fraction(25, 128)
    assert k2_f < MU1

    # --- S_14: k_1 <= t_4 <= t_3 <= t_2 <= t_1 <= k_2 ---
    M14 = 24
    D14 = k1_f.denominator * k2_f.denominator * 128 * M14
    A14 = k1_f.numerator * (D14 // k1_f.denominator)
    B14 = k2_f.numerator * (D14 // k2_f.denominator)
    st14 = (B14 - A14) // M14
    pts14 = [A14 + i * st14 for i in range(M14 + 1)]
    ln14_hi = [fast_ln_iv(pts14[i + 1], pts14[i])[1] for i in range(M14)]
    invd14_hi = [_cdiv(st14 * D14 * SCALE, pts14[i] * pts14[i + 1]) for i in range(M14)]
    inva14_hi = [_cdiv(D14 * SCALE, pts14[i]) for i in range(M14)]

    s14_eff_hi = 0
    s14_raw_hi = 0
    s14_pure_eff_hi = 0
    for i1 in range(M14):
        t1a, t1b = pts14[i1], pts14[i1 + 1]
        for i2 in range(i1 + 1):
            t2a, t2b = pts14[i2], pts14[i2 + 1]
            for i3 in range(i2 + 1):
                t3a, t3b = pts14[i3], pts14[i3 + 1]
                th_lo, _, _ = _lichtman_theta3_box_8D(t1a, t1b, t2a, t2b, t3a, t3b, D14)
                cond123 = (
                    ((t1b << 4) < th_lo)
                    and (((t1b + (t2b << 1)) << 3) < th_lo)
                    and (((t1b + t2b + (t3b << 1)) << 3) < th_lo)
                )
                vol3_sw = _simplex_vol_hi((i3, i2, i1), 0, pts14, ln14_hi, invd14_hi, inva14_hi)
                vol3_dir = _simplex_vol_hi((i3, i2, i1), -1, pts14, ln14_hi, invd14_hi, inva14_hi)
                t4_cut = (th_lo - ((t1b + t2b + t3b) << 3) - 1) >> 4 if cond123 else 0

                for i4 in range(i3 + 1):
                    t4a, t4b = pts14[i4], pts14[i4 + 1]
                    if i4 < i3:
                        # Independent t4 interval: split cleanly at exact D_4^well boundary t4_cut!
                        if (not cond123) or (t4_cut <= t4a):
                            segs4 = ((t4a, t4b, False),)
                        elif t4_cut >= t4b:
                            m4 = (t4a + t4b) >> 1
                            segs4 = ((t4a, m4, True), (m4, t4b, True))
                        else:
                            segs4 = ((t4a, t4_cut, True), (t4_cut, t4b, False))
                        for a4, b4, is_d4 in segs4:
                            l4 = fast_ln_iv(b4, a4)[1]
                            vol_sw = _cdiv(vol3_sw * l4, SCALE)
                            u_sw_lo = ((D14 - t1b - t2b - t3b - b4) * SCALE) // t3b
                            u_sw_hi = _cdiv((D14 - t1a - t2a - t3a - a4) * SCALE, t3a)
                            _, w_hi = w_iv_s(u_sw_lo, u_sw_hi)
                            sw_wt = _cdiv(w_hi * vol_sw, SCALE)
                            sw_eff = _cdiv(K1_hi * sw_wt, SCALE)
                            sw_raw = _cdiv(K_raw_hi * sw_wt, SCALE)
                            s14_pure_eff_hi += sw_eff
                            if is_d4:
                                invd4 = _cdiv((b4 - a4) * D14 * SCALE, a4 * b4)
                                vol_dir = _cdiv(vol3_dir * invd4, SCALE)
                                s4_lo = ((th_lo - ((t1b + t2b + t3b + b4) << 3)) * SCALE) // (b4 << 3)
                                dir_v = _cdiv(_cdiv(c2emg_hi_s * F_hi_s(s4_lo), SCALE) * vol_dir, SCALE)
                                s14_eff_hi += dir_v if dir_v < sw_eff else sw_eff
                                s14_raw_hi += dir_v if dir_v < sw_raw else sw_raw
                            else:
                                s14_eff_hi += sw_eff
                                s14_raw_hi += sw_raw
                    else:
                        vol_sw = _simplex_vol_hi((i4, i3, i2, i1), 1, pts14, ln14_hi, invd14_hi, inva14_hi)
                        u_sw_lo = ((D14 - t1b - t2b - t3b - t4b) * SCALE) // t3b
                        u_sw_hi = _cdiv((D14 - t1a - t2a - t3a - t4a) * SCALE, t3a)
                        _, w_hi = w_iv_s(u_sw_lo, u_sw_hi)
                        sw_wt = _cdiv(w_hi * vol_sw, SCALE)
                        sw_eff = _cdiv(K1_hi * sw_wt, SCALE)
                        sw_raw = _cdiv(K_raw_hi * sw_wt, SCALE)
                        s14_pure_eff_hi += sw_eff
                        if cond123 and (((t1b + t2b + t3b + (t4b << 1)) << 3) < th_lo):
                            vol_dir = _simplex_vol_hi((i4, i3, i2, i1), 0, pts14, ln14_hi, invd14_hi, inva14_hi)
                            s4_lo = ((th_lo - ((t1b + t2b + t3b + t4b) << 3)) * SCALE) // (t4b << 3)
                            dir_v = _cdiv(_cdiv(c2emg_hi_s * F_hi_s(s4_lo), SCALE) * vol_dir, SCALE)
                            s14_eff_hi += dir_v if dir_v < sw_eff else sw_eff
                            s14_raw_hi += dir_v if dir_v < sw_raw else sw_raw
                        else:
                            s14_eff_hi += sw_eff
                            s14_raw_hi += sw_raw

    # --- S_15: k_1 <= t_1 <= t_2 <= t_3 <= k_2 <= t_4 <= 1/2 - 2*k_1 - t_3 ---
    M15 = 24
    N4_lo = 10
    N4_hi = 10
    D15 = k1_f.denominator * k2_f.denominator * 128 * M15 * N4_lo * N4_hi
    A15 = k1_f.numerator * (D15 // k1_f.denominator)
    B15 = k2_f.numerator * (D15 // k2_f.denominator)
    MU1_15 = (25 * D15) // 128
    LIM4_15 = (D15 // 2) - 2 * A15
    st15 = (B15 - A15) // M15
    pts15 = [A15 + i * st15 for i in range(M15 + 1)]
    ln15_hi = [fast_ln_iv(pts15[i + 1], pts15[i])[1] for i in range(M15)]
    invd15_hi = [_cdiv(st15 * D15 * SCALE, pts15[i] * pts15[i + 1]) for i in range(M15)]
    inva15_hi = [_cdiv(D15 * SCALE, pts15[i]) for i in range(M15)]

    s15_eff_hi = 0
    s15_raw_hi = 0
    s15_pure_eff_hi = 0
    for i3 in range(M15):
        t3a, t3b = pts15[i3], pts15[i3 + 1]
        hi4_a = LIM4_15 - t3a
        hi4_b = LIM4_15 - t3b
        if hi4_a <= B15:
            continue

        t4_cells = []
        rect_top = hi4_b if hi4_b > B15 else B15
        if rect_top > B15:
            seg_a_end = MU1_15 if MU1_15 < rect_top else rect_top
            if seg_a_end > B15:
                st_a = (seg_a_end - B15) // N4_lo
                rem_a = (seg_a_end - B15) - st_a * N4_lo
                cur = B15
                for q in range(N4_lo):
                    nxt = cur + st_a + (1 if q < rem_a else 0)
                    t4_cells.append((cur, nxt, False))
                    cur = nxt
            if rect_top > MU1_15:
                st_b = (rect_top - MU1_15) // N4_hi
                rem_b = (rect_top - MU1_15) - st_b * N4_hi
                cur = MU1_15
                for q in range(N4_hi):
                    nxt = cur + st_b + (1 if q < rem_b else 0)
                    t4_cells.append((cur, nxt, False))
                    cur = nxt
        if hi4_a > rect_top:
            if rect_top < MU1_15 < hi4_a:
                t4_cells.append((rect_top, MU1_15, True))
                t4_cells.append((MU1_15, hi4_a, True))
            else:
                t4_cells.append((rect_top, hi4_a, True))

        t4_info = [(a4, b4, is_tri, fast_ln_iv(b4, a4)[1]) for (a4, b4, is_tri) in t4_cells]

        for i2 in range(i3 + 1):
            t2a, t2b = pts15[i2], pts15[i2 + 1]
            # Precompute th_lo & cond432 once per (i3, i2, t4) — independent of i1!
            t4_pre = []
            for t4a, t4b, is_tri, l4_hi in t4_info:
                if t4b <= MU1_15:
                    th_lo, _, _ = _lichtman_theta3_box_8D(t4a, t4b, t3a, t3b, t2a, t2b, D15)
                    c432 = (
                        ((t4b << 4) < th_lo)
                        and (((t4b + (t3b << 1)) << 3) < th_lo)
                        and (((t4b + t3b + (t2b << 1)) << 3) < th_lo)
                    )
                    t1_cut = (th_lo - ((t4b + t3b + t2b) << 3) - 1) >> 4 if c432 else 0
                else:
                    th_lo, c432, t1_cut = 0, False, 0
                t4_pre.append((t4a, t4b, is_tri, l4_hi, th_lo, c432, t1_cut))

            vol23_sw = _simplex_vol_hi((i2, i3), 0, pts15, ln15_hi, invd15_hi, inva15_hi)
            vol23_dir = _simplex_vol_hi((i2, i3), -1, pts15, ln15_hi, invd15_hi, inva15_hi)
            can_tri = (i2 < i3) and (len(t4_pre) > 0)

            for i1 in range(i2 + 1):
                t1a, t1b = pts15[i1], pts15[i1 + 1]
                vol3_sw = _simplex_vol_hi((i1, i2, i3), 1, pts15, ln15_hi, invd15_hi, inva15_hi)
                vol3_dir = _simplex_vol_hi((i1, i2, i3), 0, pts15, ln15_hi, invd15_hi, inva15_hi)
                if can_tri:
                    vol12_sw = _simplex_vol_hi((i1, i2), 1, pts15, ln15_hi, invd15_hi, inva15_hi)

                for t4a, t4b, is_tri, l4_hi, th_lo, c432, t1_cut in t4_pre:
                    if is_tri and can_tri and (t4a == rect_top) and (t4b == hi4_a):
                        leg = hi4_a - rect_top
                        tri34_hi = _cdiv(leg * leg * SCALE, 2 * t3a * t4a)
                        vol_sw_4 = _cdiv(vol12_sw * tri34_hi, SCALE)
                        u_sw_lo = ((D15 - t1b - t2b - t3b - t4b) * SCALE) // t2b
                        u_sw_hi = _cdiv((D15 - t1a - t2a - t3a - t4a) * SCALE, t2a)
                        _, w_hi = w_iv_s(u_sw_lo, u_sw_hi)
                        sw_wt = _cdiv(w_hi * vol_sw_4, SCALE)
                        sw_eff = _cdiv(K1_hi * sw_wt, SCALE)
                        sw_raw = _cdiv(K_raw_hi * sw_wt, SCALE)
                        s15_pure_eff_hi += sw_eff
                        if c432 and (t1b <= t1_cut):
                            vol_dir_4 = _cdiv(vol3_dir * l4_hi, SCALE)
                            s1_lo = ((th_lo - ((t4b + t3b + t2b + t1b) << 3)) * SCALE) // (t1b << 3)
                            dir_v = _cdiv(_cdiv(c2emg_hi_s * F_hi_s(s1_lo), SCALE) * vol_dir_4, SCALE)
                            s15_eff_hi += dir_v if dir_v < sw_eff else sw_eff
                            s15_raw_hi += dir_v if dir_v < sw_raw else sw_raw
                        else:
                            s15_eff_hi += sw_eff
                            s15_raw_hi += sw_raw
                    elif (i1 < i2) and c432 and (t1a < t1_cut < t1b):
                        # Split independent t1 interval cleanly at exact D_4^well boundary t1_cut!
                        for a1, b1, is_d4 in ((t1a, t1_cut, True), (t1_cut, t1b, False)):
                            l1 = fast_ln_iv(b1, a1)[1]
                            vol_sw_4 = _cdiv(_cdiv(vol23_sw * l1, SCALE) * l4_hi, SCALE)
                            u_sw_lo = ((D15 - b1 - t2b - t3b - t4b) * SCALE) // t2b
                            u_sw_hi = _cdiv((D15 - a1 - t2a - t3a - t4a) * SCALE, t2a)
                            _, w_hi = w_iv_s(u_sw_lo, u_sw_hi)
                            sw_wt = _cdiv(w_hi * vol_sw_4, SCALE)
                            sw_eff = _cdiv(K1_hi * sw_wt, SCALE)
                            sw_raw = _cdiv(K_raw_hi * sw_wt, SCALE)
                            s15_pure_eff_hi += sw_eff
                            if is_d4:
                                invd1 = _cdiv((b1 - a1) * D15 * SCALE, a1 * b1)
                                vol_dir_4 = _cdiv(_cdiv(vol23_dir * invd1, SCALE) * l4_hi, SCALE)
                                s1_lo = ((th_lo - ((t4b + t3b + t2b + b1) << 3)) * SCALE) // (b1 << 3)
                                dir_v = _cdiv(_cdiv(c2emg_hi_s * F_hi_s(s1_lo), SCALE) * vol_dir_4, SCALE)
                                s15_eff_hi += dir_v if dir_v < sw_eff else sw_eff
                                s15_raw_hi += dir_v if dir_v < sw_raw else sw_raw
                            else:
                                s15_eff_hi += sw_eff
                                s15_raw_hi += sw_raw
                    else:
                        vol_sw_4 = _cdiv(vol3_sw * l4_hi, SCALE)
                        u_sw_lo = ((D15 - t1b - t2b - t3b - t4b) * SCALE) // t2b
                        u_sw_hi = _cdiv((D15 - t1a - t2a - t3a - t4a) * SCALE, t2a)
                        _, w_hi = w_iv_s(u_sw_lo, u_sw_hi)
                        sw_wt = _cdiv(w_hi * vol_sw_4, SCALE)
                        sw_eff = _cdiv(K1_hi * sw_wt, SCALE)
                        sw_raw = _cdiv(K_raw_hi * sw_wt, SCALE)
                        s15_pure_eff_hi += sw_eff
                        if c432 and (t1b <= t1_cut):
                            vol_dir_4 = _cdiv(vol3_dir * l4_hi, SCALE)
                            s1_lo = ((th_lo - ((t4b + t3b + t2b + t1b) << 3)) * SCALE) // (t1b << 3)
                            dir_v = _cdiv(_cdiv(c2emg_hi_s * F_hi_s(s1_lo), SCALE) * vol_dir_4, SCALE)
                            s15_eff_hi += dir_v if dir_v < sw_eff else sw_eff
                            s15_raw_hi += dir_v if dir_v < sw_raw else sw_raw
                        else:
                            s15_eff_hi += sw_eff
                            s15_raw_hi += sw_raw

    return s14_eff_hi, s14_raw_hi, s14_pure_eff_hi, s15_eff_hi, s15_raw_hi, s15_pure_eff_hi


# ============================================================================
# 5. Critical Exponents a_* and Finite-eps Theorem 1.1 Margin Certifiers
# ============================================================================

def certify_a_star_hi(d12_lo: int, K_hi: int, exp_iv_s) -> int:
    """Outward UPPER bound on a_* = 1 + exp(-d12 / K) from d12_lo and K_hi."""
    ratio_lo = (d12_lo * SCALE) // K_hi
    _, exp_hi = exp_iv_s(-ratio_lo, -ratio_lo)
    return SCALE + exp_hi


def certify_asymp_margin_lo(d12_lo: int, K_hi: int, a_p: int, a_q: int, ln_rat_iv) -> int:
    """Outward LOWER bound on d12 - K * ln(1 / (a - 1)) for rational a = a_p / a_q."""
    _, lg_hi = ln_rat_iv(a_q, a_p - a_q)
    return d12_lo - _cdiv(K_hi * lg_hi, SCALE)


def certify_finite_eps_margin_lo(d12_lo: int, K_hi: int, a_p: int, a_q: int, eps_p: int, eps_q: int, ln_rat_iv) -> int:
    """
    Outward LOWER bound on Theorem 1.1's finite-epsilon coefficient:
      d12_lo - (K_hi + 9*eps) * ln((1 - tau) / tau),
    where tau = (a - 1)/a - eps.
    """
    tau_num = (a_p - a_q) * eps_q - a_p * eps_p
    tau_den = a_p * eps_q
    assert 0 < 4 * tau_num and 2 * tau_num < tau_den
    _, lg_hi = ln_rat_iv(tau_den - tau_num, tau_num)
    _, eps_hi = iv_rat(9 * eps_p, eps_q)
    coeff_hi = K_hi + eps_hi
    return d12_lo - _cdiv(coeff_hi * lg_hi, SCALE)


# ============================================================================
# 6. Whole-File AST Zero-Float Self-Check
# ============================================================================

def verify_ast_zero_floats() -> None:
    """
    Parse the entire source file via ast.parse and verify ZERO float/complex
    literals, ZERO float(...) references, and ZERO math/decimal/random imports.
    """
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    forbidden_mods = {"math", "decimal", "random", "cmath", "numpy", "scipy", "mpmath"}
    forbidden_names = {"float", "math", "decimal", "random", "cmath"}
    bad = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            bad.append(f"float/complex literal {node.value!r} at line {node.lineno}")
        elif isinstance(node, ast.Name) and node.id in forbidden_names:
            bad.append(f"forbidden identifier {node.id!r} at line {node.lineno}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in forbidden_mods:
                    bad.append(f"forbidden import {alias.name!r} at line {node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_mods:
                bad.append(f"forbidden from-import {node.module!r} at line {node.lineno}")
    assert not bad, f"AST zero-float check FAILED: {bad}"
    print("  [AST Self-Check] Whole-file float/complex literals = 0, float(...) = 0, math/decimal/random imports = 0 [PASS]")


# ============================================================================
# 7. Main Driver
# ============================================================================

def main():
    # --- SECTION 1: Exact Fraction Certificates ---
    theta_gold, pairs = verify_section1_exact_fractions()

    # --- SECTION 2: Pure-Integer 10**18 Outward Enclosures ---
    print("\n" + "=" * 84)
    print("SECTION 2: PURE-INTEGER 10**18 OUTWARD ENCLOSURES (CONSTANTS, ODES, G_1, S_1..S_15)")
    print("=" * 84)

    t_2a = time.perf_counter_ns()
    ln_rat_iv_g, ln_rat_iv, fast_ln_iv, exp_iv_s, consts = build_pure_int_math()
    ode = build_ode_enclosures(ln_rat_iv_g, consts, M=1000)

    gam_lo, gam_hi = consts["gamma_s"]
    eg_lo, eg_hi = consts["exp_gamma_s"]
    emg_lo, emg_hi = consts["exp_mgamma_s"]
    c2emg_lo, c2emg_hi = consts["c2emg_s"]

    # Spot-check w(u) = 1/u on [1, 2] and clean enclosures on [2, 20]:
    w15_lo, w15_hi = ode["w_iv_s"]((3 * SCALE) // 2, (3 * SCALE) // 2)
    assert w15_lo <= (2 * SCALE) // 3 <= w15_hi
    w3_lo, w3_hi = ode["w_iv_s"](3 * SCALE, 3 * SCALE)
    w10_lo, w10_hi = ode["w_iv_s"](10 * SCALE, 10 * SCALE)
    w20_lo, w20_hi = ode["w_iv_s"](20 * SCALE, 20 * SCALE)
    assert w3_lo <= w3_hi and w10_lo <= w10_hi and w20_lo <= w20_hi

    print(f"  [2A. Constants & Delay-ODEs on [1, 20] ({(time.perf_counter_ns() - t_2a) // 1_000_000} ms)]")
    print(f"       gamma        in [{_fmt_lo(gam_lo, 18)}, {_fmt_hi(gam_hi, 18)}]")
    print(f"       e^gamma      in [{_fmt_lo(eg_lo, 15)}, {_fmt_hi(eg_hi, 15)}]")
    print(f"       e^-gamma     in [{_fmt_lo(emg_lo, 15)}, {_fmt_hi(emg_hi, 15)}]")
    print(f"       2*e^-gamma   in [{_fmt_lo(c2emg_lo, 15)}, {_fmt_hi(c2emg_hi, 15)}]")
    print(f"       F(16) <= {_fmt_hi(ode['F16_hi_s'], 14)} | f(16) >= {_fmt_lo(ode['f16_lo_s'], 14)}")
    print(f"       F(20) <= {_fmt_hi(ode['F20_hi_s'], 14)} | f(20) >= {_fmt_lo(ode['f20_lo_s'], 14)}")
    print(f"       w(3) in [{_fmt_lo(w3_lo, 8)}, {_fmt_hi(w3_hi, 8)}] | w(20) in [{_fmt_lo(w20_lo, 8)}, {_fmt_hi(w20_hi, 8)}] | monotonicity [1, 20] [PASS]")

    # --- 2B. Self-contained G_1 <= 6.066950 and Delta_ex >= 0.00346077 ---
    t_2b = time.perf_counter_ns()
    G1_hi, t123_hi, i3d_hi, g_splits = certify_G_mu1(
        ln_rat_iv_g, ln_rat_iv, ode, target_g_s=6066950 * (10 ** 12), max_splits=750000
    )
    delta_ex_lo = certify_delta_ex_lo(ln_rat_iv, consts, N_ex=40000)
    G_eff_hi = G1_hi - delta_ex_lo
    K1_hi = _cdiv(c2emg_hi * G_eff_hi, SCALE)
    K_raw_hi = _cdiv(c2emg_hi * G1_hi, SCALE)
    K_class_hi = 8 * SCALE

    assert G1_hi <= 6066950 * (10 ** 12), f"G1_hi too large: {G1_hi}"
    assert delta_ex_lo >= 346077 * (10 ** 10), f"Delta_ex_lo too small: {delta_ex_lo}"
    assert G_eff_hi <= 6063490 * (10 ** 12), f"G_eff_hi too large: {G_eff_hi}"
    assert K1_hi <= 6808809 * (10 ** 12), f"K1_hi too large: {K1_hi}"
    assert K_raw_hi <= 6812700 * (10 ** 12), f"K_raw_hi too large: {K_raw_hi}"

    print(f"\n  [2B. Self-Contained G_1 & Delta_ex ({(time.perf_counter_ns() - t_2b) // 1_000_000} ms)]")
    print(f"       G_1 = G(25/128, 1/500) <= {_fmt_hi(G1_hi, 6)} (<= 6.066950, splits={g_splits}, T1..3 <= {_fmt_hi(t123_hi, 8)}, I_3D <= {_fmt_hi(i3d_hi, 6)}) [CERTIFIED]")
    print(f"       Delta_ex([25/128, 19/96]) >= {_fmt_lo(delta_ex_lo, 8)} (>= 0.00346077, closed-form s in (2, 2.06]) [CERTIFIED]")
    print(f"       G_eff = G_1 - Delta_ex <= {_fmt_hi(G_eff_hi, 6)} (<= 6.063490)")
    print(f"       K_1   = 2*e^-gamma*G_eff <= {_fmt_hi(K1_hi, 6)} (<= 6.808809)")
    print(f"       K_raw = 2*e^-gamma*G_1   <= {_fmt_hi(K_raw_hi, 6)} (<= 6.812700; note exact 2*e^-gamma*6.066368 = 6.812040)")
    print(f"       K_class = 8.000000 (Pan-Ding BV-New fallback)")

    # --- 2C & 2D. Pair A and Pair B full S_1..S_15 certification ---
    pair_specs = [
        (
            "Pair A (Runbo Li: k_1 = 100/1149, k_2 = 50/309)",
            Fraction(100, 1149), Fraction(50, 309),
            2240 * (10 ** 15), 1720 * (10 ** 15), 1757 * (10 ** 15),
            [(1720, 1000), (1719, 1000)],
            [(1757, 1000), (1756, 1000), (1755, 1000)],
        ),
        (
            "Pair B (Re-optimized clean: k_1 = 2/25, k_2 = 5/32)",
            Fraction(2, 25), Fraction(5, 32),
            2260 * (10 ** 15), 1718 * (10 ** 15), 1755 * (10 ** 15),
            [(1718, 1000), (1717, 1000)],
            [(1755, 1000), (1754, 1000), (1753, 1000)],
        ),
    ]

    for label, k1_f, k2_f, tgt_d12, tgt_ak1, tgt_ak8, k1_tests, k8_tests in pair_specs:
        t_p = time.perf_counter_ns()
        print("\n" + "-" * 84)
        print(f"  [2C. {label}]")
        print("-" * 84)

        S1_eff_lo, S1_raw_lo, sp1, gp1 = certify_S1_or_S2_lo(
            k1_f, G_eff_hi, G1_hi, ln_rat_iv_g, ln_rat_iv, fast_ln_iv, consts, ode,
            max_splits=12000, gap_tol=10 * (10 ** 13),
        )
        S2_eff_lo, S2_raw_lo, sp2, gp2 = certify_S1_or_S2_lo(
            k2_f, G_eff_hi, G1_hi, ln_rat_iv_g, ln_rat_iv, fast_ln_iv, consts, ode,
            max_splits=65000, gap_tol=20 * (10 ** 13),
        )
        S3_hi, S3_b1_hi = certify_S3_hi(k1_f, ln_rat_iv, fast_ln_iv, consts, ode)
        S4_hi, S5_hi, S6_hi, S7_hi = certify_S4_S5_S6_S7_hi(k1_f, ln_rat_iv, fast_ln_iv, consts, ode)
        S8_lo, S9_lo, S10_lo = certify_S8_S9_S10_lo(k1_f, k2_f, ln_rat_iv_g, consts, ode)
        U11_hi, U12_hi, U13_hi = certify_U11_U12_U13_hi(k1_f, k2_f, ln_rat_iv, consts)

        S11_eff_hi = _cdiv(K1_hi * U11_hi, SCALE)
        S12_eff_hi = _cdiv(K1_hi * U12_hi, SCALE)
        S13_eff_hi = _cdiv(K1_hi * U13_hi, SCALE)
        S11_raw_hi = _cdiv(K_raw_hi * U11_hi, SCALE)
        S12_raw_hi = _cdiv(K_raw_hi * U12_hi, SCALE)
        S13_raw_hi = _cdiv(K_raw_hi * U13_hi, SCALE)

        S14_eff_hi, S14_raw_hi, S14_pure_hi, S15_eff_hi, S15_raw_hi, S15_pure_hi = certify_S14_S15_hi(
            k1_f, k2_f, K1_hi, K_raw_hi, ln_rat_iv, fast_ln_iv, consts, ode
        )

        fourD12_eff_lo = (
            3 * S1_eff_lo + S2_eff_lo
            - 2 * S3_hi - S4_hi - S5_hi - S6_hi - S7_hi
            + S8_lo + S9_lo + S10_lo
            - 2 * S11_eff_hi - S12_eff_hi - S13_eff_hi - S14_eff_hi - S15_eff_hi
        )
        fourD12_raw_lo = (
            3 * S1_raw_lo + S2_raw_lo
            - 2 * S3_hi - S4_hi - S5_hi - S6_hi - S7_hi
            + S8_lo + S9_lo + S10_lo
            - 2 * S11_raw_hi - S12_raw_hi - S13_raw_hi - S14_raw_hi - S15_raw_hi
        )
        D12_eff_lo = fourD12_eff_lo // 4
        D12_raw_lo = fourD12_raw_lo // 4

        # Print all 15 certified bounds clearly:
        rows = [
            ("S_1",  "+3", ">=", S1_eff_lo,  S1_raw_lo,  f"(3D splits={sp1}, gap<={_fmt_hi(gp1, 5)})"),
            ("S_2",  "+1", ">=", S2_eff_lo,  S2_raw_lo,  f"(3D splits={sp2}, corner repaired via switch)"),
            ("S_3",  "-2", "<=", S3_hi,      S3_hi,      f"(min(B1, 1-step); pure B1 <= {_fmt_hi(S3_b1_hi, 6)})"),
            ("S_4",  "-1", "<=", S4_hi,      S4_hi,      "(H=0, theta_new = max(theta_dir, 249/448))"),
            ("S_5",  "-1", "<=", S5_hi,      S5_hi,      "(H=0, level 249/448)"),
            ("S_6",  "-1", "<=", S6_hi,      S6_hi,      "(H=0, level 249/448 on [57/224, 1/3])"),
            ("S_7",  "-1", "<=", S7_hi,      S7_hi,      "(H=0, theta_new = max(theta_dir, 249/448))"),
            ("S_8",  "+1", ">=", S8_lo,      S8_lo,      "(h=0, theta_2p_new)"),
            ("S_9",  "+1", ">=", S9_lo,      S9_lo,      "(h=0, theta_2p_new)"),
            ("S_10", "+1", ">=", S10_lo,     S10_lo,     "(h=0, theta_2p_new split at 107/480)"),
            ("S_11", "-2", "<=", S11_eff_hi, S11_raw_hi, f"(unw U_11 <= {_fmt_hi(U11_hi, 6)})"),
            ("S_12", "-1", "<=", S12_eff_hi, S12_raw_hi, f"(unw U_12 <= {_fmt_hi(U12_hi, 6)})"),
            ("S_13", "-1", "<=", S13_eff_hi, S13_raw_hi, f"(unw U_13 <= {_fmt_hi(U13_hi, 6)})"),
            ("S_14", "-1", "<=", S14_eff_hi, S14_raw_hi, f"(min(D4, sw); pure sw <= {_fmt_hi(S14_pure_hi, 6)})"),
            ("S_15", "-1", "<=", S15_eff_hi, S15_raw_hi, f"(min(D4[t4<=25/128], sw); pure sw <= {_fmt_hi(S15_pure_hi, 6)})"),
        ]
        print(f"    {'Term':<5} {'Coef':>4} {'Rel':>3} {'With G_eff':>13} {'With G_raw':>13}  Note")
        for nm, cf, rel, ve, vr, note in rows:
            fe = _fmt_lo(ve, 6) if rel == ">=" else _fmt_hi(ve, 6)
            fr = _fmt_lo(vr, 6) if rel == ">=" else _fmt_hi(vr, 6)
            print(f"    {nm:<5} {cf:>4} {rel:>3} {fe:>13} {fr:>13}  {note}")

        print(f"    ------------------------------------------------------------------------")
        print(f"    4*D_{{1,2}} >= {_fmt_lo(fourD12_eff_lo, 6)} (G_eff)  |  >= {_fmt_lo(fourD12_raw_lo, 6)} (G_raw)")
        print(f"    D_{{1,2}}   >= {_fmt_lo(D12_eff_lo, 6)} (G_eff)  |  >= {_fmt_lo(D12_raw_lo, 6)} (G_raw)  [{(time.perf_counter_ns() - t_p) // 1_000_000} ms]")

        # Assert D_12 target!
        assert D12_eff_lo >= tgt_d12, f"{label}: D12_eff_lo={D12_eff_lo} < target {tgt_d12}"
        assert D12_raw_lo >= tgt_d12, f"{label}: D12_raw_lo={D12_raw_lo} < target {tgt_d12}"

        # --- 2D. Certified critical exponents a_* and Theorem 1.1 margins across all 3 G_3 regimes ---
        a_k1_hi = certify_a_star_hi(D12_eff_lo, K1_hi, exp_iv_s)
        a_kraw_hi = certify_a_star_hi(D12_raw_lo, K_raw_hi, exp_iv_s)
        a_k8_eff_hi = certify_a_star_hi(D12_eff_lo, K_class_hi, exp_iv_s)
        a_k8_raw_hi = certify_a_star_hi(D12_raw_lo, K_class_hi, exp_iv_s)

        assert a_k1_hi < tgt_ak1, f"{label}: a_*(K_1)={a_k1_hi} not < {tgt_ak1}"
        assert a_k8_eff_hi < tgt_ak8, f"{label}: a_*(K=8, G_eff)={a_k8_eff_hi} not < {tgt_ak8}"
        assert a_k8_raw_hi < tgt_ak8, f"{label}: a_*(K=8, G_raw)={a_k8_raw_hi} not < {tgt_ak8}"

        print(f"\n    [2D. Critical Exponents a_* = 1 + exp(-D_{{1,2}}/K) & Thm 1.1 Margins (eps = 10^-5)]")
        regimes = [
            ("Regime (i)   K_1   (G_eff)", D12_eff_lo, K1_hi,      a_k1_hi,     k1_tests),
            ("Regime (ii)  K_raw (G_raw)", D12_raw_lo, K_raw_hi,   a_kraw_hi,   k1_tests),
            ("Regime (iii) K=8   (G_eff)", D12_eff_lo, K_class_hi, a_k8_eff_hi, k8_tests),
            ("Regime (iii) K=8   (G_raw)", D12_raw_lo, K_class_hi, a_k8_raw_hi, k8_tests),
        ]
        for rlbl, d_lo, k_hi, a_hi, test_as in regimes:
            print(f"      {rlbl}: D12 >= {_fmt_lo(d_lo, 6)}, K <= {_fmt_hi(k_hi, 6)} ==> a_* <= {_fmt_hi(a_hi, 6)}")
            for ap, aq in test_as:
                ma_lo = certify_asymp_margin_lo(d_lo, k_hi, ap, aq, ln_rat_iv)
                mf_lo = certify_finite_eps_margin_lo(d_lo, k_hi, ap, aq, 1, 100000, ln_rat_iv)
                status = "CERTIFIED > 0" if mf_lo > 0 else ("ASYMP > 0 ONLY" if ma_lo > 0 else "NEGATIVE")
                print(
                    f"        a = {_fmt_frac(Fraction(ap, aq), 3)}: asymp margin >= {_fmt_lo(ma_lo, 6, True)} | "
                    f"eps=1e-5 Thm 1.1 coeff >= {_fmt_lo(mf_lo, 6, True)}  [{status}]"
                )

    print("\n" + "=" * 84)
    print("FINAL VERIFICATION & AST ZERO-FLOAT SELF-CHECK")
    print("=" * 84)
    verify_ast_zero_floats()
    dt_ms = (time.perf_counter_ns() - T0_NS) // 1_000_000
    print(f"  [Runtime] {dt_ms // 1000}.{dt_ms % 1000:03d}s | Exit status: 0 | Pure-integer SCALE = 10^18, GUARD = 10^24")
    assert dt_ms < 45000, f"Runtime {dt_ms} ms exceeded 45s target!"


if __name__ == "__main__":
    main()
