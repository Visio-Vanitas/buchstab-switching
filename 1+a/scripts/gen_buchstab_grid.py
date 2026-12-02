"""
Generate `OnePlusA/Numerics/BuchstabGridData.lean` with balanced `BTab Nat` tables
(`M = 500`, `K_MAX = 9`, `scaleS = 10^12`) for `(s*F(s), s*f(s), u*w(u))`.

Uses ZERO floating-point arithmetic (`int` only).
"""

from __future__ import annotations

from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT_PATH = ROOT / "OnePlusA" / "Numerics" / "BuchstabGridData.lean"

SCALE = 10**12
M = 500
K_MAX = 9
N = K_MAX * M  # 4500 -> 4501 grid points (0..4500)

# From OnePlusA.Numerics.LogExpGamma.cBuchstab_bounds
C_LO = 3_562_140_000_000
C_HI = 3_562_150_000_000


def cdiv(a: int, b: int) -> int:
    assert b > 0
    return (a + b - 1) // b


def log14(num: int, den: int) -> tuple[int, int]:
    """Exact mirror of `OnePlusA.Numerics.log14Lo/log14Hi`."""
    a = num - den
    b = num + den
    t_lo = (2 * SCALE * a) // b
    t_hi = cdiv(2 * SCALE * a, b)
    s_lo = 0
    s_hi = 0
    a2 = a * a
    b2 = b * b
    for j in range(14):
        d = 2 * j + 1
        s_lo += t_lo // d
        s_hi += cdiv(t_hi, d)
        t_lo = (t_lo * a2) // b2
        t_hi = cdiv(t_hi * a2, b2)
    tail_hi = cdiv(9 * t_hi, 8 * 29)
    return s_lo, s_hi + tail_hi


L2_LO, L2_HI = log14(2, 1)


def log_any(num: int, den: int) -> tuple[int, int]:
    """Exact mirror of `OnePlusA.Numerics.logAnyLo/logAnyHi`."""
    lo = 0
    hi = 0
    while num > 2 * den:
        lo += L2_LO
        hi += L2_HI
        den *= 2
    a, b = log14(num, den)
    return lo + a, hi + b


def compute_tables() -> dict[str, list[int]]:
    phi_F_lo = [0] * (N + 1)
    phi_F_hi = [0] * (N + 1)
    phi_f_lo = [0] * (N + 1)
    phi_f_hi = [0] * (N + 1)

    for i in range(1, 3 * M + 1):
        phi_F_lo[i] = C_LO
        phi_F_hi[i] = C_HI

    for i in range(2 * M + 1, 4 * M + 1):
        l_lo, l_hi = log_any(i - M, M)
        phi_f_lo[i] = (C_LO * l_lo) // SCALE
        phi_f_hi[i] = cdiv(C_HI * l_hi, SCALE)

    for i in range(3 * M, N):
        f_inc_lo = phi_f_lo[i - M] // (i - M)
        f_inc_hi = cdiv(phi_f_hi[i + 1 - M], i + 1 - M)
        phi_F_lo[i + 1] = phi_F_lo[i] + f_inc_lo
        phi_F_hi[i + 1] = phi_F_hi[i] + f_inc_hi
        if i >= 4 * M:
            inc_lo = phi_F_lo[i + 1 - M] // (i + 1 - M)
            inc_hi = cdiv(phi_F_hi[i - M], i - M)
            phi_f_lo[i + 1] = phi_f_lo[i] + inc_lo
            phi_f_hi[i + 1] = phi_f_hi[i] + inc_hi

    w_lo = [0] * (N + 1)
    w_hi = [0] * (N + 1)
    for i in range(M, 2 * M + 1):
        w_lo[i] = SCALE
        w_hi[i] = SCALE
    for i in range(2 * M + 1, 3 * M + 1):
        l_lo, l_hi = log_any(i - M, M)
        w_lo[i] = SCALE + l_lo
        w_hi[i] = SCALE + l_hi
    for i in range(3 * M, N):
        wc_lo_lag = (w_lo[i - M] * M) // (i + 1 - M)
        wc_hi_lag = cdiv(w_hi[i + 1 - M] * M, i - M)
        w_lo[i + 1] = w_lo[i] + wc_lo_lag // M
        w_hi[i + 1] = w_hi[i] + cdiv(wc_hi_lag, M)

    for i in range(1, N + 1):
        assert phi_F_lo[i] <= phi_F_hi[i]
        assert phi_f_lo[i] <= phi_f_hi[i]
        if i >= M:
            assert w_lo[i] <= w_hi[i]

    return {
        "PhiLoTab": phi_F_lo,
        "PhiHiTab": phi_F_hi,
        "phiLoTab": phi_f_lo,
        "phiHiTab": phi_f_hi,
        "WLoTab": w_lo,
        "WHiTab": w_hi,
    }


def _btab_lookup(arr: list[int], idx: int, step: int, n: int, default: int = 0) -> int:
    if idx >= len(arr):
        return default
    if n == 0:
        return arr[idx]
    m = (n - 1) // 2
    if (n - 1) % 2 == 0:
        return _btab_lookup(arr, idx + step, step * 2, m, default)
    return _btab_lookup(arr, idx + 2 * step, step * 2, m, default)


def emit_btab_lines(name: str, arr: list[int]) -> list[str]:
    """Emit a balanced `BTab Nat` matching `BTab.getD`, split at `step == 32` so every `def` is small."""
    n_len = len(arr)
    for test_k in (0, 1, 2, 3, 4, 5, 500, 1000, 1500, 2000, n_len - 1):
        if 0 <= test_k < n_len:
            assert _btab_lookup(arr, 0, 1, test_k) == arr[test_k]

    out: list[str] = []

    def build_expr(idx: int, step: int) -> str:
        if idx >= n_len:
            return ".empty"
        left = build_expr(idx + step, step * 2)
        right = build_expr(idx + 2 * step, step * 2)
        return f"(.node {arr[idx]} {left} {right})"

    def build_top(idx: int, step: int) -> str:
        if idx >= n_len:
            return ".empty"
        if step == 32:
            sub_name = f"{name}_sub_{idx}"
            out.append(f"private def {sub_name} : BTab Nat := {build_expr(idx, step)}")
            return sub_name
        left = build_top(idx + step, step * 2)
        right = build_top(idx + 2 * step, step * 2)
        return f"(.node {arr[idx]} {left} {right})"

    top_expr = build_top(0, 1)
    out.append(f"def {name} : BTab Nat := {top_expr}")
    out.append("")
    return out


def main() -> None:
    tabs = compute_tables()
    lines = [
        "import OnePlusA.Numerics.BTab",
        "",
        "/-!",
        "# Auto-Generated Buchstab ODE `BTab Nat` Tables (`M = 500`, `[0, 9]`, `scaleS = 10^12`)",
        "",
        "Generated by `scripts/gen_buchstab_grid.py`. Pure integer (`Nat`), no floats.",
        "-/",
        "",
        "namespace OnePlusA.Numerics",
        "",
        f"def gridM : Nat := {M}",
        f"def gridKMax : Nat := {K_MAX}",
        f"def gridN : Nat := {N}",
        f"def cLoNat : Nat := {C_LO}",
        f"def cHiNat : Nat := {C_HI}",
        "",
    ]
    for name, arr in tabs.items():
        lines.extend(emit_btab_lines(name, arr))
    lines.append("end OnePlusA.Numerics")
    lines.append("")
    OUT_PATH.write_text("\n".join(lines), encoding="utf-8")
    f_lo9 = (tabs["PhiLoTab"][N] * M) // N
    f_hi9 = cdiv(tabs["PhiHiTab"][N] * M, N)
    fl_lo9 = (tabs["phiLoTab"][N] * M) // N
    fl_hi9 = cdiv(tabs["phiHiTab"][N] * M, N)
    wc8_lo = min((tabs["WLoTab"][i] * M) // (i + 1) for i in range(8 * M, 9 * M))
    wc8_hi = max(cdiv(tabs["WHiTab"][i + 1] * M, i) for i in range(8 * M, 9 * M))
    print(f"Wrote {OUT_PATH} ({OUT_PATH.stat().st_size} bytes)")
    print(f"F(9) in [{f_lo9}, {f_hi9}] / 1e12")
    print(f"f(9) in [{fl_lo9}, {fl_hi9}] / 1e12")
    print(f"w([8,9]) in [{wc8_lo}, {wc8_hi}] / 1e12")


if __name__ == "__main__":
    main()
