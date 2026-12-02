import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic

/-!
# Buchstab ODEs (`F`, `f`), Switching Weight `w(u)`, and Continuous Sieve Integrals

Leaf-clean definitions for both tracks:
- `Track 1`: `wuTermIntegralTrack1` using ONLY `θ_Gold = 249/448` (`ABL (2021) Theorem 6` +
  `Theorem 1.4-Goldbach`), with ZERO preprint inputs.
- `Track 2`: `lichtmanTheta1`, `g1Integral`, `deltaExIntegral`, `wuTermIntegralTrack2`.
-/

namespace OnePlusA

open scoped Classical
open MeasureTheory intervalIntegral

noncomputable section

section Constants

/-- Euler–Mascheroni constant `γ`. -/
noncomputable def gammaEM : ℝ := Real.eulerMascheroniConstant

/-- `e^γ`. -/
noncomputable def eGamma : ℝ := Real.exp gammaEM

/-- `e^{-γ}`. -/
noncomputable def eNegGamma : ℝ := Real.exp (-gammaEM)

/-- Buchstab constant `c = 2 e^γ`. -/
noncomputable def cBuchstab : ℝ := 2 * eGamma

/-- Pre-factor `2 e^{-γ}`. -/
noncomputable def twoENegGamma : ℝ := 2 * eNegGamma

end Constants

section BuchstabODE

/-- Recursive Buchstab delay-ODE auxiliary pair `(F(s), f(s))`. -/
noncomputable def buchstabPairAux (c : ℝ) : ℕ → ℝ → ℝ × ℝ
  | 0, s =>
      if s ≤ 0 then (0, 0) else (c / s, 0)
  | n + 1, s =>
      if s ≤ (n : ℝ) + 2 then
        buchstabPairAux c n s
      else if n = 0 then
        (c / s, (∫ t in (2 : ℝ)..s, (buchstabPairAux c 0 (t - 1)).1) / s)
      else
        let prev := buchstabPairAux c n ((n : ℝ) + 2)
        ( (((n : ℝ) + 2) * prev.1 + ∫ t in ((n : ℝ) + 2)..s, (buchstabPairAux c n (t - 1)).2) / s,
          (((n : ℝ) + 2) * prev.2 + ∫ t in ((n : ℝ) + 2)..s, (buchstabPairAux c n (t - 1)).1) / s )

/-- Full Buchstab pair `(F(s), f(s))` with normalization `s F(s) = c` on `(0, 3]`. -/
noncomputable def buchstabPair (c s : ℝ) : ℝ × ℝ :=
  buchstabPairAux c (Nat.ceil s) s

/-- Upper linear sieve function `F(s)` with scale `c`. -/
noncomputable def buchstabF (c s : ℝ) : ℝ := (buchstabPair c s).1

/-- Lower linear sieve function `f(s)` with scale `c`. -/
noncomputable def buchstabf (c s : ℝ) : ℝ := (buchstabPair c s).2

/-- Recursive Buchstab switching weight `ω(u)` (`1/u` on `(1, 2]`, `(u ω(u))' = ω(u - 1)`). -/
noncomputable def buchstabWAux : ℕ → ℝ → ℝ
  | 0, u => 1 / u
  | k + 1, u =>
      if u ≤ (k : ℝ) + 2 then
        buchstabWAux k u
      else
        (((k : ℝ) + 2) * buchstabWAux k ((k : ℝ) + 2) +
          ∫ t in ((k : ℝ) + 2)..u, buchstabWAux k (t - 1)) / u

/-- Buchstab switching weight `ω(u)` (`0` for `u ≤ 1`). -/
noncomputable def buchstabW (u : ℝ) : ℝ :=
  if u ≤ 1 then 0 else buchstabWAux ⌊u - 1⌋₊ u

end BuchstabODE

section ContinuousIntegrals

/-- Unscaled 1D direct sieve integral `(2 e^{-γ} / k₁) * ∫_a^b F((θ - t)/k₁) / t dt`. -/
noncomputable def oneDDirectF (k1 : ℚ) (θ a b : ℝ) : ℝ :=
  (twoENegGamma / (k1 : ℝ)) * ∫ t in a..b, buchstabF cBuchstab ((θ - t) / (k1 : ℝ)) / t

/-- Unscaled 2D triangular direct sieve integral `(2 e^{-γ} / k₁) * ∫∫_{a ≤ t₁ ≤ t₂ ≤ b} f((θ - t₁ - t₂)/k₁) / (t₁ t₂)`. -/
noncomputable def twoDTriDirectf (k1 : ℚ) (θ a b : ℝ) : ℝ :=
  (twoENegGamma / (k1 : ℝ)) *
    ∫ t1 in a..b, ∫ t2 in t1..b, buchstabf cBuchstab ((θ - t1 - t2) / (k1 : ℝ)) / (t1 * t2)

/-- Unscaled 2D rectangular direct sieve integral `(2 e^{-γ} / k₁) * ∫_{a₁}^{b₁} ∫_{a₂}^{b₂} f((θ - t₁ - t₂)/k₁) / (t₁ t₂)`. -/
noncomputable def twoDDirectf (k1 : ℚ) (θ a1 b1 a2 b2 : ℝ) : ℝ :=
  (twoENegGamma / (k1 : ℝ)) *
    ∫ t1 in a1..b1, ∫ t2 in a2..b2, buchstabf cBuchstab ((θ - t1 - t2) / (k1 : ℝ)) / (t1 * t2)

/-- Exact 2D unweighted 3-prime switching integral `∫_{a₁}^{b₁} ∫_{lo₂(t₁)}^{(1 - t₁)/2} 1 / (t₁ t₂ (1 - t₁ - t₂)) dt₂ dt₁`. -/
noncomputable def threePrimeU (a1 b1 : ℝ) (lo2 : ℝ → ℝ) : ℝ :=
  ∫ t1 in a1..b1, ∫ t2 in lo2 t1..((1 - t1) / 2), 1 / (t1 * t2 * (1 - t1 - t2))

/-- 4-prime Track 1 kernel `min(D₄^well(249/448), K_sw * ω((1 - Σ tᵢ)/t₂))`. -/
noncomputable def track1Kernel4 (K_sw t1 t2 t3 t4 : ℝ) : ℝ :=
  let sw := K_sw * buchstabW ((1 - (t1 + t2 + t3 + t4)) / t2)
  let θ := (249 / 448 : ℝ)
  if 2 * t4 ≤ θ ∧ t4 + 2 * t3 ≤ θ ∧ t4 + t3 + 2 * t2 ≤ θ ∧ t4 + t3 + t2 + 2 * t1 ≤ θ then
    min (twoENegGamma * buchstabF cBuchstab ((θ - (t1 + t2 + t3 + t4)) / t2)) sw
  else sw

/-- Track 1 (`θ = 249/448` ONLY, ZERO preprints) continuous integral for Wu term `i : Fin 15`. -/
noncomputable def wuTermIntegralTrack1 (k1 k2 σ : ℚ) (K_sw : ℝ) : Fin 15 → ℝ
  | ⟨0, _⟩ => (twoENegGamma / (k1 : ℝ)) * buchstabf cBuchstab (((249 / 448 : ℝ)) / (k1 : ℝ))
  | ⟨1, _⟩ => (twoENegGamma / (k2 : ℝ)) * buchstabf cBuchstab (((249 / 448 : ℝ)) / (k2 : ℝ))
  | ⟨2, _⟩ => oneDDirectF k1 (249 / 448) (k1 : ℝ) (25 / 128)
  | ⟨3, _⟩ => oneDDirectF k1 (249 / 448) (25 / 128) (1 / 4)
  | ⟨4, _⟩ => oneDDirectF k1 (249 / 448) (1 / 4) (57 / 224)
  | ⟨5, _⟩ => oneDDirectF k1 (249 / 448) (57 / 224) (1 / 3)
  | ⟨6, _⟩ => oneDDirectF k1 (249 / 448) (25 / 128) (σ : ℝ)
  | ⟨7, _⟩ => twoDTriDirectf k1 (249 / 448) (k1 : ℝ) (k2 : ℝ)
  | ⟨8, _⟩ => twoDDirectf k1 (249 / 448) (k1 : ℝ) (k2 : ℝ) (k2 : ℝ) (25 / 128)
  | ⟨9, _⟩ => twoDDirectf k1 (249 / 448) (k1 : ℝ) (k2 : ℝ) (25 / 128) (σ : ℝ)
  | ⟨10, _⟩ => K_sw * threePrimeU (σ : ℝ) (1 / 3) (fun t1 => t1)
  | ⟨11, _⟩ => K_sw * threePrimeU (k1 : ℝ) (1 / 3) (fun _ => 1 / 3)
  | ⟨12, _⟩ => K_sw * threePrimeU (k2 : ℝ) (σ : ℝ) (fun _ => (σ : ℝ))
  | ⟨13, _⟩ =>
      ∫ t1 in (k1 : ℝ)..(k2 : ℝ), ∫ t2 in t1..(k2 : ℝ),
        ∫ t3 in t2..(k2 : ℝ), ∫ t4 in t3..(k2 : ℝ),
          track1Kernel4 K_sw t1 t2 t3 t4 / (t1 * t2 ^ 2 * t3 * t4)
  | ⟨14, _⟩ =>
      ∫ t1 in (k1 : ℝ)..(k2 : ℝ), ∫ t2 in t1..(k2 : ℝ),
        ∫ t3 in t2..(k2 : ℝ), ∫ t4 in (k2 : ℝ)..(σ : ℝ),
          track1Kernel4 K_sw t1 t2 t3 t4 / (t1 * t2 ^ 2 * t3 * t4)

/-! ### Track 2 Definitions (`Lichtman3` `arXiv:2309.08522v1` + `T1`) -/

/-- `T1` Lemma 2.2 direct distribution level `θ_dir(w; α)`. -/
noncomputable def lichtmanThetaDir (w α : ℝ) : ℝ :=
  if w ≤ 25 / 128 - (3 / 4) * α then 153 / 256 - (3 / 8) * α
  else if w ≤ 25 / 128 then max (153 / 256 - (3 / 8) * α) ((1 + w) / 2)
  else if w ≤ 57 / 224 then (57 / 64 - (3 / 2) * w)
  else 1 / 2

/-- Piecewise `min((1 + z)/2, 57/64 - (3/2) z)` threshold appearing in branches 3, 4, 7, 8 of `lichtmanTheta3`. -/
noncomputable def lichtmanThPiece (z : ℝ) : ℝ :=
  if z ≤ 25 / 128 then (1 + z) / 2 else 57 / 64 - (3 / 2) * z

/-- `Lichtman3` eq. (6.4)/(7.3) 8-branch maximum level `θ₃(x, y, z)` matching `_lichtman_theta3_box_8D`. -/
noncomputable def lichtmanTheta3Raw (x y z : ℝ) : ℝ :=
  let b1 := (1 + x) / 2
  let b2 := (1 + y) / 2
  let b3 := lichtmanThPiece (x + y)
  let b4 := lichtmanThPiece (x + y + z)
  let x5 := min (153 / 256 - (3 / 8) * z) (1 - 2 * y)
  let b5 := if b1 ≤ x5 then x5 else 1 / 2
  let x6 := min (153 / 256 - (3 / 8) * y) (1 - 2 * z)
  let b6 := if b1 ≤ x6 then x6 else 1 / 2
  let v7 := lichtmanThPiece (x + z)
  let b7 := if x + 2 * y + z ≤ v7 then v7 else 1 / 2
  let v8 := lichtmanThPiece (y + z)
  let b8 := if 2 * x + y + z ≤ v8 then v8 else 1 / 2
  max (max (max b1 b2) (max b3 b4)) (max (max b5 b6) (max b7 b8))

/-- Lichtman 3-variable level `θ₃(x, y, z) = max(1/2, θ₃^raw(x, y, z))`. -/
noncomputable def lichtmanTheta3 (x y z : ℝ) : ℝ :=
  max (1 / 2) (lichtmanTheta3Raw x y z)

/-- Upper bound `F_eff(t, u, v; G_sw)` inside the 3D Buchstab integral for `G(ℓ, ε)` (`ε = 1/500`). -/
noncomputable def gEffKernel3D (G_sw t u v : ℝ) : ℝ :=
  let th := lichtmanTheta3 v u t
  let s := (th - t - u - v) / v
  let sw := G_sw * buchstabW ((1 - t - u - v) / v)
  if 2 * t < th ∧ t + 2 * u < th ∧ t + u + 2 * v < th then
    min (buchstabF cBuchstab s) sw - 1
  else sw - 1

/-- Self-contained `G_1 = G(25/128, 1/500)` fixed point:
`1/ℓ - I_3D` on `[ε, ℓ]` (`s ≥ 20` tail bounded cleanly by monotone ODE sandwich). -/
noncomputable def g1Integral3D (G_sw ℓ eps : ℝ) : ℝ :=
  1 / ℓ -
    ∫ t in eps..ℓ, ∫ u in eps..t, ∫ v in eps..u, gEffKernel3D G_sw t u v / (t * u * v ^ 2)

/-- Closed-form `Δ_ex([25/128, 19/96])` excess integral matching `certify_delta_ex_lo`:
`∫_{25/128}^{19/96} f((57/64 - (5/2) t) / t) / t^2 dt`. -/
noncomputable def deltaExIntegral : ℝ :=
  ∫ t in (25 / 128 : ℝ)..(19 / 96 : ℝ),
    buchstabf cBuchstab ((57 / 64 - (5 / 2) * t) / t) / t ^ 2

/-- Track 2 4-prime kernel `min(D₄^well(θ₃), K_sw * ω)` restricted to `t₄ ≤ 25/128`. -/
noncomputable def track2Kernel4 (K_sw t1 t2 t3 t4 : ℝ) : ℝ :=
  let sw := K_sw * buchstabW ((1 - (t1 + t2 + t3 + t4)) / t2)
  let th := lichtmanTheta3 t4 t3 t2
  if t4 ≤ 25 / 128 ∧ 2 * t4 < th ∧ t4 + 2 * t3 < th ∧ t4 + t3 + 2 * t2 < th ∧ t4 + t3 + t2 + 2 * t1 < th then
    min (twoENegGamma * buchstabF cBuchstab ((th - (t1 + t2 + t3 + t4)) / t2)) sw
  else sw

/-- Track 2 continuous integrals `wuTermIntegralTrack2` for `(k1, k2, σ)` using `lichtmanThetaDir`, `lichtmanTheta3`, and `max(..., 249/448)`. -/
noncomputable def wuTermIntegralTrack2 (k1 k2 σ : ℚ) (_G_sw K_sw : ℝ) : Fin 15 → ℝ
  | ⟨0, _⟩ => wuTermIntegralTrack1 k1 k2 σ K_sw 0
  | ⟨1, _⟩ => wuTermIntegralTrack1 k1 k2 σ K_sw 1
  | ⟨2, _⟩ => (twoENegGamma / (k1 : ℝ)) *
      ∫ t in (k1 : ℝ)..(25 / 128), buchstabF cBuchstab ((max (lichtmanThetaDir t (k1 : ℝ)) (249 / 448) - t) / (k1 : ℝ)) / t
  | ⟨3, _⟩ => (twoENegGamma / (k1 : ℝ)) *
      ∫ t in (25 / 128 : ℝ)..(1 / 4), buchstabF cBuchstab ((max (lichtmanThetaDir t (k1 : ℝ)) (249 / 448) - t) / (k1 : ℝ)) / t
  | ⟨4, _⟩ => wuTermIntegralTrack1 k1 k2 σ K_sw 4
  | ⟨5, _⟩ => wuTermIntegralTrack1 k1 k2 σ K_sw 5
  | ⟨6, _⟩ => (twoENegGamma / (k1 : ℝ)) *
      ∫ t in (25 / 128 : ℝ)..(σ : ℝ), buchstabF cBuchstab ((max (lichtmanThetaDir t (k1 : ℝ)) (249 / 448) - t) / (k1 : ℝ)) / t
  | ⟨7, _⟩ => (twoENegGamma / (k1 : ℝ)) *
      ∫ t1 in (k1 : ℝ)..(k2 : ℝ), ∫ t2 in t1..(k2 : ℝ),
        let th := max (max (lichtmanThetaDir (t1 + t2) (k1 : ℝ))
          (if t2 ≤ 107 / 480 ∧ t2 + 2 * t1 ≤ lichtmanThetaDir t2 (k1 : ℝ) then lichtmanThetaDir t2 (k1 : ℝ) else 1 / 2))
          (if t2 < 1 / 3 ∧ t2 + 2 * t1 ≤ 249 / 448 then (249 / 448 : ℝ) else 1 / 2)
        buchstabf cBuchstab ((th - t1 - t2) / (k1 : ℝ)) / (t1 * t2)
  | ⟨8, _⟩ => (twoENegGamma / (k1 : ℝ)) *
      ∫ t1 in (k1 : ℝ)..(k2 : ℝ), ∫ t2 in (k2 : ℝ)..(25 / 128),
        let th := max (max (lichtmanThetaDir (t1 + t2) (k1 : ℝ))
          (if t2 ≤ 107 / 480 ∧ t2 + 2 * t1 ≤ lichtmanThetaDir t2 (k1 : ℝ) then lichtmanThetaDir t2 (k1 : ℝ) else 1 / 2))
          (if t2 < 1 / 3 ∧ t2 + 2 * t1 ≤ 249 / 448 then (249 / 448 : ℝ) else 1 / 2)
        buchstabf cBuchstab ((th - t1 - t2) / (k1 : ℝ)) / (t1 * t2)
  | ⟨9, _⟩ => (twoENegGamma / (k1 : ℝ)) *
      ∫ t1 in (k1 : ℝ)..(k2 : ℝ), ∫ t2 in (25 / 128 : ℝ)..(σ : ℝ),
        let th := max (max (lichtmanThetaDir (t1 + t2) (k1 : ℝ))
          (if t2 ≤ 107 / 480 ∧ t2 + 2 * t1 ≤ lichtmanThetaDir t2 (k1 : ℝ) then lichtmanThetaDir t2 (k1 : ℝ) else 1 / 2))
          (if t2 < 1 / 3 ∧ t2 + 2 * t1 ≤ 249 / 448 then (249 / 448 : ℝ) else 1 / 2)
        buchstabf cBuchstab ((th - t1 - t2) / (k1 : ℝ)) / (t1 * t2)
  | ⟨10, _⟩ => K_sw * threePrimeU (σ : ℝ) (1 / 3) (fun t1 => t1)
  | ⟨11, _⟩ => K_sw * threePrimeU (k1 : ℝ) (1 / 3) (fun _ => 1 / 3)
  | ⟨12, _⟩ => K_sw * threePrimeU (k2 : ℝ) (σ : ℝ) (fun _ => (σ : ℝ))
  | ⟨13, _⟩ =>
      ∫ t1 in (k1 : ℝ)..(k2 : ℝ), ∫ t2 in t1..(k2 : ℝ),
        ∫ t3 in t2..(k2 : ℝ), ∫ t4 in t3..(k2 : ℝ),
          track2Kernel4 K_sw t1 t2 t3 t4 / (t1 * t2 ^ 2 * t3 * t4)
  | ⟨14, _⟩ =>
      ∫ t1 in (k1 : ℝ)..(k2 : ℝ), ∫ t2 in t1..(k2 : ℝ),
        ∫ t3 in t2..(k2 : ℝ), ∫ t4 in (k2 : ℝ)..(σ : ℝ),
          track2Kernel4 K_sw t1 t2 t3 t4 / (t1 * t2 ^ 2 * t3 * t4)

end ContinuousIntegrals

end

end OnePlusA
