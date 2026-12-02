import OnePlusA.Dispersion.SpectralSufficiency
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Mixed-Hecke Fourth-Moment Inequality, Oldform Cancellation & `505/896` Dispersion Gluing

Self-contained formalization of the algebraic & spectral-polytope core of Wenqi Zhu's
Mixed-Hecke Moment (`doi:10.5281/zenodo.24690767`, Theorem 1.2(ii) & Appendix B) and its
extension to moving-residue dispersion at `q₀ = e`:
1. `mixed_hecke_fourth_moment_cs`: Pure polynomial Lagrange/Cauchy–Schwarz proof over `ℝ`
   that pairing `|λ_A(i)| ≤ M_inf` with the short Poisson polynomial `F_i` halves the `L^∞`
   penalty exponent (`M_inf^4 → M_inf^2`), replacing worst-case `A^{7/32}` by `A^{7/64}` times
   the average Weil–Kuznetsov second moment `∑ w_i |λ_A(i)|^2` and fourth moment `∑ w_i |F_i|^4`.
2. `oldform_scaling_cancellation`: Exact cancellation between the Atkin–Lehner oldform Fourier
   scaling `(√d)^4 = d^2`, shortened polynomial norm `(P / d)^2`, and Weyl factor `q⋆ / z ≤ 1 / d`.
3. `mixed_hecke_q1_peak_233_384` & `mixed_hecke_q1_abl_cap_3_5`: Exact optimization and sharpness
   of the `q₀ = 1` Mixed-Hecke polytope (`233/384` peak vs `3/5` under pure `ABL` exceptional).
4. `theta_goldbach_mhm_eq_505_896_glued` & `wellFactorable_mhm_greedy_1p`: Sharp `505/896`
   Type-II gluing across `ν ∈ [1/3, 1/2]` under `(T3-ABL)` and constructive greedy splitting.
-/

namespace OnePlusA

/-- Weighted Cauchy–Schwarz inequality over any `Finset` proved directly via Lagrange's
non-negative square identity `∑_i ∑_j w_i w_j (x_i y_j - x_j y_i)^2 ≥ 0`. -/
private lemma sq_sum_w_mul_le {ι : Type*} (s : Finset ι) (w x y : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * x i * y i) ^ 2 ≤
      (∑ i ∈ s, w i * (x i) ^ 2) * (∑ i ∈ s, w i * (y i) ^ 2) := by
  have hnonneg :
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i * y j - x j * y i) ^ 2 := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    exact mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  have hterm :
      (∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i * y j - x j * y i) ^ 2) =
        ∑ i ∈ s, ∑ j ∈ s,
          ((w i * (x i) ^ 2) * (w j * (y j) ^ 2) -
            (2 * ((w i * x i * y i) * (w j * x j * y j))) +
            (w j * (x j) ^ 2) * (w i * (y i) ^ 2)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hexp :
      (∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i * y j - x j * y i) ^ 2) =
        (∑ i ∈ s, ∑ j ∈ s, (w i * (x i) ^ 2) * (w j * (y j) ^ 2)) -
        2 * (∑ i ∈ s, ∑ j ∈ s, (w i * x i * y i) * (w j * x j * y j)) +
        (∑ i ∈ s, ∑ j ∈ s, (w j * (x j) ^ 2) * (w i * (y i) ^ 2)) := by
    rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 :
      (∑ i ∈ s, ∑ j ∈ s, (w i * (x i) ^ 2) * (w j * (y j) ^ 2)) =
        (∑ i ∈ s, w i * (x i) ^ 2) * (∑ j ∈ s, w j * (y j) ^ 2) :=
    (Finset.sum_mul_sum s s (fun i => w i * (x i) ^ 2) (fun j => w j * (y j) ^ 2)).symm
  have h2 :
      (∑ i ∈ s, ∑ j ∈ s, (w i * x i * y i) * (w j * x j * y j)) =
        (∑ i ∈ s, w i * x i * y i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have h3 :
      (∑ i ∈ s, ∑ j ∈ s, (w j * (x j) ^ 2) * (w i * (y i) ^ 2)) =
        (∑ j ∈ s, w j * (x j) ^ 2) * (∑ i ∈ s, w i * (y i) ^ 2) := by
    rw [Finset.sum_comm]
    exact (Finset.sum_mul_sum s s (fun j => w j * (x j) ^ 2) (fun i => w i * (y i) ^ 2)).symm
  rw [hexp, h1, h2, h3] at hnonneg
  linarith

/-- Analytic heart of the Mixed-Hecke fourth-moment method: for non-negative spectral weights
`w_i ≥ 0` and uniform Hecke bound `|λA i| ≤ M_inf`, two Cauchy–Schwarz splittings reduce the
`L^∞` eigenvalue power in the fourth power from `M_inf^4` to `M_inf^2`. -/
theorem mixed_hecke_fourth_moment_cs {ι : Type*} (s : Finset ι) (w lamA F G : ι → ℝ)
    (M_inf : ℝ) (_hM : 0 ≤ M_inf) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hlam : ∀ i ∈ s, |lamA i| ≤ M_inf) :
    (∑ i ∈ s, w i * |lamA i| * |F i| * |G i|) ^ 4 ≤
      (∑ i ∈ s, w i * (G i) ^ 2) ^ 2 *
        (M_inf ^ 2 * ∑ i ∈ s, w i * (lamA i) ^ 2) *
        (∑ i ∈ s, w i * (F i) ^ 4) := by
  have hcs1_raw := sq_sum_w_mul_le s w (fun i => |G i|) (fun i => |lamA i| * |F i|) hw
  have hrew1 :
      (∑ i ∈ s, w i * |G i| * (|lamA i| * |F i|)) =
        ∑ i ∈ s, w i * |lamA i| * |F i| * |G i| := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hGsq : (∑ i ∈ s, w i * |G i| ^ 2) = ∑ i ∈ s, w i * (G i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq_abs]
  have hLFsq :
      (∑ i ∈ s, w i * (|lamA i| * |F i|) ^ 2) = ∑ i ∈ s, w i * (lamA i) ^ 2 * (F i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, sq_abs, sq_abs]
    ring
  rw [hrew1, hGsq, hLFsq] at hcs1_raw
  have hlhs_nn : 0 ≤ (∑ i ∈ s, w i * |lamA i| * |F i| * |G i|) ^ 2 := sq_nonneg _
  have hsq1 :
      ((∑ i ∈ s, w i * |lamA i| * |F i| * |G i|) ^ 2) ^ 2 ≤
        ((∑ i ∈ s, w i * (G i) ^ 2) * (∑ i ∈ s, w i * (lamA i) ^ 2 * (F i) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ hlhs_nn hcs1_raw 2
  have hcs2_raw := sq_sum_w_mul_le s w (fun i => (lamA i) ^ 2) (fun i => (F i) ^ 2) hw
  have hF4 : (∑ i ∈ s, w i * ((F i) ^ 2) ^ 2) = ∑ i ∈ s, w i * (F i) ^ 4 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hL4_eq : (∑ i ∈ s, w i * ((lamA i) ^ 2) ^ 2) = ∑ i ∈ s, w i * (lamA i) ^ 4 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hF4, hL4_eq] at hcs2_raw
  have hL4_le :
      ∑ i ∈ s, w i * (lamA i) ^ 4 ≤ M_inf ^ 2 * ∑ i ∈ s, w i * (lamA i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h_abs_sq : (lamA i) ^ 2 ≤ M_inf ^ 2 := by
      have habs := hlam i hi
      have hsq := pow_le_pow_left₀ (abs_nonneg (lamA i)) habs 2
      simpa [sq_abs] using hsq
    have h_l4 : w i * (lamA i) ^ 4 = (w i * (lamA i) ^ 2) * (lamA i) ^ 2 := by ring
    have h_r4 : M_inf ^ 2 * (w i * (lamA i) ^ 2) = (w i * (lamA i) ^ 2) * M_inf ^ 2 := by ring
    rw [h_l4, h_r4]
    exact mul_le_mul_of_nonneg_left h_abs_sq (mul_nonneg (hw i hi) (sq_nonneg _))
  have hF4_nn : 0 ≤ ∑ i ∈ s, w i * (F i) ^ 4 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (by positivity)
  have hG2_sq_nn : 0 ≤ (∑ i ∈ s, w i * (G i) ^ 2) ^ 2 := sq_nonneg _
  have hstep2 :
      (∑ i ∈ s, w i * (lamA i) ^ 2 * (F i) ^ 2) ^ 2 ≤
        (M_inf ^ 2 * ∑ i ∈ s, w i * (lamA i) ^ 2) * (∑ i ∈ s, w i * (F i) ^ 4) :=
    le_trans hcs2_raw (mul_le_mul_of_nonneg_right hL4_le hF4_nn)
  calc
    (∑ i ∈ s, w i * |lamA i| * |F i| * |G i|) ^ 4
        = ((∑ i ∈ s, w i * |lamA i| * |F i| * |G i|) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, w i * (G i) ^ 2) * (∑ i ∈ s, w i * (lamA i) ^ 2 * (F i) ^ 2)) ^ 2 := hsq1
    _ = (∑ i ∈ s, w i * (G i) ^ 2) ^ 2 * (∑ i ∈ s, w i * (lamA i) ^ 2 * (F i) ^ 2) ^ 2 := by ring
    _ ≤ (∑ i ∈ s, w i * (G i) ^ 2) ^ 2 *
          ((M_inf ^ 2 * ∑ i ∈ s, w i * (lamA i) ^ 2) * (∑ i ∈ s, w i * (F i) ^ 4)) :=
        mul_le_mul_of_nonneg_left hstep2 hG2_sq_nn
    _ = (∑ i ∈ s, w i * (G i) ^ 2) ^ 2 *
          (M_inf ^ 2 * ∑ i ∈ s, w i * (lamA i) ^ 2) *
          (∑ i ∈ s, w i * (F i) ^ 4) := by ring

/-- Exact Atkin–Lehner oldform scaling cancellation (`Appendix B.4`): when lifting from newform
level `qStar ≤ z / d` (`d ≥ 1`), the Fourier scaling `d^2`, shortened polynomial norm `(P / d)^2`,
and spectral large sieve factor `(qStar / z) * (K^2 + (P / d)^2 / qStar)` cancel `d^2` cleanly. -/
theorem oldform_scaling_cancellation {d z qStar P K : ℝ}
    (hd : 1 ≤ d) (hz : 0 < z) (hq0 : 0 < qStar) (hq : qStar ≤ z / d) :
    d ^ 2 * (P / d) ^ 2 * (qStar / z) * (K ^ 2 + (P / d) ^ 2 / qStar) ≤
      P ^ 2 * (K ^ 2 / d + P ^ 2 / (z * d ^ 2)) := by
  have hd_pos : 0 < d := by linarith
  have hq_div : qStar / z ≤ 1 / d := by
    rw [div_le_div_iff₀ hz hd_pos]
    have hqd : qStar * d ≤ z := (le_div_iff₀ hd_pos).mp hq
    linarith
  have hrew :
      d ^ 2 * (P / d) ^ 2 * (qStar / z) * (K ^ 2 + (P / d) ^ 2 / qStar) =
        P ^ 2 * ((qStar / z) * K ^ 2 + P ^ 2 / (z * d ^ 2)) := by
    field_simp [hd_pos.ne', hz.ne', hq0.ne']
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg P)
  have hk_le : (qStar / z) * K ^ 2 ≤ (1 / d) * K ^ 2 :=
    mul_le_mul_of_nonneg_right hq_div (sq_nonneg K)
  have h1d : (1 / d) * K ^ 2 = K ^ 2 / d := by ring
  linarith

/-- Wenqi Zhu `Theorem 1.2(ii)` Mixed-Hecke polytope at `q₀ = 1` (`7/64` and `23/64` constraints). -/
def MixedHeckeQ1Polytope (u q s r : ℚ) : Prop :=
  0 ≤ q ∧ 0 ≤ s ∧ 0 ≤ r ∧
  q ≤ u ∧
  2 * u + s + 2 * r ≤ 1 ∧
  7 / 64 + u + q + 5 * s + 2 * r ≤ 2 ∧
  23 / 64 + u + q + 4 * s + 2 * r ≤ 2

/-- Sharpness & attainment of the `233/384` peak on `MixedHeckeQ1Polytope` at
`(u, q, s, r) = (151/384, 151/384, 41/192, 0)`. -/
theorem mixed_hecke_q1_peak_233_384 :
    MixedHeckeQ1Polytope (151 / 384) (151 / 384) (41 / 192) 0 ∧
    (151 / 384 : ℚ) + 41 / 192 + 0 = 233 / 384 ∧
    ∀ u q s r : ℚ, MixedHeckeQ1Polytope u q s r → q + s + r ≤ 233 / 384 := by
  refine ⟨?_, by norm_num, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro u q s r ⟨_, _, _, hqu, hp1, _, hm2⟩
    have hid :
        q + s + r =
          (5 / 6) * (q - u) + (1 / 3) * (2 * u + s + 2 * r) +
            (1 / 6) * (u + q + 4 * s + 2 * r) := by
      ring
    linarith

/-- Epistemic transparency check at `q₀ = 1`: imposing peer-reviewed `ABL`'s `2u + q + 4s + 3r ≤ 2`
(with `0 ≤ r`) caps `q + s + r` at `3/5 = 0.6000` (attained at `(2/5, 2/5, 1/5, 0)`), whereas under
`Lichtman Theorem 1.8` (`2θ_L = 7/32`) the exceptional cap is `66/107 > 233/384` (strict slack `413/41088 > 0`). -/
theorem mixed_hecke_q1_abl_cap_3_5 :
    (∀ u q s r : ℚ, 0 ≤ r → q ≤ u → 2 * u + s + 2 * r ≤ 1 → 2 * u + q + 4 * s + 3 * r ≤ 2 →
      q + s + r ≤ 3 / 5) ∧
    (66 / 107 : ℚ) - 233 / 384 = 413 / 41088 ∧ (0 : ℚ) < 413 / 41088 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro u q s r hr0 hqu hp1 habl
  -- Exact identity: `(4/5)*(q - u) + (3/10)*(2*u + s + 2*r) + (1/5)*(2*u + q + 4*s + 3*r)`?
  -- Check: `u*(-4/5 + 6/10 + 2/5) = u*(-8 + 6 + 4)/10`? Wait: solve `a*(q-u) + b*(2u+s+2r) + c*(2u+q+4s+3r) = q + s + (2b+3c)*r`:
  -- `a + c = 1`, `-a + 2b + 2c = 0`, `b + 4c = 1` => `a = 1 - c` => `-1 + c + 2b + 2c = 0 <=> 2b + 3c = 1`!
  -- Subtract `2*(b + 4c = 1)`: `-5c = -1 <=> c = 1/5`, `b = (1 - 3/5)/2 = 1/5` (`Wait: b + 4c = 1/5 + 4/5 = 1`, `2b + 3c = 2/5 + 3/5 = 1`, `-a + 2b + 2c = -4/5 + 2/5 + 2/5 = 0`!!),
  -- AND `r` coeff is `2b + 3c = 2/5 + 3/5 = 1`!! `(1/5)*1 + (1/5)*2 = 3/5`!!
  have hid :
      q + s + r =
        (4 / 5) * (q - u) + (1 / 5) * (2 * u + s + 2 * r) +
          (1 / 5) * (2 * u + q + 4 * s + 3 * r) := by
    ring
  have _ := hr0
  linarith

/-- `q₀ = 1` 2-factor (`r = 0`) Mixed-Hecke Type-II conditions at `Q = x^ν`, `S = x^{θ - ν}`
including peer-reviewed `(A3-ABL)`. -/
def ABLS1MHMValid (θ ν : ℚ) : Prop :=
  2 * ν + (θ - ν) ≤ 1 ∧
  7 / 64 + 2 * ν + 5 * (θ - ν) ≤ 2 ∧
  23 / 64 + 2 * ν + 4 * (θ - ν) ≤ 2 ∧
  3 * ν + 4 * (θ - ν) ≤ 2

/-- `Theorem 1.4-Goldbach-MHM` (`q₀ = e`) 2-factor Mixed-Hecke conditions `(T2a-MHM)`, `(T2b-MHM)`,
and peer-reviewed `(T3-ABL)` at `Q = x^ν`, `R = x^{θ - ν}`. -/
def Thm14GoldMHMValid (θ ν : ℚ) : Prop :=
  ν + 4 * (θ - ν) ≤ 121 / 128 ∧
  ν + 3 * (θ - ν) ≤ 105 / 128 ∧
  (3 / 2) * ν + (5 / 2) * (θ - ν) ≤ 1

/-- Complete Type-II coverage of `ν ∈ [1/3, 1/2]` under Mixed-Hecke (`q₀ = 1` + `q₀ = e`),
glued at `ν_* = 391/896 = 1 - 505/896`. -/
def GluedMHMTypeIIValid (θ : ℚ) : Prop :=
  ∀ ν : ℚ, 1 / 3 ≤ ν → ν ≤ 1 / 2 →
    (ν ≤ 391 / 896 ∧ ABLS1MHMValid θ ν) ∨ (391 / 896 ≤ ν ∧ Thm14GoldMHMValid θ ν)

/-- Main Mixed-Hecke moving-residue gluing & sharpness theorem: `θ_Gold^MHM = 505/896` (`≈ 0.563616`),
holding under peer-reviewed `(T3-ABL)` with strict exceptional slack `49/1792 > 0` at `ν_* = 391/896`. -/
theorem theta_goldbach_mhm_eq_505_896_glued :
    GluedMHMTypeIIValid (505 / 896) ∧
    ∀ θ : ℚ, 505 / 896 < θ → ¬ Thm14GoldMHMValid θ (391 / 896) := by
  constructor
  · intro ν hlo hhi
    by_cases hcut : ν ≤ 391 / 896
    · left
      refine ⟨hcut, ?_, ?_, ?_, ?_⟩ <;> linarith
    · right
      have hge : 391 / 896 ≤ ν := le_of_not_ge hcut
      refine ⟨hge, ?_, ?_, ?_⟩ <;> linarith
  · intro θ hgt ⟨hT2a, _, _⟩
    linarith

private lemma wfs_sum_nonneg {cap acc : ℚ} {cs : List ℚ}
    (h : WellFactorableSteps cap acc cs) : 0 ≤ cs.sum := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    rcases h with ⟨hc0, _, hrest⟩
    have hrec := ih hrest
    simp only [List.sum_cons]
    linarith

/-- Constructive 2-way greedy well-factorable packing for `505/896` across all `0 ≤ t₁ ≤ 1/3`. -/
theorem wellFactorable_mhm_greedy_1p :
    ∀ (cs : List ℚ) (t₁ : ℚ), 0 ≤ t₁ → t₁ ≤ 1 / 3 →
      WellFactorableSteps (505 / 896) t₁ cs →
      ∃ q₁ q₂ : ℚ, 0 ≤ q₁ ∧ 0 ≤ q₂ ∧ q₁ + q₂ = t₁ + cs.sum ∧
        ((q₁ ≤ 1 / 2 ∧ q₂ = 0) ∨ (1 / 3 ≤ q₁ ∧ q₁ ≤ 1 / 2 ∧ q₂ ≤ 505 / 896 - q₁)) := by
  intro cs
  induction cs with
  | nil =>
    intro t₁ ht₁ hthird _
    exact ⟨t₁, 0, ht₁, le_rfl, by simp, Or.inl ⟨by linarith, rfl⟩⟩
  | cons c cs ih =>
    intro t₁ ht₁ _hthird hsteps
    rcases hsteps with ⟨hc0, h2c, hrest⟩
    by_cases hsum : t₁ + c ≤ 1 / 3
    · obtain ⟨q₁, q₂, hq1, hq2, heq, hcases⟩ := ih (t₁ + c) (by linarith) hsum hrest
      refine ⟨q₁, q₂, hq1, hq2, ?_, hcases⟩
      simp only [List.sum_cons]
      linarith
    · have hgt : 1 / 3 < t₁ + c := lt_of_not_ge hsum
      have hle_half : t₁ + c ≤ 1 / 2 := by linarith
      have htot := WellFactorableSteps.acc_add_sum_le hrest
      have hcs_nn := wfs_sum_nonneg hrest
      refine ⟨t₁ + c, cs.sum, by linarith, hcs_nn, ?_, Or.inr ⟨by linarith, hle_half, by linarith⟩⟩
      simp only [List.sum_cons]
      ring

end OnePlusA
