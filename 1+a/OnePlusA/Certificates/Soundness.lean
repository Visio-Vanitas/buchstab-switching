import OnePlusA.Certificates.Data
import OnePlusA.External.Premises
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Soundness of `WuPairCert` and `D1aTargetCert` (`expPoly12` -> `Real.exp` / `Real.log`)

Complete proofs discharging all Wu-admissibility, 15-term sum, `Real.log`, and `Real.exp`
inequalities inside Lean 4.
-/

namespace OnePlusA

theorem expPoly12_le_exp {x : ℚ} (hx : 0 ≤ x) :
    (expPoly12 x : ℝ) ≤ Real.exp (x : ℝ) := by
  have hxR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have h := Real.sum_le_exp_of_nonneg hxR 13
  unfold expPoly12
  push_cast
  exact h

theorem log_le_of_le_expPoly12 {u L : ℚ} (hu : 0 < u) (hL : 0 ≤ L) (hle : u ≤ expPoly12 L) :
    Real.log (u : ℝ) ≤ (L : ℝ) := by
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  rw [Real.log_le_iff_le_exp huR]
  exact le_trans (by exact_mod_cast hle) (expPoly12_le_exp hL)

theorem one_add_exp_neg_le_of_expPoly12 {x astar_hi : ℚ} (hx : 0 ≤ x) (ha : 1 < astar_hi)
    (hle : 1 / (astar_hi - 1) ≤ expPoly12 x) :
    1 + Real.exp (-(x : ℝ)) ≤ (astar_hi : ℝ) := by
  have haR : (0 : ℝ) < (astar_hi : ℝ) - 1 := by exact_mod_cast (sub_pos.mpr ha)
  have hrexp : ((1 / (astar_hi - 1) : ℚ) : ℝ) ≤ Real.exp (x : ℝ) :=
    le_trans (by exact_mod_cast hle) (expPoly12_le_exp hx)
  push_cast at hrexp
  rw [one_div, inv_le_comm₀ haR (Real.exp_pos _), ← Real.exp_neg] at hrexp
  linarith

theorem WuPairCert.valid_sound {c : WuPairCert} (h : c.valid = true) :
    External.WuAdmissible c.k1 c.k2 ∧
    (4 : ℚ) * c.d12_lb ≤ c.four_d12_lb ∧
    c.four_d12_lb ≤ ∑ i : Fin 15, (wuSign i : ℚ) * c.term i := by
  simp only [WuPairCert.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk1d, hk2d⟩, hden⟩, hw1⟩, hw2⟩, hw3⟩, hw4⟩, hw5⟩, hw6⟩, hw7⟩, h4⟩, hsum⟩
  have hk1dQ : (0 : ℚ) < c.k1_den := by exact_mod_cast hk1d
  have hk2dQ : (0 : ℚ) < c.k2_den := by exact_mod_cast hk2d
  have hdenQ : (0 : ℚ) < c.den := by exact_mod_cast hden
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have hq : (c.k1_den : ℚ) ≤ 18 * (c.k1_num : ℚ) := by exact_mod_cast hw1
    unfold WuPairCert.k1
    rw [div_le_div_iff₀ (by norm_num) hk1dQ]
    linarith
  · have hq : (c.k1_num : ℚ) * c.k2_den < c.k2_num * c.k1_den := by exact_mod_cast hw2
    unfold WuPairCert.k1 WuPairCert.k2
    exact (div_lt_div_iff₀ hk1dQ hk2dQ).mpr hq
  · have hq : 6 * (c.k1_num : ℚ) * c.k2_den + 2 * (c.k2_num : ℚ) * c.k1_den <
        (c.k1_den : ℚ) * c.k2_den := by exact_mod_cast hw3
    unfold WuPairCert.k1 WuPairCert.k2
    rw [← sub_pos]; field_simp [hk1dQ.ne', hk2dQ.ne']; linarith
  · have hq : 18 * (c.k1_num : ℚ) * c.k2_den <
        (c.k1_den : ℚ) * c.k2_den + 6 * (c.k2_num : ℚ) * c.k1_den := by exact_mod_cast hw4
    unfold WuPairCert.k1 WuPairCert.k2
    rw [← sub_pos]; field_simp [hk1dQ.ne', hk2dQ.ne']; linarith
  · have hq : 128 * (c.k2_num : ℚ) < 25 * c.k2_den := by exact_mod_cast hw5
    unfold WuPairCert.k2
    rw [div_lt_div_iff₀ hk2dQ (by norm_num)]
    linarith
  · have hq : 25 * (c.k1_den : ℚ) + 384 * (c.k1_num : ℚ) < 64 * c.k1_den := by exact_mod_cast hw6
    unfold WuPairCert.k1
    rw [← sub_pos]; field_simp [hk1dQ.ne']; linarith
  · have hq : (c.k1_den : ℚ) < 18 * c.k1_num := by exact_mod_cast hw7
    unfold WuPairCert.k1
    have hlt : (1 : ℚ) / 18 < (c.k1_num : ℚ) / c.k1_den := by
      rw [div_lt_div_iff₀ (by norm_num) hk1dQ]; linarith
    linarith
  · unfold WuPairCert.d12_lb WuPairCert.four_d12_lb
    have h4q : (4 : ℚ) * (c.d12_num : ℚ) ≤ (c.four_d12_num : ℚ) := by exact_mod_cast h4
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right h4q hdenQ.le
  · unfold WuPairCert.four_d12_lb WuPairCert.term
    have hsumQ : (c.four_d12_num : ℚ) ≤ ∑ i : Fin 15, (wuSign i : ℚ) * (c.terms_num i : ℚ) := by
      exact_mod_cast hsum
    calc (c.four_d12_num : ℚ) / (c.den : ℚ)
        ≤ (∑ i : Fin 15, (wuSign i : ℚ) * (c.terms_num i : ℚ)) / (c.den : ℚ) :=
          div_le_div_of_nonneg_right hsumQ hdenQ.le
      _ = ∑ i : Fin 15, (wuSign i : ℚ) * ((c.terms_num i : ℚ) / (c.den : ℚ)) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring

theorem Wu3Cert.valid_sound {c : Wu3Cert} (h : c.valid = true) :
    Wu3Admissible c.k1 c.k2 c.sig ∧
    (4 : ℚ) * c.d12_lb ≤ c.four_d12_lb ∧
    c.four_d12_lb ≤ ∑ i : Fin 15, (wuSign i : ℚ) * c.term i := by
  simp only [Wu3Cert.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk1d, hk2d⟩, hsd⟩, hden⟩, hw1⟩, hw2⟩, hw3⟩, hw4⟩, hw5⟩, hw6⟩, hw7⟩, h4⟩, hsum⟩
  have hk1dQ : (0 : ℚ) < c.k1_den := by exact_mod_cast hk1d
  have hk2dQ : (0 : ℚ) < c.k2_den := by exact_mod_cast hk2d
  have hsdQ : (0 : ℚ) < c.sig_den := by exact_mod_cast hsd
  have hdenQ : (0 : ℚ) < c.den := by exact_mod_cast hden
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have hq : (c.k1_den : ℚ) ≤ 18 * (c.k1_num : ℚ) := by exact_mod_cast hw1
    unfold Wu3Cert.k1
    rw [div_le_div_iff₀ (by norm_num) hk1dQ]; linarith
  · have hq : 6 * (c.k1_num : ℚ) ≤ (c.k1_den : ℚ) := by exact_mod_cast hw2
    unfold Wu3Cert.k1
    rw [div_le_div_iff₀ hk1dQ (by norm_num)]; linarith
  · have hq : (c.k1_num : ℚ) * c.k2_den < c.k2_num * c.k1_den := by exact_mod_cast hw3
    unfold Wu3Cert.k1 Wu3Cert.k2
    exact (div_lt_div_iff₀ hk1dQ hk2dQ).mpr hq
  · have hq : 128 * (c.k2_num : ℚ) < 25 * c.k2_den := by exact_mod_cast hw4
    unfold Wu3Cert.k2
    rw [div_lt_div_iff₀ hk2dQ (by norm_num)]; linarith
  · have hq : 25 * (c.sig_den : ℚ) < 128 * (c.sig_num : ℚ) := by exact_mod_cast hw5
    unfold Wu3Cert.sig
    rw [div_lt_div_iff₀ (by norm_num) hsdQ]; linarith
  · have hq : 3 * (c.sig_num : ℚ) < (c.sig_den : ℚ) := by exact_mod_cast hw6
    unfold Wu3Cert.sig
    rw [div_lt_div_iff₀ hsdQ (by norm_num)]; linarith
  · have hq : (c.k2_den : ℚ) * c.sig_den ≤ 3 * ((c.k2_num : ℚ) * c.sig_den + (c.sig_num : ℚ) * c.k2_den) := by
      exact_mod_cast hw7
    unfold Wu3Cert.k2 Wu3Cert.sig
    rw [← sub_nonneg]; field_simp [hk2dQ.ne', hsdQ.ne']; linarith
  · unfold Wu3Cert.d12_lb Wu3Cert.four_d12_lb
    have h4q : (4 : ℚ) * (c.d12_num : ℚ) ≤ (c.four_d12_num : ℚ) := by exact_mod_cast h4
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right h4q hdenQ.le
  · unfold Wu3Cert.four_d12_lb Wu3Cert.term
    have hsumQ : (c.four_d12_num : ℚ) ≤ ∑ i : Fin 15, (wuSign i : ℚ) * (c.terms_num i : ℚ) := by
      exact_mod_cast hsum
    calc (c.four_d12_num : ℚ) / (c.den : ℚ)
        ≤ (∑ i : Fin 15, (wuSign i : ℚ) * (c.terms_num i : ℚ)) / (c.den : ℚ) :=
          div_le_div_of_nonneg_right hsumQ hdenQ.le
      _ = ∑ i : Fin 15, (wuSign i : ℚ) * ((c.terms_num i : ℚ) / (c.den : ℚ)) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring

theorem targetB_K1_1717_valid : targetB_K1_1717.valid := by
  dsimp [D1aTargetCert.valid, D1aTargetCert.tau, targetB_K1_1717, expPoly12]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  repeat' constructor
  all_goals norm_num

theorem targetB_KRaw_1718_valid : targetB_KRaw_1718.valid := by
  dsimp [D1aTargetCert.valid, D1aTargetCert.tau, targetB_KRaw_1718, expPoly12]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  repeat' constructor
  all_goals norm_num

theorem targetB_K8_1754_valid : targetB_K8_1754.valid := by
  dsimp [D1aTargetCert.valid, D1aTargetCert.tau, targetB_K8_1754, expPoly12]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  repeat' constructor
  all_goals norm_num

theorem targetA_K1_1719_valid : targetA_K1_1719.valid := by
  dsimp [D1aTargetCert.valid, D1aTargetCert.tau, targetA_K1_1719, expPoly12]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  repeat' constructor
  all_goals norm_num

theorem D1aTargetCert.sound_margin {t : D1aTargetCert} (hv : t.valid) :
    (t.margin : ℝ) <
      (t.d12 : ℝ) - ((t.k_hi : ℝ) + 9 * (t.eps : ℝ)) * Real.log ((1 - (t.tau : ℝ)) / (t.tau : ℝ)) := by
  rcases hv with ⟨hk_pos, _, _, heps_pos, _, _, hτ1, hτ2, hL0, hlog, _, hm, _, _, _⟩
  have hu_pos : (0 : ℚ) < (1 - t.tau) / t.tau :=
    div_pos (by linarith) (by linarith)
  have hlog_le : Real.log (((1 - t.tau) / t.tau : ℚ) : ℝ) ≤ (t.log_hi : ℝ) :=
    log_le_of_le_expPoly12 hu_pos hL0 hlog
  push_cast at hlog_le
  have hk_nonneg : 0 ≤ (t.k_hi : ℝ) + 9 * (t.eps : ℝ) := by
    have hkR : (0 : ℝ) < (t.k_hi : ℝ) := by exact_mod_cast hk_pos
    have heR : (0 : ℝ) < (t.eps : ℝ) := by exact_mod_cast heps_pos
    linarith
  have hmR : (t.margin : ℝ) + ((t.k_hi : ℝ) + 9 * (t.eps : ℝ)) * (t.log_hi : ℝ) < (t.d12 : ℝ) := by
    exact_mod_cast hm
  have hmul : ((t.k_hi : ℝ) + 9 * (t.eps : ℝ)) * Real.log ((1 - (t.tau : ℝ)) / (t.tau : ℝ)) ≤
      ((t.k_hi : ℝ) + 9 * (t.eps : ℝ)) * (t.log_hi : ℝ) :=
    mul_le_mul_of_nonneg_left hlog_le hk_nonneg
  linarith

theorem D1aTargetCert.sound_astar {t : D1aTargetCert} (hv : t.valid) :
    1 + Real.exp (-((t.d12 : ℝ) / (t.k_hi : ℝ))) ≤ (t.astar_hi : ℝ) := by
  rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hx0, has, ha_poly⟩
  have h := one_add_exp_neg_le_of_expPoly12 hx0 has ha_poly
  push_cast at h
  exact h

end OnePlusA
