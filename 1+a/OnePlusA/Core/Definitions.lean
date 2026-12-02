import OnePlusA.Core.Defs
import OnePlusA.Core.MultiplicativeOmega
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Core Goldbach / Chen Set-Counting & Main-Scale Lemmas
-/

namespace OnePlusA

open scoped ArithmeticFunction.Omega

theorem omegaMult_eq_mathlib (m : ℕ) : Ω m = omegaMult m := by
  simp [ArithmeticFunction.cardFactors_apply, omegaMult]

theorem omega_eq_zero_iff {m : ℕ} (hm : 0 < m) : Ω m = 0 ↔ m = 1 := by
  rw [ArithmeticFunction.cardFactors_apply]
  constructor
  · intro h
    rw [← Nat.prod_primeFactorsList hm.ne']
    rw [List.length_eq_zero_iff] at h
    simp [h]
  · intro h
    subst h
    simp

theorem omega_eq_one_iff_prime {m : ℕ} (hm : 0 < m) : Ω m = 1 ↔ m.Prime := by
  rw [ArithmeticFunction.cardFactors_apply]
  constructor
  · intro h
    rw [List.length_eq_one_iff] at h
    rcases h with ⟨p, hp⟩
    have hmem : p ∈ m.primeFactorsList := by rw [hp]; exact List.mem_cons_self
    have hprime : p.Prime := Nat.prime_of_mem_primeFactorsList hmem
    have hprod : m = p := by
      rw [← Nat.prod_primeFactorsList hm.ne', hp]
      simp
    exact hprod ▸ hprime
  · intro h
    simp [Nat.primeFactorsList_prime h]

theorem omega_eq_two_iff_mul_primes {m : ℕ} (hm : 0 < m) :
    Ω m = 2 ↔ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ m = r * q := by
  rw [ArithmeticFunction.cardFactors_apply]
  constructor
  · intro h
    obtain ⟨a, b, hlist⟩ := List.length_eq_two.mp h
    have ha : a.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
    have hb : b.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
    have hprod : m = a * b := by
      rw [← Nat.prod_primeFactorsList hm.ne', hlist]
      simp
    rcases le_total a b with hab | hba
    · exact ⟨a, b, ha, hb, hab, hprod⟩
    · exact ⟨b, a, hb, ha, hba, by simpa [mul_comm] using hprod⟩
  · rintro ⟨r, q, hr, hq, _, rfl⟩
    have hperm := Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero
    rw [hperm.length_eq, Nat.primeFactorsList_prime hr, Nat.primeFactorsList_prime hq]
    simp

theorem le_goldbachSingularC {C2_twin : ℝ} (hC : 0 ≤ C2_twin) (N : ℕ) :
    C2_twin ≤ goldbachSingularC C2_twin N := by
  unfold goldbachSingularC
  have hprod_aux : ∀ s : Finset ℕ, (∀ p ∈ s, 2 < p) →
      (1 : ℝ) ≤ ∏ p ∈ s, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps]
      have hp2 : 2 < p := hs p (Finset.mem_insert_self p s)
      have hp_real : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      have hden : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      have hterm : (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
        rw [one_le_div hden]; linarith
      have hrest : (1 : ℝ) ≤ ∏ q ∈ s, (((q : ℝ) - 1) / ((q : ℝ) - 2)) :=
        ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
      exact one_le_mul_of_one_le_of_one_le hterm hrest
  have hprod := hprod_aux (N.primeFactors.filter (2 < ·)) (fun p hp => (Finset.mem_filter.mp hp).2)
  calc
    C2_twin = C2_twin * 1 := (mul_one C2_twin).symm
    _ ≤ C2_twin * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
      mul_le_mul_of_nonneg_left hprod hC

theorem chenMainScale_pos {C2_twin : ℝ} (hC : 0 < C2_twin) {N : ℕ} (hN : 4 ≤ N) :
    0 < chenMainScale C2_twin N := by
  unfold chenMainScale
  have h1 : 0 < goldbachSingularC C2_twin N := lt_of_lt_of_le hC (le_goldbachSingularC (le_of_lt hC) N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  exact div_pos (mul_pos h1 (by positivity)) (sq_pos_of_pos hlog)

theorem tendsto_log_sq_div_rpow_atTop {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x ^ δ) Filter.atTop (nhds 0) := by
  have h1 : (fun x : ℝ => Real.log x) =o[Filter.atTop] fun x : ℝ => x ^ (δ / 2) :=
    isLittleO_log_rpow_atTop (half_pos hδ)
  have h2 : (fun x : ℝ => (Real.log x) ^ 2) =o[Filter.atTop] fun x : ℝ => (x ^ (δ / 2)) ^ 2 := by
    simpa [pow_two] using h1.mul h1
  have h2eq : (fun x : ℝ => (Real.log x) ^ 2) =o[Filter.atTop] fun x : ℝ => x ^ δ := by
    refine h2.trans_eventuallyEq ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    ring_nf
  exact h2eq.tendsto_div_nhds_zero

theorem chenMainScale_tendsto_atTop {C2_twin : ℝ} (hC : 0 < C2_twin) :
    Filter.Tendsto (fun N : ℕ => chenMainScale C2_twin N) Filter.atTop Filter.atTop := by
  have hratio : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) Filter.atTop (nhds 0) := by
    simpa using tendsto_log_sq_div_rpow_atTop (show (0 : ℝ) < 1 by norm_num)
  have hwithin : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x)
      Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hratio ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (sq_pos_of_pos (Real.log_pos hx)) (by positivity)
  have hinv : Filter.Tendsto (fun x : ℝ => x / (Real.log x) ^ 2) Filter.atTop Filter.atTop := by
    have hcomp := tendsto_inv_nhdsGT_zero.comp hwithin
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x _
    simp [Function.comp_apply, inv_div]
  have hscaled : Filter.Tendsto (fun N : ℕ => C2_twin * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hC (hinv.comp tendsto_natCast_atTop_atTop)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hscaled
  filter_upwards [Filter.eventually_ge_atTop 4] with N hN
  unfold chenMainScale
  have hlog : 0 ≤ (Real.log (N : ℝ)) ^ 2 := sq_nonneg _
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (le_goldbachSingularC (le_of_lt hC) N) (div_nonneg (Nat.cast_nonneg N) hlog)

end OnePlusA
