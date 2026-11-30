import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# The integer Richert factor bound

The finite-table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The integer logarithmic weights and the four-factor bound are by SomeoneKong.
-/

open scoped BigOperators

namespace FiniteG3

private theorem count_prod (L : List ℕ) (z q j : ℕ) (hcount : j ≤ L.count q)
    (hrough : ∀ p ∈ L, z ≤ p) : q ^ j * z ^ (L.length - j) ≤ L.prod := by
  induction j generalizing L with
  | zero => simpa using List.pow_length_le_prod L z hrough
  | succ j ih =>
    have hmem : q ∈ L := List.count_pos_iff.mp (by omega)
    have hp : L.Perm (q :: L.erase q) := List.perm_cons_erase hmem
    have hc := hp.count_eq q
    have hl := hp.length_eq
    have htail : j ≤ (L.erase q).count q := by
      simp only [List.count_cons_self] at hc
      omega
    have hpower := ih (L.erase q) htail (fun p hm => hrough p (List.mem_of_mem_erase hm))
    rw [hp.prod_eq, List.prod_cons]
    have hexp : L.length - (j + 1) = (L.erase q).length - j := by
      simp only [List.length_cons] at hl
      omega
    rw [hexp, pow_succ']
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left q hpower

private theorem exponent_sum (L : List ℕ) (D : ℕ) (w : ℕ → ℕ)
    (hw : ∀ p ∈ L, w p ≤ D) :
    (L.map (fun p => D - w p)).sum + (L.map w).sum = L.length * D := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h := hw p (by simp)
    have hL := ih (fun q hq => hw q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem product_degrees (L : List ℕ) (y D : ℕ) (w : ℕ → ℕ)
    (hw : ∀ p ∈ L, y ^ (D - w p) ≤ p ^ D) :
    y ^ (L.map (fun p => D - w p)).sum ≤ L.prod ^ D := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, pow_add, List.prod_cons, mul_pow]
    exact Nat.mul_le_mul (hw p (by simp)) (ih fun q hq => hw q (by simp [hq]))

def richertPowers (m N z q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 4).filter (fun j => q ^ j ∣ m ∧ q ^ j * z ^ (4 - j) < N)

def richertCharge (m N z y : ℕ) (w : ℕ → ℕ) : ℕ :=
  ∑ q ∈ ((Finset.Ico z y).filter Nat.Prime), w q * (richertPowers m N z q).card

/-- Integer logarithmic weights on at most four occurrences of each factor. -/
theorem richertCap (m N z y D T : ℕ) (w : ℕ → ℕ) (hm : 2 ≤ m) (hmN : m < N)
    (hy : 1 ≤ y) (hD : 0 < D) (hT : T ≤ 4 * D) (hN : N ^ D ≤ y ^ (4 * D - T))
    (hrough : ∀ q : ℕ, q.Prime → q ∣ m → z ≤ q)
    (hcoeff : ∀ q : ℕ, q.Prime → z ≤ q → q < y → w q ≤ D ∧ y ^ (D - w q) ≤ q ^ D)
    (hzero : ∀ q : ℕ, y ≤ q → w q = 0)
    (hcharge : richertCharge m N z y w < T) : m.primeFactorsList.length ≤ 3 := by
  by_contra! hlen
  let L := m.primeFactorsList.take 4
  have hsub : List.Sublist L m.primeFactorsList := List.take_sublist _ _
  have hL : L.length = 4 := List.length_take_of_le hlen
  have hm0 : m ≠ 0 := by omega
  have hprod : L.prod ≤ m := by
    apply Nat.le_of_dvd (by omega : 0 < m)
    refine ⟨(m.primeFactorsList.drop 4).prod, ?_⟩
    rw [← List.prod_append, List.take_append_drop, Nat.prod_primeFactorsList hm0]
  have hprime (q : ℕ) (hq : q ∈ L) : q.Prime :=
    Nat.prime_of_mem_primeFactorsList (hsub.subset hq)
  have hzr (q : ℕ) (hq : q ∈ L) : z ≤ q :=
    hrough q (hprime q hq) (Nat.dvd_of_mem_primeFactorsList (hsub.subset hq))
  have hpow (q : ℕ) (hq : q ∈ L) : L.count q ≤ (richertPowers m N z q).card := by
    let J := Finset.Icc 1 (L.count q)
    have hcard : J.card = L.count q := by simp [J]
    rw [← hcard]
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hj4 : j ≤ 4 := hj2.trans (hL ▸ List.count_le_length)
    have hdiv : q ^ j ∣ m := by
      apply ((hprime q hq).pow_dvd_iff_le_factorization hm0).mpr
      rw [← Nat.primeFactorsList_count_eq]
      exact hj2.trans (hsub.count_le q)
    have hsmall := (count_prod L z q j hj2 hzr).trans hprod
    rw [hL] at hsmall
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj4⟩, hdiv, hsmall.trans_lt hmN⟩
  have hcoef (q : ℕ) (hq : q ∈ L) : w q ≤ D ∧ y ^ (D - w q) ≤ q ^ D := by
    by_cases hqy : q < y
    · exact hcoeff q (hprime q hq) (hzr q hq) hqy
    · have hqge := Nat.le_of_not_gt hqy
      simp [hzero q hqge, Nat.pow_le_pow_left hqge]
  have hlist : (L.map w).sum ≤ richertCharge m N z y w := by
    have he : (L.map w).sum = ∑ q ∈ L.toFinset, L.count q * w q := by
      simpa [nsmul_eq_mul] using (Finset.sum_list_map_count L w)
    rw [he, richertCharge]
    let P := (Finset.Ico z y).filter Nat.Prime
    change _ ≤ ∑ q ∈ P, w q * (richertPowers m N z q).card
    calc
      (∑ q ∈ L.toFinset, L.count q * w q) ≤
          ∑ q ∈ L.toFinset, if q ∈ P then w q * (richertPowers m N z q).card else 0 := by
        apply Finset.sum_le_sum
        intro q hq
        have hqL := List.mem_toFinset.mp hq
        by_cases hmem : q ∈ P
        · rw [ite_eq_left hmem, Nat.mul_comm (L.count q)]
          exact Nat.mul_le_mul_left _ (hpow q hqL)
        · have hqy : y ≤ q := by
            by_contra! hh
            exact hmem (by simp [P, hzr q hqL, hh, hprime q hqL])
          simp [hmem, hzero q hqy]
      _ ≤ ∑ q ∈ P, w q * (richertPowers m N z q).card :=
        by
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset (fun q hq => (Finset.mem_filter.mp hq).2)
  have he := exponent_sum L D w (fun q hq => (hcoef q hq).1)
  rw [hL] at he
  have hz : 4 * D - T ≤ (L.map (fun p => D - w p)).sum := by omega
  have hmain :
      N ^ D ≤ m ^ D := calc
    N ^ D ≤ y ^ (4*D-T) := hN
    _ ≤ y ^ (L.map (fun p => D - w p)).sum := Nat.pow_le_pow_right (by omega) hz
    _ ≤ L.prod ^ D := product_degrees L y D w (fun q hq => (hcoef q hq).2)
    _ ≤ m ^ D := Nat.pow_le_pow_left hprod _
  exact (Nat.pow_lt_pow_left hmN (by omega : D ≠ 0)).not_ge hmain

end FiniteG3
