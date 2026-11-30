import FiniteG3.Bits
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Segmented Eratosthenes sieve

A bit is cleared precisely for a proper multiple of a supplied divisor. The least
prime factor gives completeness when the divisors cover the square-root bound.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The segmented sieve and finite 1 + 3 certificate are contributed by SomeoneKong.
-/

namespace FiniteG3

open scoped BigOperators

def period (width q first : ℕ) : ℕ :=
  if first < width then repeats q (depth (width - first) q) <<< first else 0

theorem period_spec {width q first i : ℕ} (hi : i < width) (hq : 0 < q) :
    (period width q first).testBit i = true ↔ ∃ j, i = first + q * j := by
  by_cases hf : first < width
  · simp only [period, ite_eq_left hf, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, repeats_spec]
    constructor
    · rintro ⟨hle, j, _, hj⟩
      exact ⟨j, by omega⟩
    · rintro ⟨j, he⟩
      refine ⟨by omega, j, ?_, by omega⟩
      have hj : j ≤ (i - first) / q :=
        (Nat.le_div_iff_mul_le hq).mpr (by rw [Nat.mul_comm j q]; omega)
      exact hj.trans_lt (quotient_lt_depth (by omega))
  · simp only [period, ite_eq_right hf, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨j, he⟩
    omega

private def start (lo q : ℕ) : ℕ := max q ((lo + q - 1) / q)

private theorem start_ge (lo : ℕ) {q : ℕ} (hq : 0 < q) : lo ≤ q * start lo q := by
  have hd := Nat.mod_add_div (lo + q - 1) q
  have hm := Nat.mod_lt (lo + q - 1) hq
  have h := Nat.mul_le_mul_left q (le_max_right q ((lo + q - 1) / q))
  unfold start
  omega

private theorem start_le {lo q k : ℕ} (hq : 0 < q) (hk : q ≤ k) (hl : lo ≤ q * k) :
    start lo q ≤ k := by
  refine max_le hk (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).mpr ?_))
  rw [Nat.succ_mul, Nat.mul_comm k q]
  omega

private def cross (lo width q : ℕ) : ℕ :=
  if q < 2 then 0 else period width q (q * start lo q - lo)

private theorem cross_spec {lo width q i : ℕ} (hi : i < width) :
    (cross lo width q).testBit i = true ↔ 2 ≤ q ∧ ∃ k, q ≤ k ∧ lo + i = q * k := by
  by_cases hq : q < 2
  · simp [cross, hq, show ¬ 2 ≤ q by omega]
  have hq0 : 0 < q := by omega
  have hstart := start_ge lo hq0
  rw [cross, ite_eq_right hq, period_spec hi hq0]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨by omega, start lo q + j, (le_max_left _ _).trans (Nat.le_add_right _ _), ?_⟩
    rw [Nat.mul_add]
    omega
  · rintro ⟨_, k, hk, he⟩
    have h := start_le hq0 hk (show lo ≤ q * k by omega)
    refine ⟨k - start lo q, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    have hm := Nat.mul_le_mul_left q h
    omega

def segment (lo width : ℕ) (ps : List ℕ) : ℕ :=
  let mask := lowBits width
  let crossed := ps.foldl (fun acc q => acc ||| cross lo width q) 0
  mask &&& (mask ^^^ (crossed ||| lowBits (2 - lo)))

theorem segment_padding {lo width i : ℕ} {ps : List ℕ} (hi : width ≤ i) :
    (segment lo width ps).testBit i = false := by
  simp [segment, testBit_lowBits, Nat.not_lt.mpr hi]

theorem segment_spec {lo width i : ℕ} {ps : List ℕ}
    (complete : ∀ q, q.Prime → q * q < lo + width → q ∈ ps) :
    (segment lo width ps).testBit i = true ↔ i < width ∧ (lo + i).Prime := by
  by_cases hi : i < width
  · have hm : (lowBits width).testBit i = true := by simp [testBit_lowBits, hi]
    simp only [segment, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, hm,
      Bool.true_and, Bool.true_xor, Bool.not_eq_true', Bool.or_eq_false_iff,
      testBit_lowBits, decide_eq_false_iff_not, hi, true_and]
    constructor
    · rintro ⟨hnocross, hsmall⟩
      have hmin : 2 ≤ lo + i := by omega
      by_contra hnp
      let q := (lo + i).minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hs := Nat.minFac_sq_le_self (show 0 < lo + i by omega) hnp
      rw [pow_two] at hs
      obtain ⟨k, hk⟩ := Nat.minFac_dvd (lo + i)
      change lo + i = q * k at hk
      change q * q ≤ lo + i at hs
      have hqk : q ≤ k := Nat.le_of_mul_le_mul_left (by rwa [← hk]) hq.pos
      have hx := (cross_spec hi).2 ⟨hq.two_le, k, hqk, hk⟩
      have hmarked := (fold_or_spec ps (cross lo width) 0 i).2
        (Or.inr ⟨q, complete q hq (hs.trans_lt (by omega)), hx⟩)
      rw [hmarked] at hnocross
      contradiction
    · intro hp
      refine ⟨?_, by have := hp.two_le; omega⟩
      apply Bool.eq_false_iff.mpr
      intro hex
      obtain ⟨q, _, hq⟩ := ((fold_or_spec ps (cross lo width) 0 i).mp hex).resolve_left (by simp)
      obtain ⟨hq2, k, hqk, hk⟩ := (cross_spec hi).mp hq
      rcases (Nat.dvd_prime hp).mp ⟨k, hk⟩ with he | he
      · omega
      · have hm := Nat.mul_le_mul_left q (show 2 ≤ k by omega)
        have hpq := hp.two_le
        omega
  · simp [segment_padding (Nat.le_of_not_gt hi), hi]

def denseBase (limit : ℕ) : List ℕ := List.range (limit.sqrt + 1)

theorem denseBase_complete {q limit : ℕ} (hq : q * q ≤ limit) :
    q ∈ denseBase limit := by
  apply List.mem_range.mpr
  exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr hq)

theorem listed {lo hi q : ℕ} {qs ps : List ℕ}
    (cert : codes (qs.map (fun p => p - lo)) = segment lo (hi - lo) ps)
    (range : ∀ p ∈ qs, lo ≤ p)
    (complete : ∀ p, p.Prime → p * p < hi → p ∈ ps)
    (hlo : lo ≤ q) (hhi : q < hi) (hq : q.Prime) : q ∈ qs := by
  have hp := (segment_spec (lo := lo) (width := hi - lo) (i := q - lo)
    (ps := ps) (fun p h hp => complete p h (by omega))).mpr
    ⟨by omega, by simpa [Nat.add_sub_of_le hlo] using hq⟩
  rw [← cert, codes_spec] at hp
  obtain ⟨p, hmem, he⟩ := List.mem_map.mp hp
  exact (show p = q by have := range p hmem; omega) ▸ hmem

def primeCount (lo hi : ℕ) : ℕ := ((Finset.Ico lo hi).filter Nat.Prime).card

theorem segment_count {lo hi : ℕ} {ps : List ℕ} (hlo : lo ≤ hi)
    (complete : ∀ q, q.Prime → q * q < hi → q ∈ ps) :
    count (segment lo (hi - lo) ps) (hi - lo) = primeCount lo hi := by
  rw [count_eq _ _ (fun _ hi => segment_padding hi)]
  unfold primeCount
  apply Finset.card_bij (fun i _ => lo + i)
  · intro i hi
    obtain ⟨hib, hip⟩ := (segment_spec (fun q h hq => complete q h (by omega))).mp (mem_indices.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hip⟩
  · intro i _ j _ he
    omega
  · intro q hq
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hq
    obtain ⟨hql, hqu⟩ := Finset.mem_Ico.mp hr
    refine ⟨q - lo, mem_indices.mpr ⟨by omega, ?_⟩, by omega⟩
    exact (segment_spec (fun p h hpp => complete p h (by omega))).mpr ⟨by omega, by simpa [Nat.add_sub_of_le hql]⟩

end FiniteG3
