import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-!
# Packed finite sets and residue counts

Binary planes store exact counts in each residue class. A maximum of the resulting
columns bounds every fiber. The packed finite-prime-table framework comes from
RFC1 and the finite-range task splits of CGandGameEngineLearner/goldbach-proofs,
designed by NanachiKyubey. Bit folds and masks are adapted from the project's
offline RFC1 certificate FiniteRoughFourFourteen by SomeoneKong. The arbitrary-width
count and the finite 1 + 3 certificate are contributed by SomeoneKong.
-/

namespace FiniteG3

open scoped BigOperators

def lowBits (n : ℕ) : ℕ := (1 <<< n) - 1

theorem testBit_lowBits (n i : ℕ) :
    (lowBits n).testBit i = decide (i < n) := by
  simp [lowBits, Nat.shiftLeft_eq]

/-- Each binary digit of a column is stored in a separate word.
    A full adder merges the two halves of each word. -/
private def merge (shift mask carry : ℕ) : List ℕ → List ℕ
  | [] => if carry == 0 then [] else [carry]
  | a :: as =>
    let lo := a &&& mask
    let hi := a >>> shift
    let diff := lo ^^^ hi
    (diff ^^^ carry) :: merge shift mask ((lo &&& hi) ||| (carry &&& diff)) as

private def column (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => (a.testBit i).toNat + 2 * column i as

private theorem digit_eq_if (b : Bool) : b.toNat = if b = true then 1 else 0 := by
  cases b <;> rfl

private theorem merge_column {shift i : ℕ} (hi : i < shift) (carry : ℕ) (as : List ℕ) :
    column i (merge shift (lowBits shift) carry as) =
      column i as + column (i + shift) as + (carry.testBit i).toNat := by
  induction as generalizing carry with
  | nil =>
    by_cases h : carry = 0 <;> simp [merge, column, h]
  | cons a as ih =>
    simp only [merge, column, ih, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
      Nat.testBit_shiftRight, testBit_lowBits, decide_eq_true_eq.mpr hi, Bool.and_true]
    rw [Nat.add_comm shift i]
    cases a.testBit i <;> cases a.testBit (i + shift) <;> cases carry.testBit i <;>
      simp <;> omega

private def collapse (q : ℕ) : ℕ → List ℕ → List ℕ
  | 0, as => as
  | level + 1, as =>
    let shift := q <<< level
    collapse q level (merge shift (lowBits shift) 0 as)

private theorem collapse_column {q i : ℕ} (hi : i < q) (level : ℕ) (as : List ℕ) :
    column i (collapse q level as) =
      ∑ k ∈ Finset.range (2 ^ level), column (i + q * k) as := by
  induction level generalizing as with
  | zero => simp [collapse]
  | succ level ih =>
    rw [collapse, ih, pow_succ, mul_two, Finset.sum_range_add]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hshift : i + q * k < q * 2 ^ level := by
      calc
        i + q * k < q + q * k := Nat.add_lt_add_right hi _
        _ = q * (k + 1) := by ring
        _ ≤ q * 2 ^ level := Nat.mul_le_mul_left _ (by omega)
    simp only [Nat.shiftLeft_eq]
    rw [merge_column hshift]
    simp only [Nat.zero_testBit, Bool.toNat_false, add_zero]
    rw [show i + q * k + q * 2 ^ level = i + q * (2 ^ level + k) by ring]

def depth (width q : ℕ) : ℕ := ((width - 1) / q).log2 + 1

theorem quotient_lt_depth {k width q : ℕ} (hk : k < width) :
    k / q < 2 ^ depth width q := by
  exact (Nat.div_le_div_right (show k ≤ width - 1 by omega)).trans_lt
    Nat.lt_log2_self

private def maximum (mask : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as =>
    let both := mask &&& a
    if both == 0 then maximum mask as
    else (1 <<< as.length) + maximum both as

private theorem column_lt (i : ℕ) (as : List ℕ) : column i as < 2 ^ as.length := by
  induction as with
  | nil => simp [column]
  | cons a as ih =>
    simp only [column, List.length_cons, pow_succ]
    cases a.testBit i <;> simp <;> omega

private theorem maximum_bound {i mask : ℕ} (hm : mask.testBit i = true) (as : List ℕ) :
    column i as.reverse ≤ maximum mask as := by
  have append_digit (ls : List ℕ) (a : ℕ) :
      column i (ls ++ [a]) = column i ls + 2 ^ ls.length * (a.testBit i).toNat := by
    induction ls with
    | nil => simp [column]
    | cons x xs ih =>
      simp only [List.cons_append, column, ih, List.length_cons, pow_succ]
      ring
  induction as generalizing mask with
  | nil => simp [column, maximum]
  | cons a as ih =>
    rw [List.reverse_cons, append_digit, List.length_reverse]
    have hb : (mask &&& a).testBit i = a.testBit i := by simp [hm]
    by_cases hz : mask &&& a = 0
    · have ha : a.testBit i = false := by simpa [hz] using hb.symm
      simp only [maximum, hz, beq_self_eq_true, ite_true, ha, Bool.toNat_false, mul_zero,
        Nat.add_zero]
      exact ih hm
    · simp only [maximum, beq_iff_eq, ite_eq_right hz, Nat.shiftLeft_eq, one_mul]
      cases ha : a.testBit i with
      | true =>
        have hb' : (mask &&& a).testBit i = true := hb.trans ha
        simpa [ha, add_comm] using Nat.add_le_add_left (ih hb') (2 ^ as.length)
      | false =>
        have hc := column_lt i as.reverse
        rw [List.length_reverse] at hc
        simp only [Bool.toNat_false, mul_zero, add_zero]
        omega

def best (bits width q : ℕ) : ℕ :=
  if width ≤ q then 1
  else maximum (lowBits q) (collapse q (depth width q) [bits]).reverse

def indices (bits width : ℕ) : Finset ℕ :=
  (Finset.range width).filter (fun k => bits.testBit k)

/-- Folding all blocks gives their exact column sums. The highest column count
    bounds the size of any chosen residue class. -/
theorem best_bound (bits width q r : ℕ) (hr : r < q) :
    ((indices bits width).filter (fun k => Nat.mod k q = r)).card ≤ best bits width q := by
  unfold best
  by_cases hw : width ≤ q
  · rw [ite_eq_left hw]
    have hsub : (indices bits width).filter (fun k => Nat.mod k q = r) ⊆ {r} := by
      intro k hk
      obtain ⟨hk, hmod⟩ := Finset.mem_filter.mp hk
      have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      exact Finset.mem_singleton.mpr
        ((Nat.mod_eq_of_lt (hk'.trans_le hw)).symm.trans hmod)
    simpa using Finset.card_le_card hsub
  · rw [ite_eq_right hw]
    let T := (Finset.range (2 ^ depth width q)).filter fun j => bits.testBit (r + q * j)
    have hcard : ((indices bits width).filter (fun k => Nat.mod k q = r)).card ≤ T.card := by
      apply Finset.card_le_card_of_injOn (fun k => k / q)
      · intro k hk
        obtain ⟨hk, hrk⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hk)
        obtain ⟨hk, hb⟩ := Finset.mem_filter.mp hk
        have hrep := Nat.mod_add_div k q
        change Nat.mod k q + q * (k / q) = k at hrep
        rw [hrk] at hrep
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (quotient_lt_depth
          (Finset.mem_range.mp hk)), by simpa [hrep] using hb⟩
      · intro k hk l hl he
        change k / q = l / q at he
        have hkr := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
        have hlr := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
        have hkrep := Nat.mod_add_div k q
        have hlrep := Nat.mod_add_div l q
        change Nat.mod k q + q * (k / q) = k at hkrep
        change Nat.mod l q + q * (l / q) = l at hlrep
        rw [hkr, he] at hkrep
        rw [hlr] at hlrep
        exact hkrep.symm.trans hlrep
    have hsum : T.card = column r (collapse q (depth width q) [bits]) := by
      rw [collapse_column hr]
      simp only [T, Finset.card_filter, column, mul_zero, add_zero, digit_eq_if]
    refine hcard.trans (hsum ▸ ?_)
    simpa using maximum_bound (i := r) (mask := lowBits q)
      (by simp [testBit_lowBits, hr]) (collapse q (depth width q) [bits]).reverse

def count (bits width : ℕ) : ℕ := column 0 (collapse 1 (depth width 1) [bits])

/-- A word with a bit at each of the first consecutive multiples of q. -/
def repeats (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | level + 1 =>
    let v := repeats q level
    v ||| (v <<< (q <<< level))

theorem repeats_spec (q level i : ℕ) :
    (repeats q level).testBit i = true ↔ ∃ k < 2 ^ level, i = q * k := by
  induction level generalizing i with
  | zero =>
    simp only [repeats, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero]
    constructor
    · intro hi
      exact ⟨0, by decide, by simp [hi]⟩
    · rintro ⟨k, hk, rfl⟩
      have : k = 0 := by omega
      simp [this]
  | succ level ih =>
    rw [repeats, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.shiftLeft_eq,
      Bool.or_eq_true, pow_succ, mul_two]
    constructor
    · rintro (h | h)
      · obtain ⟨k, hk, he⟩ := (ih i).mp h
        exact ⟨k, by omega, he⟩
      · obtain ⟨hi, h⟩ := Bool.and_eq_true_iff.mp h
        have hle : q * 2 ^ level ≤ i := of_decide_eq_true hi
        obtain ⟨k, hk, he⟩ := (ih _).mp h
        exact ⟨2 ^ level + k, by omega, by rw [Nat.mul_add]; omega⟩
    · rintro ⟨k, hk, rfl⟩
      by_cases h : k < 2 ^ level
      · exact Or.inl ((ih _).mpr ⟨k, h, rfl⟩)
      · right
        have hle : q * 2 ^ level ≤ q * k := Nat.mul_le_mul_left _ (by omega)
        exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hle,
          (ih _).mpr ⟨k - 2 ^ level, by omega, by rw [Nat.mul_sub_left_distrib]⟩⟩

theorem fold_or_spec {α : Type} (xs : List α) (f : α → ℕ) (acc i : ℕ) :
    (xs.foldl (fun a x => a ||| f x) acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨y, hy, hb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, Or.inl rfl, h⟩
      · exact Or.inr ⟨y, Or.inr hy, hb⟩
    · rintro (h | ⟨y, (rfl | hy), hb⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hb)
      · exact Or.inr ⟨y, hy, hb⟩

def codes (xs : List ℕ) : ℕ := xs.foldl (fun a d => a ||| (1 <<< d)) 0

theorem codes_spec (xs : List ℕ) (q : ℕ) :
    (codes xs).testBit q = true ↔ q ∈ xs := by
  unfold codes
  rw [fold_or_spec]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, Nat.one_shiftLeft,
    Nat.testBit_two_pow, decide_eq_true_eq]
  exact ⟨fun ⟨d, hd, he⟩ => he ▸ hd, fun h => ⟨q, h, rfl⟩⟩

theorem mem_indices {bits width i : ℕ} :
    i ∈ indices bits width ↔ i < width ∧ bits.testBit i = true := by
  simp [indices]

theorem crop_eq {bits width : ℕ} (h : ∀ i, width ≤ i → bits.testBit i = false) :
    bits &&& lowBits width = bits := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < width
  · simp [testBit_lowBits, hi]
  · simp [testBit_lowBits, hi, h i (by omega)]

theorem count_eq (bits width : ℕ) (h : ∀ i, width ≤ i → bits.testBit i = false) :
    count bits width = (indices bits width).card := by
  have hwidth : width ≤ 2 ^ depth width 1 := by
    cases width with
    | zero => simp
    | succ w =>
      have ht := quotient_lt_depth (q := 1) (k := w) (width := w + 1) (by omega)
      simpa only [Nat.div_one] using Nat.succ_le_of_lt ht
  rw [count, collapse_column (by decide : 0 < 1)]
  simp only [one_mul, zero_add, column, mul_zero, add_zero, digit_eq_if, indices,
    Finset.card_filter]
  exact (Finset.sum_subset (Finset.range_mono hwidth) fun i _ hi => by
    simp [h i (Nat.le_of_not_gt (fun hh => hi (Finset.mem_range.mpr hh)))]).symm

end FiniteG3
