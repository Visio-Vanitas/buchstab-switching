import FiniteG3.RowSieve
import FiniteG3.Richert
import Mathlib.Tactic.NormNum

/-!
# Richert charges on a wheel row

Double counting reduces the row's total charge to residue-fiber bounds.
For the head, binary-plane maxima bound the fibers. For the tail, each
fiber has at most one index per quotient, so an interval endpoint bounds
its cost. The finite prime table framework comes from RFC1 and the
finite-range tasks of CGandGameEngineLearner/goldbach-proofs, designed
by NanachiKyubey. The fixed-point costs and certificate are by SomeoneKong.
-/

namespace FiniteG3

open scoped BigOperators

def endpoint : ℕ := 25910617308802087430
def tableWidth : ℕ := 5800000
def splitPrime : ℕ := 170000
def weightEnd : ℕ := 10000000
def scale : ℕ := 512
def threshold : ℕ := 628

def rowStart (width : ℕ) : ℕ := 30030 * (width - 1) + 183

def Good (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 2 ≤ n - p ∧ (n - p).primeFactorsList.length ≤ 3

def weight (q : ℕ) : ℕ :=
  if q < weightEnd then scale - Nat.log weightEnd (q ^ scale) else 0

theorem validWeight {q : ℕ} (hq : 0 < q) (hh : q < weightEnd) :
    weight q ≤ scale ∧ weightEnd ^ (scale - weight q) ≤ q ^ scale := by
  rw [weight, ite_eq_left hh]
  refine ⟨Nat.sub_le _ _, ?_⟩
  have hexp : scale - (scale - Nat.log weightEnd (q ^ scale)) ≤ Nat.log weightEnd (q ^ scale) := by
    omega
  exact (Nat.pow_le_pow_right (by decide : 0 < weightEnd) hexp).trans
    (Nat.pow_log_le_self _ (pow_ne_zero _ hq.ne'))

theorem weight_le_of_endpoint {lo q w : ℕ} (hl : lo ≤ q)
    (hw : weightEnd ^ (scale - w) ≤ lo ^ scale) : weight q ≤ w := by
  by_cases hq : q < weightEnd
  · rw [weight, ite_eq_left hq]
    have ht := Nat.le_log_of_pow_le (by decide : 1 < weightEnd)
      (hw.trans (Nat.pow_le_pow_left hl _))
    omega
  · simp [weight, hq]

def active (q j : ℕ) : Prop := q ^ j * 17 ^ (4 - j) < endpoint
instance (q j : ℕ) : Decidable (active q j) := inferInstanceAs (Decidable (_ < endpoint))

def powersCost (f : ℕ → ℕ) (q : ℕ) : ℕ :=
  ([1, 2, 3, 4].map (fun j => if active q j then f (q ^ j) else 0)).sum

theorem powersCost_eq (f : ℕ → ℕ) (q : ℕ) :
    powersCost f q = ∑ j ∈ Finset.Icc 1 4, if active q j then f (q ^ j) else 0 := by
  have h : Finset.Icc 1 4 = ({1,2,3,4} : Finset ℕ) := by decide
  simp [powersCost, h, Finset.sum_insert]

def hits (bits width b n d : ℕ) : ℕ :=
  ((indices bits width).filter (fun k => d ∣ n - candidate b k)).card

/-- From the residue-class argument in the offline RFC1 FiniteRoughFourFourteen certificate. -/
theorem hits_le {bits width b n d C : ℕ} (hc : d.Coprime 30030) (hd : 0 < d)
    (hbound : ∀ k ∈ indices bits width, candidate b k ≤ n)
    (hC : ∀ r < d, ((indices bits width).filter (fun k => k % d = r)).card ≤ C) :
    hits bits width b n d ≤ C := by
  let T := (indices bits width).filter (fun k => d ∣ n - candidate b k)
  change T.card ≤ _
  by_cases hT : T.Nonempty
  · obtain ⟨k₀, hk₀⟩ := hT
    have hres {k : ℕ} (hk : k ∈ T) : n ≡ candidate b k [MOD d] := by
      obtain ⟨hki, hkd⟩ := Finset.mem_filter.mp hk
      simpa [Nat.sub_add_cancel (hbound k hki)] using
        (Nat.modEq_zero_iff_dvd.mpr hkd).add_right (candidate b k)
    have hsub : T ⊆ (indices bits width).filter (fun k => k % d = k₀ % d) := by
      intro k hk
      have he := (hres hk).symm.trans (hres hk₀)
      have hm : k ≡ k₀ [MOD d] :=
        Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' b he)
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, hm⟩
    exact (Finset.card_le_card hsub).trans (hC _ (Nat.mod_lt _ hd))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
    simp

def capacity (width d : ℕ) : ℕ := (width - 1) / d + 1

theorem capacity_bound (bits width d r : ℕ) :
    ((indices bits width).filter (fun k => k % d = r)).card ≤ capacity width d := by
  calc
    _ ≤ (Finset.range (capacity width d)).card := by
      apply Finset.card_le_card_of_injOn (fun k => k / d)
      · intro k hk
        apply Finset.mem_range.mpr
        have h := (mem_indices.mp (Finset.mem_filter.mp hk).1).1
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
      · intro k hk l hl he
        change k / d = l / d at he
        have hmod := (Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hl).2.symm
        calc
          k = k % d + d * (k / d) := (Nat.mod_add_div k d).symm
          _ = l % d + d * (l / d) := by rw [hmod, he]
          _ = l := Nat.mod_add_div l d
    _ = _ := Finset.card_range _

theorem powersCost_mono {f g : ℕ → ℕ} {a q : ℕ}
    (ha : a ≤ q) (h : ∀ j ∈ Finset.Icc 1 4, f (q ^ j) ≤ g (a ^ j)) :
    powersCost f q ≤ powersCost g a := by
  rw [powersCost_eq, powersCost_eq]
  apply Finset.sum_le_sum
  intro j hj
  by_cases hq : active q j
  · have ha' : active a j :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha j)).trans_lt hq
    simpa [hq, ha'] using h j hj
  · simp [hq]

def totalAt (bits width b n q : ℕ) : ℕ :=
  if q.Prime then weight q * powersCost (hits bits width b n) q else 0

def BudgetOn (bits width b lo hi cost : ℕ) : Prop :=
  ∀ n, (∀ k ∈ indices bits width, candidate b k ≤ n) →
    (∑ q ∈ Finset.Ico lo hi, totalAt bits width b n q) ≤ cost

theorem BudgetOn.join {bits width b lo mid hi c₁ c₂ : ℕ}
    (hm : lo ≤ mid) (hh : mid ≤ hi)
    (h₁ : BudgetOn bits width b lo mid c₁) (h₂ : BudgetOn bits width b mid hi c₂) :
    BudgetOn bits width b lo hi (c₁ + c₂) := by
  intro n hn
  rw [← Finset.sum_Ico_consecutive _ hm hh]
  exact Nat.add_le_add (h₁ n hn) (h₂ n hn)

theorem sum_le_list (qs : List ℕ) (f : ℕ → ℕ) :
    (∑ q ∈ qs.toFinset, f q) ≤ (qs.map f).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : q ∈ qs.toFinset
    · rw [Finset.insert_eq_of_mem h]
      omega
    · rw [Finset.sum_insert h]
      omega

def exactCost (bits width : ℕ) (qs : List ℕ) : ℕ :=
  (qs.map (powersCost (best bits width))).sum

theorem headBound {bits width b lo hi w c : ℕ} {qs : List ℕ}
    (hlo : 17 ≤ lo)
    (hw : weightEnd ^ (scale - w) ≤ lo ^ scale)
    (hqs : ∀ q, q.Prime → lo ≤ q → q < hi → q ∈ qs)
    (hc : exactCost bits width qs = c) :
    BudgetOn bits width b lo hi (w * c) := by
  intro n hn
  unfold totalAt
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ q ∈ (Finset.Ico lo hi).filter Nat.Prime, w * powersCost (best bits width) q := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hI, hp⟩ := Finset.mem_filter.mp hq
      have hqlo := (Finset.mem_Ico.mp hI).1
      refine Nat.mul_le_mul (weight_le_of_endpoint hqlo hw) (powersCost_mono le_rfl ?_)
      intro j hj
      exact hits_le ((wheel_coprime hp (hlo.trans hqlo)).pow_left j) (pow_pos hp.pos _)
        hn (best_bound bits width _)
    _ ≤ ∑ q ∈ qs.toFinset, w * powersCost (best bits width) q := by
      apply Finset.sum_le_sum_of_subset
      intro q hq
      obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hq
      exact List.mem_toFinset.mpr (hqs q hp (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2)
    _ ≤ (qs.map (fun q => w * powersCost (best bits width) q)).sum := sum_le_list _ _
    _ = w * c := by
      rw [← hc, exactCost]
      clear hc hqs
      induction qs with
      | nil => simp
      | cons q qs ih => simp [ih, Nat.mul_add]

theorem tailBound {bits width b lo hi w cnt k : ℕ}
    (hlo : 17 ≤ lo)
    (hw : weightEnd ^ (scale - w) ≤ lo ^ scale)
    (hc : primeCount lo hi = cnt)
    (hk : powersCost (capacity width) lo = k) :
    BudgetOn bits width b lo hi (cnt * (w * k)) := by
  intro n hn
  unfold totalAt
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ _q ∈ (Finset.Ico lo hi).filter Nat.Prime, w * k := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hI, hp⟩ := Finset.mem_filter.mp hq
      have hqlo := (Finset.mem_Ico.mp hI).1
      rw [← hk]
      refine Nat.mul_le_mul (weight_le_of_endpoint hqlo hw) (powersCost_mono hqlo ?_)
      intro j _
      exact (hits_le ((wheel_coprime hp (hlo.trans hqlo)).pow_left j) (pow_pos hp.pos _) hn
        (fun r _ => capacity_bound bits width _ r)).trans
        (Nat.add_le_add_right (Nat.div_le_div_left (Nat.pow_le_pow_left hqlo j)
          (pow_pos (by omega : 0 < lo) _)) _)
    _ = _ := by simp [← hc, primeCount]

/-- The contribution of each active prime power can be counted by candidates or by fibers. -/
theorem sum_richert_eq (bits width b n : ℕ) :
    (∑ k ∈ indices bits width,
      richertCharge (n - candidate b k) endpoint 17 weightEnd weight) =
      ∑ q ∈ Finset.Ico 17 weightEnd, totalAt bits width b n q := by
  unfold richertCharge totalAt
  rw [← Finset.sum_filter, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [powersCost_eq, Finset.mul_sum]
  simp only [richertPowers, Finset.card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  split <;> rename_i ha
  · have hav : q ^ j * 17 ^ (4 - j) < endpoint := ha
    simp only [hits, Finset.card_filter, hav, and_true, Finset.mul_sum]
  · have hav : ¬ q ^ j * 17 ^ (4 - j) < endpoint := ha
    simp [hav]

theorem candidate_below {b width n k : ℕ} (hb : b ≤ 181)
    (hn : rowStart width ≤ n) (hk : k < width) : candidate b k + 2 ≤ n := by
  have hm := Nat.mul_le_mul_left 30030 (show k ≤ width - 1 by omega)
  unfold candidate rowStart at *
  omega

theorem positiveRow {bits b cost cnt : ℕ}
    (hb : b ≤ 181)
    (primeBits : ∀ k ∈ indices bits tableWidth, (candidate b k).Prime)
    (hcount : (indices bits tableWidth).card = cnt)
    (budget : BudgetOn bits tableWidth b 17 weightEnd cost)
    (margin : cost < threshold * cnt)
    {n : ℕ} (hn : rowStart tableWidth ≤ n) (hN : n ≤ endpoint)
    (hwheel : ((n % 30030 + 30030 - b) % 30030).Coprime 30030) : Good n := by
  have hbelow (k : ℕ) (hk : k ∈ indices bits tableWidth) : candidate b k + 2 ≤ n :=
    candidate_below hb hn (mem_indices.mp hk).1
  have ht := budget n (fun k hk => (Nat.le_add_right _ _).trans (hbelow k hk))
  rw [← sum_richert_eq] at ht
  have hex : ∃ k ∈ indices bits tableWidth,
      richertCharge (n - candidate b k) endpoint 17 weightEnd weight < threshold := by
    by_contra! h
    apply margin.not_ge
    calc
      threshold * cnt = ∑ _k ∈ indices bits tableWidth, threshold := by
        simp [hcount, Nat.mul_comm]
      _ ≤ _ := (Finset.sum_le_sum h).trans ht
  obtain ⟨k, hk, hc⟩ := hex
  have hp := primeBits k hk
  have hpn := hbelow k hk
  refine ⟨candidate b k, hp, by omega, ?_⟩
  exact richertCap (n - candidate b k) endpoint 17 weightEnd scale threshold weight
    (by omega) (by have := hp.pos; omega) (by decide) (by decide) (by decide)
    (by decide +kernel) (candidate_rough (by omega) (by omega) hwheel)
    (fun q hq _ hqy => validWeight hq.pos hqy)
    (fun q hq => by simp [weight, Nat.not_lt.mpr hq]) hc

end FiniteG3
