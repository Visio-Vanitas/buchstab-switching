import FiniteG3.Budget

/-!
# Initial ranges below the Richert table

A short bitset of translates gives prime pairs. Smaller wheel tables
then give remainders with no prime factor below their respective cutoffs.
The finite prime table framework comes from RFC1 and the finite-range
tasks of CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.

| Module | Task | Contributor | Pull request |
| :--- | :--- | :--- | :--- |
| FiniteRoughFactorPower | finite-rough-factor-power | Tchikrazi | 2399 |

The finite 1 + 3 certificate and these interval choices are by SomeoneKong.
-/

namespace FiniteG3

open scoped BigOperators

def roughCost (bits width : ℕ) (qs : List ℕ) : ℕ := (qs.map (best bits width)).sum

def RowWitness (width b top : ℕ) : Prop :=
  ∀ {n : ℕ}, rowStart width ≤ n → n < top →
    ((n % 30030 + 30030 - b) % 30030).Coprime 30030 → Good n

/- From Conjectures.Goldbach.FiniteRoughFactorPower. -/
theorem factor_power {m y : ℕ} (hm : 2 ≤ m)
    (hr : ∀ q, q.Prime → q ∣ m → y ≤ q) :
    y ^ m.primeFactorsList.length ≤ m := by
  calc
    _ ≤ m.primeFactorsList.prod := List.pow_length_le_prod _ _
      (fun q hq => hr q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq))
    _ = m := Nat.prod_primeFactorsList (by omega)

theorem roughRow {bits width b y cnt cost : ℕ} {qs : List ℕ}
    (hb : b ≤ 181) (hy : 0 < y)
    (hp : ∀ k ∈ indices bits width, (candidate b k).Prime)
    (hcnt : (indices bits width).card = cnt)
    (hqs : ∀ q, q.Prime → 17 ≤ q → q < y → q ∈ qs)
    (hcost : roughCost bits width qs = cost) (hbudget : cost < cnt) :
    RowWitness width b (y ^ 4) := by
  intro n hn htop hw
  let S := indices bits width
  let P := (Finset.Ico 17 y).filter Nat.Prime
  have hpn (k : ℕ) (hk : k ∈ S) : candidate b k + 2 ≤ n :=
    candidate_below hb hn (mem_indices.mp hk).1
  have hsum :
      (∑ k ∈ S, (P.filter (fun q => q ∣ n - candidate b k)).card) ≤ cost := by
    simp only [Finset.card_filter, Finset.sum_comm (s := S) (t := P)]
    calc
      _ = ∑ q ∈ P, hits bits width b n q := by
        apply Finset.sum_congr rfl
        intro q _
        simp only [hits, S, Finset.card_filter]
      _ ≤ ∑ q ∈ P, best bits width q := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hI, hprime⟩ := Finset.mem_filter.mp hq
        exact hits_le (wheel_coprime hprime (Finset.mem_Ico.mp hI).1) hprime.pos
          (fun k hk => (Nat.le_add_right _ _).trans (hpn k hk)) (best_bound bits width _)
      _ ≤ ∑ q ∈ qs.toFinset, best bits width q := by
        apply Finset.sum_le_sum_of_subset
        intro q hq
        obtain ⟨hI, hp'⟩ := Finset.mem_filter.mp hq
        obtain ⟨hql, hqh⟩ := Finset.mem_Ico.mp hI
        exact List.mem_toFinset.mpr (hqs q hp' hql hqh)
      _ ≤ _ := hcost ▸ sum_le_list qs _
  have hzero : ∃ k ∈ S, (P.filter (fun q => q ∣ n - candidate b k)).card = 0 := by
    by_contra! hall
    apply hbudget.not_ge
    calc
      cnt = ∑ _k ∈ S, 1 := by simp [S, hcnt]
      _ ≤ _ := (Finset.sum_le_sum (fun k hk => Nat.pos_of_ne_zero (hall k hk))).trans hsum
  obtain ⟨k, hk, hc⟩ := hzero
  have hbelow := hpn k hk
  have hr (q : ℕ) (hq : q.Prime) (hd : q ∣ n - candidate b k) : y ≤ q := by
    by_contra! hlt
    have hz := candidate_rough (b := b) (k := k) (by omega) (by omega) hw q hq hd
    have hm : q ∈ P.filter (fun q => q ∣ n - candidate b k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hz, hlt⟩, hq⟩, hd⟩
    have := Finset.card_pos.mpr ⟨q, hm⟩
    omega
  refine ⟨candidate b k, hp k hk, by omega, ?_⟩
  by_contra! h
  have hpow := (Nat.pow_le_pow_right hy (show 4 ≤ _ by omega)).trans
    (factor_power (show 2 ≤ n - candidate b k by omega) hr)
  exact (not_le_of_gt htop) (hpow.trans (Nat.sub_le _ _))

def evenMask (width : ℕ) : ℕ := period width 2 4 &&& lowBits width

def translate (primeBits : ℕ) (qs : List ℕ) : ℕ :=
  qs.foldl (fun a p => a ||| (primeBits <<< p)) 0

theorem pairs {width n : ℕ} {qs ps : List ℕ}
    (hps : ∀ q, q.Prime → q*q < width → q ∈ ps)
    (hqs : (qs.all fun q => decide q.Prime) = true)
    (ok : translate (segment 0 width ps) qs &&& evenMask width = evenMask width)
    (hn : 4 ≤ n) (he : Even n) (hu : n < width) : Good n := by
  have hbit : (evenMask width).testBit n = true := by
    obtain ⟨k, hk⟩ := he
    have hperiod := (period_spec (first := 4) hu (by decide : 0 < 2)).mpr ⟨k - 2, by omega⟩
    simp [evenMask, hperiod, testBit_lowBits, hu]
  have covered := congrArg (fun x => Nat.testBit x n) ok
  simp only [Nat.testBit_and, hbit, Bool.and_true] at covered
  obtain ⟨p, hmem, hit⟩ := ((fold_or_spec qs (fun p => segment 0 width ps <<< p) 0 n).mp
    covered).resolve_left (by simp)
  have hp := of_decide_eq_true (List.all_eq_true.mp hqs p hmem)
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hit
  have hq := (segment_spec (lo := 0) (by simpa using hps)).mp hit.2
  simp only [zero_add] at hq
  exact ⟨p, hp, hq.2.two_le, by simp [Nat.primeFactorsList_prime hq.2]⟩

end FiniteG3
