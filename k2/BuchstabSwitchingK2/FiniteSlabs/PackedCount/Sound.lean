import ChenRay.Rosser.PackedSound
import BuchstabSwitchingK2.FiniteSlabs.PackedCount.Spec
import BuchstabSwitchingK2.FiniteSlabs.CountRows

/-!
# Soundness of the tilted SWAR packed support-count DP

A packed state dominates the tilted Rosser support-count function of bins `1 .. z` (`Dom`);
a checked initial state establishes `Dom` at `z = 0` (`dom_of_initOK`); one valid bin step
preserves it (`step_dom`), so does a checked run (`runC_dom`), and decoding gives rows with
`CountRowsOK` (`countRowsOK_of_packed`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BuchstabSwitchingK2.FiniteSlabs.PackedCount

open ChenRay.Pack ChenRay.Rosser.Packed Finset

/-! ## 1. Helper Lemmas for `pk`/`slot`, `sciPow`, `leNatDivPow2`, and `invTwoPowSci` -/

lemma pk_tab_slot_eq (W : ℕ) : ∀ (n x : ℕ), x < 2 ^ (W * n) → pk W (tab (slot W x) n) = x
  | 0, x, hx => by simp at hx; simp [hx]
  | n + 1, x, hx => by
    rw [tab_succ, pk_cons]
    have h0 : slot W x 0 = x % 2 ^ W := by simp [slot]
    have hshift : ∀ k, slot W x (k + 1) = slot W (x / 2 ^ W) k := fun k => by
      simp only [slot, Nat.mul_succ, pow_add, mul_comm (2 ^ (W * k)) (2 ^ W),
        ← Nat.div_div_eq_div_mul]
    have hlt : x / 2 ^ W < 2 ^ (W * n) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W), ← pow_add, ← Nat.mul_succ]
      simpa [Nat.add_comm] using hx
    rw [h0, tab_congr (fun k _ => hshift k), pk_tab_slot_eq W n (x / 2 ^ W) hlt,
      Nat.mod_add_div]

lemma slot_lt_two_pow (W x k : ℕ) : slot W x k < 2 ^ W :=
  Nat.mod_lt _ (Nat.two_pow_pos W)

private lemma binCountCoeffs18_len_le (b : PrimeBin18) (rMax : ℕ) :
    (binCountCoeffs18 b rMax).length ≤ rMax := by
  have hgo : ∀ (n rem r : ℕ) (prev : SciHi18) (acc : List SciHi18),
      (binCountCoeffs18.go n rem r prev acc).length = rem + acc.length := by
    intro n rem; induction rem with
    | zero => intro _ _ acc; simp [binCountCoeffs18.go]
    | succ m ihm => intro r prev acc; unfold binCountCoeffs18.go; rw [ihm]; simp; omega
  have hgoSci : ∀ (nSci : SciHi18) (rem r : ℕ) (prev : SciHi18) (acc : List SciHi18),
      (binCountCoeffs18.goSci nSci rem r prev acc).length = rem + acc.length := by
    intro nSci rem; induction rem with
    | zero => intro _ _ acc; simp [binCountCoeffs18.goSci]
    | succ m ihm => intro r prev acc; unfold binCountCoeffs18.goSci; rw [ihm]; simp; omega
  unfold binCountCoeffs18; dsimp only
  split_ifs
  · rw [hgo]; simp
  · rw [hgo]; simp
  · rw [hgoSci]; simp

lemma sciPowGo_mem :
    ∀ (f : ℕ) (acc base : SciHi18) (a b : ℝ) (k : ℕ),
      0 ≤ a → 0 ≤ b → SciHi18.MemUpper a acc → SciHi18.MemUpper b base →
      k < 2 ^ f → SciHi18.MemUpper (a * b ^ k) (sciPowGo f acc base k)
  | 0, acc, _, a, _, k, _, _, hacc, _, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simpa [sciPowGo] using hacc
  | f + 1, acc, base, a, b, k, ha0, hb0, hacc, hbase, hk => by
    unfold sciPowGo
    by_cases hk0 : k = 0
    · subst hk0; simp [hacc]
    · have hk0b : (k == 0) = false := beq_false_of_ne hk0
      simp only [hk0b, Bool.false_eq_true, ↓reduceIte]
      have hhalf : k / 2 < 2 ^ f := by
        have h2 : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      have hbb : SciHi18.MemUpper (b * b) (base.mul base) := SciHi18.mul_mem hb0 hb0 hbase hbase
      by_cases hodd : k % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        have hab : SciHi18.MemUpper (a * b) (acc.mul base) := SciHi18.mul_mem ha0 hb0 hacc hbase
        have hrec := sciPowGo_mem f (acc.mul base) (base.mul base) (a * b) (b * b) (k / 2)
          (mul_nonneg ha0 hb0) (mul_nonneg hb0 hb0) hab hbb hhalf
        have heq : a * b ^ k = (a * b) * (b * b) ^ (k / 2) := by
          have hk' : k = 2 * (k / 2) + 1 := by omega
          conv_lhs => rw [hk']
          rw [pow_add, pow_one, pow_mul, mul_pow]; ring
        rwa [heq]
      · have hne : (k % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hrec := sciPowGo_mem f acc (base.mul base) a (b * b) (k / 2)
          ha0 (mul_nonneg hb0 hb0) hacc hbb hhalf
        have heq : a * b ^ k = a * (b * b) ^ (k / 2) := by
          have hk' : k = 2 * (k / 2) := by omega
          conv_lhs => rw [hk']
          rw [pow_mul, sq]
        rwa [heq]

lemma sciPow_mem {x : ℝ} {a : SciHi18} {k : ℕ} (hx0 : 0 ≤ x) (ha : SciHi18.MemUpper x a)
    (hk : k < 65536) : SciHi18.MemUpper (x ^ k) (sciPow a k) := by
  have h := sciPowGo_mem 16 SciHi18.one a 1 x k zero_le_one hx0 SciHi18.one_mem ha (by omega)
  simpa [sciPow] using h

lemma leNatDivPow2_sound {x : ℝ} {a : SciHi18} {e s : ℕ}
    (ha : SciHi18.MemUpper x a) (hok : leNatDivPow2 a e s = true) :
    x ≤ (e : ℝ) / (2 : ℝ) ^ s := by
  have hs_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  unfold leNatDivPow2 at hok
  by_cases hm0 : a.mant ≤ 0
  · have hle : x ≤ 0 := by
      have := ha.2; unfold SciHi18.val at this
      have hm_eq : a.mant = 0 := le_antisymm hm0 ha.1
      rw [hm_eq] at this; simpa using this
    exact hle.trans (div_nonneg (Nat.cast_nonneg e) hs_pos.le)
  · have hm0b : bleInt a.mant 0 = false := by simp [bleInt_eq, hm0]
    simp only [hm0b, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases he0 : 0 ≤ a.exp10
    · have he0b : bleInt 0 a.exp10 = true := by simp [bleInt_eq, he0]
      simp only [he0b, ↓reduceIte, bleInt_eq, decide_eq_true_eq] at hok
      have h1 : (a.mant : ℝ) * (10 : ℝ) ^ a.exp10.toNat * (2 : ℝ) ^ s ≤ (e : ℝ) := by
        have hcast : ((a.mant * pow10Int a.exp10.toNat * ((2 ^ s : ℕ) : Int) : ℤ) : ℝ) ≤ (e : ℝ) := by
          exact_mod_cast hok
        push_cast at hcast; rw [pow10Int_real] at hcast; exact hcast
      have hexp : (10 : ℝ) ^ a.exp10 = (10 : ℝ) ^ a.exp10.toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg he0]
      have hval : a.val * (2 : ℝ) ^ s ≤ (e : ℝ) := by
        unfold SciHi18.val; rw [hexp]; exact h1
      exact ha.2.trans ((le_div_iff₀ hs_pos).mpr hval)
    · have he0b : bleInt 0 a.exp10 = false := by simp [bleInt_eq, he0]
      simp only [he0b, Bool.false_eq_true, ↓reduceIte] at hok
      set k := (-a.exp10).toNat
      have hk_eq : a.exp10 = -(k : ℤ) := by omega
      have h10k_pos : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
      have hval_eq : a.val = (a.mant : ℝ) / (10 : ℝ) ^ k := by
        unfold SciHi18.val; rw [hk_eq, zpow_neg, zpow_natCast, div_eq_mul_inv]
      by_cases hk80 : k ≤ 80
      · have hk80b : Nat.ble k 80 = true := by simp [hk80]
        simp only [hk80b, ↓reduceIte, bleInt_eq, decide_eq_true_eq] at hok
        have h1 : (a.mant : ℝ) * (2 : ℝ) ^ s ≤ (e : ℝ) * (10 : ℝ) ^ k := by
          have hcast : ((a.mant * ((2 ^ s : ℕ) : Int) : ℤ) : ℝ) ≤ (((e : Int) * pow10Int k : ℤ) : ℝ) := by
            exact_mod_cast hok
          push_cast at hcast; rw [pow10Int_real] at hcast; exact hcast
        refine ha.2.trans ?_
        rw [hval_eq, div_le_div_iff₀ h10k_pos hs_pos]
        exact h1
      · have hk80b : Nat.ble k 80 = false := by simp [hk80]
        simp only [hk80b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bleInt_eq, decide_eq_true_eq, Nat.ble_eq] at hok
        obtain ⟨⟨hm_le, he1⟩, hs200⟩ := hok
        have hmR : (a.mant : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) := by
          have hsc : (a.mant : ℝ) ≤ (SCI18_HI : ℝ) := by exact_mod_cast hm_le
          exact hsc.trans_eq (by norm_num [SCI18_HI])
        have hk81 : (10 : ℝ) ^ (81 : ℕ) ≤ (10 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hs_le : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (200 : ℕ) :=
          pow_le_pow_right₀ (by norm_num) hs200
        have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
        have h2_10 : (2 : ℝ) ^ (200 : ℕ) * (10 : ℝ) ^ (19 : ℕ) ≤ (10 : ℝ) ^ (81 : ℕ) := by norm_num
        refine ha.2.trans ?_
        rw [hval_eq, div_le_div_iff₀ h10k_pos hs_pos]
        calc (a.mant : ℝ) * (2 : ℝ) ^ s
            ≤ (10 : ℝ) ^ (19 : ℕ) * (2 : ℝ) ^ (200 : ℕ) :=
              mul_le_mul hmR hs_le hs_pos.le (by positivity)
          _ ≤ (10 : ℝ) ^ (81 : ℕ) := by linarith
          _ ≤ (10 : ℝ) ^ k := hk81
          _ ≤ (e : ℝ) * (10 : ℝ) ^ k := le_mul_of_one_le_left h10k_pos.le heR

lemma invTwoPowSci_mem (s : ℕ) : SciHi18.MemUpper (1 / (2 : ℝ) ^ s) (invTwoPowSci s) := by
  unfold invTwoPowSci
  set p := s / 2 + 20
  have h2posZ : (0 : ℤ) < ((2 ^ s : ℕ) : ℤ) := by positivity
  have h2posR : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have h10posR : (0 : ℝ) < (10 : ℝ) ^ p := by positivity
  apply SciHi18.normPos_mem (by positivity)
  have hcd := self_le_ceilDiv_mul (pow10Int p) h2posZ
  have hcdR : (10 : ℝ) ^ p ≤ (ceilDiv (pow10Int p) ((2 ^ s : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ s := by
    have hcast : (pow10Int p : ℝ) ≤ (ceilDiv (pow10Int p) ((2 ^ s : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ s := by
      exact_mod_cast hcd
    rwa [pow10Int_real] at hcast
  rw [zpow_neg, zpow_natCast, div_eq_mul_inv, one_mul]
  rw [inv_le_iff_one_le_mul₀' h2posR]
  have h1 : (1 : ℝ) ≤ (ceilDiv (pow10Int p) ((2 ^ s : ℕ) : ℤ) : ℝ) * ((10 : ℝ) ^ p)⁻¹ * (2 : ℝ) ^ s := by
    rw [show (ceilDiv (pow10Int p) ((2 ^ s : ℕ) : ℤ) : ℝ) * ((10 : ℝ) ^ p)⁻¹ * (2 : ℝ) ^ s =
        ((ceilDiv (pow10Int p) ((2 ^ s : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ s) / (10 : ℝ) ^ p by ring]
    exact (one_le_div h10posR).mpr hcdR
  linarith

/-! ## 2. Tilted Domination Invariant & Step Soundness -/

/-- Exact rational tilt ratio `num / den`. -/
noncomputable abbrev rRat (num den : ℕ) : ℝ := (num : ℝ) / (den : ℝ)

/-- The packed state `Y` dominates the tilted support-count function of bins `1 .. z` at scale `2 ^ s`,
with slots below `2 ^ b`. -/
def Dom (W n s b num den si z : ℕ) (Y : ℕ × ℕ) : Prop :=
  ∃ yt yf : ℕ → ℕ, Y = (pk W (tab yt n), pk W (tab yf n)) ∧ (∀ k < n, yt k < 2 ^ b ∧ yf k < 2 ^ b) ∧
    ∀ k < n,
      (rRat num den) ^ k * (rosserSupportCount false k (allPrimesOfBins si z) : ℝ) ≤ (yt k : ℝ) / 2 ^ s ∧
      (rRat num den) ^ k * (rosserSupportCount true k (allPrimesOfBins si z) : ℝ) ≤ (yf k : ℝ) / 2 ^ s

lemma mul_le_minCapOrd (side r cost : ℕ) (hr : 1 ≤ r) : r * cost ≤ minCapOrd side r cost := by
  unfold minCapOrd
  split_ifs with h0 h1
  · have : r ≤ 2 * ((r - 1) / 2) + 3 := by omega
    have := Nat.mul_le_mul_right cost this; omega
  · simp only [beq_iff_eq] at h1; subst h1; omega
  · have : r ≤ 2 * ((r - 2) / 2) + 4 := by omega
    have := Nat.mul_le_mul_right cost this; omega

lemma sum_Icc_one_eq_range (F : ℕ → ℝ) : ∀ m, ∑ r ∈ Icc 1 m, F r = ∑ i ∈ range m, F (i + 1)
  | 0 => by simp
  | m + 1 => by rw [Finset.sum_Icc_succ_top (by omega), sum_range_succ, sum_Icc_one_eq_range F m]

lemma sum_range_le_of_tail (F G : ℕ → ℝ) (m L : ℕ) (hG : ∀ i, 0 ≤ G i)
    (h1 : ∀ i < m, i < L → F i ≤ G i) (h2 : ∀ i < m, L ≤ i → F i ≤ 0) :
    ∑ i ∈ range m, F i ≤ ∑ i ∈ range L, G i := by
  calc ∑ i ∈ range m, F i ≤ ∑ i ∈ range m, (if i < L then G i else 0) :=
        sum_le_sum fun i hi => by
          have hi' := mem_range.mp hi
          split_ifs with h
          · exact h1 i hi' h
          · exact h2 i hi' (not_lt.mp h)
    _ = ∑ i ∈ (range m).filter (· < L), G i := (sum_filter _ _).symm
    _ ≤ ∑ i ∈ range L, G i := sum_le_sum_of_subset_of_nonneg
          (fun i hi => mem_range.mpr (mem_filter.mp hi).2) (fun i _ _ => hG i)

lemma initOKGo_sound {W s num den : ℕ} {Y : ℕ × ℕ} (hden : 0 < den) :
    ∀ (rem k0 : ℕ) (p : SciHi18),
      SciHi18.MemUpper ((rRat num den) ^ k0) p →
      initOKGo W s (SciHi18.divNatCeil (SciHi18.ofNat num) den) Y rem k0 p = true →
      ∀ k, k0 ≤ k → k < k0 + rem →
        (rRat num den) ^ k ≤ (slot W Y.1 k : ℝ) / 2 ^ s ∧
        (rRat num den) ^ k ≤ (slot W Y.2 k : ℝ) / 2 ^ s
  | 0, _, _, _, _, _, hk1, hk2 => by omega
  | rem + 1, k0, p, hp, hok, k, hk1, hk2 => by
    unfold initOKGo at hok
    simp only [Bool.and_eq_true] at hok
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
    · exact ⟨leNatDivPow2_sound hp hok.1.1, leNatDivPow2_sound hp hok.1.2⟩
    · have hrSci : SciHi18.MemUpper (rRat num den) (SciHi18.divNatCeil (SciHi18.ofNat num) den) :=
        SciHi18.divNatCeil_mem (Nat.cast_nonneg num) hden (SciHi18.ofNat_mem num)
      have hp' : SciHi18.MemUpper ((rRat num den) ^ (k0 + 1))
          (p.mul (SciHi18.divNatCeil (SciHi18.ofNat num) den)) := by
        rw [pow_succ]
        exact SciHi18.mul_mem (by positivity) (by positivity) hp hrSci
      exact initOKGo_sound hden rem (k0 + 1) _ hp' hok.2 k (by omega) (by omega)

/-- A checked initial state establishes `Dom` at `z = 0`. -/
theorem dom_of_initOK {W n s b num den si : ℕ} (hW : 1 ≤ W) (hbW : b ≤ W) (hden : 0 < den)
    {Y : ℕ × ℕ} (hok : initOK W n s b num den Y = true) :
    Dom W n s b num den si 0 Y := by
  unfold initOK at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨h1lt, h2lt⟩, hfit1⟩, hfit2⟩, hgo⟩ := hok
  have h1 : Y.1 < 2 ^ (W * n) := by
    have hdiv : Y.1 / 2 ^ (W * n) = 0 := by rwa [Nat.shiftRight_eq_div_pow] at h1lt
    exact (Nat.div_eq_zero_iff.mp hdiv).resolve_left (Nat.two_pow_pos _).ne'
  have h2 : Y.2 < 2 ^ (W * n) := by
    have hdiv : Y.2 / 2 ^ (W * n) = 0 := by rwa [Nat.shiftRight_eq_div_pow] at h2lt
    exact (Nat.div_eq_zero_iff.mp hdiv).resolve_left (Nat.two_pow_pos _).ne'
  have hpk1 : pk W (tab (slot W Y.1) n) = Y.1 := pk_tab_slot_eq W n Y.1 h1
  have hpk2 : pk W (tab (slot W Y.2) n) = Y.2 := pk_tab_slot_eq W n Y.2 h2
  have hfb1 := fitsB_spec W n b hW hbW (slot W Y.1) (fun k _ => slot_lt_two_pow W Y.1 k) (hpk1.symm ▸ hfit1)
  have hfb2 := fitsB_spec W n b hW hbW (slot W Y.2) (fun k _ => slot_lt_two_pow W Y.2 k) (hpk2.symm ▸ hfit2)
  have hinit := initOKGo_sound hden n 0 SciHi18.one (by simpa using SciHi18.one_mem) hgo
  refine ⟨slot W Y.1, slot W Y.2, Prod.ext hpk1.symm hpk2.symm, fun k hk => ⟨hfb1 k hk, hfb2 k hk⟩, ?_⟩
  intro k hk
  have hk_bd := hinit k (Nat.zero_le k) (by simpa using hk)
  simpa [allPrimesOfBins, rosserSupportCount] using hk_bd

lemma binOKLoop_sound {s num den j : ℕ} (hden : 0 < den) (hj65 : j < 65536) :
    ∀ (cs : List SciHi18) (E : List ℕ) (r0 : ℕ) (rp : SciHi18),
      SciHi18.MemUpper ((rRat num den) ^ (r0 * j)) rp →
      binOKLoop s (sciPow (SciHi18.divNatCeil (SciHi18.ofNat num) den) j) cs E rp = true →
      ∀ i < cs.length, ∀ x : ℝ, 0 ≤ x → SciHi18.MemUpper x (cs.getD i SciHi18.zero) →
        x * (rRat num den) ^ ((r0 + i) * j) ≤ (E.getD i 0 : ℝ) / 2 ^ s
  | [], _, _, _, _, _, i, hi, _, _, _ => by simp at hi
  | _ :: _, [], _, _, _, hok, _, _, _, _, _ => by simp [binOKLoop] at hok
  | c :: cs, e :: es, r0, rp, hrp, hok, i, hi, x, hx0, hx => by
    unfold binOKLoop at hok
    simp only [Bool.and_eq_true] at hok
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at hx ⊢
      have hmul : SciHi18.MemUpper (x * (rRat num den) ^ (r0 * j)) (c.mul rp) :=
        SciHi18.mul_mem hx0 (by positivity) hx hrp
      simpa [Nat.add_zero] using leNatDivPow2_sound hmul hok.1
    | succ i' =>
      simp only [List.getD_cons_succ] at hx ⊢
      have hrSci : SciHi18.MemUpper (rRat num den) (SciHi18.divNatCeil (SciHi18.ofNat num) den) :=
        SciHi18.divNatCeil_mem (Nat.cast_nonneg num) hden (SciHi18.ofNat_mem num)
      have hrJ : SciHi18.MemUpper ((rRat num den) ^ j)
          (sciPow (SciHi18.divNatCeil (SciHi18.ofNat num) den) j) :=
        sciPow_mem (by positivity) hrSci hj65
      have hrp' : SciHi18.MemUpper ((rRat num den) ^ ((r0 + 1) * j))
          (rp.mul (sciPow (SciHi18.divNatCeil (SciHi18.ofNat num) den) j)) := by
        rw [show (r0 + 1) * j = r0 * j + j by ring, pow_add]
        exact SciHi18.mul_mem (by positivity) (by positivity) hrp hrJ
      have hrec := binOKLoop_sound hden hj65 cs es (r0 + 1) _ hrp' hok.2 i' (by simp at hi; omega) x hx0 hx
      simpa [show r0 + (i' + 1) = r0 + 1 + i' by omega] using hrec

private lemma src_tilted_le {s side i num den m : ℕ} {l : List (ℕ × ℕ)} {yt yf : ℕ → ℕ}
    (hs01 : side = 0 ∨ side = 1)
    (h : (rRat num den) ^ m * (rosserSupportCount false m l : ℝ) ≤ (yt m : ℝ) / 2 ^ s ∧
         (rRat num den) ^ m * (rosserSupportCount true m l : ℝ) ≤ (yf m : ℝ) / 2 ^ s) :
    (rRat num den) ^ m *
      (rosserSupportCount (if side = 0 then decide ((i + 1) % 2 = 1) else decide ((i + 1) % 2 = 0)) m l : ℝ) ≤
      (srcS side i yt yf m : ℝ) / 2 ^ s := by
  unfold srcS
  rcases hs01 with rfl | rfl
  · rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · have e : (i + 1) % 2 = 1 := by omega
      simp only [e, h0, ↓reduceIte, decide_true]; exact h.2
    · have e : ¬ (i + 1) % 2 = 1 := by omega
      have e' : ¬ i % 2 = 0 := by omega
      simp only [e, e', ↓reduceIte, decide_false]; exact h.1
  · rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · have e : ¬ (i + 1) % 2 = 0 := by omega
      simp only [e, h0, ↓reduceIte, decide_false, Nat.one_ne_zero]; exact h.1
    · have e : (i + 1) % 2 = 0 := by omega
      have e' : ¬ i % 2 = 0 := by omega
      simp only [e, e', ↓reduceIte, decide_true, Nat.one_ne_zero]; exact h.2

/-- One valid bin step preserves tilted domination. -/
theorem step_dom {bins18 : ℕ → PrimeBin18} {si cap num den j : ℕ} (W n s b : ℕ)
    (hW : 1 ≤ W) (hsW : s ≤ W) (hbW : b ≤ W) (hn : n = cap + 1) (hden : 0 < den)
    (hj : 1 ≤ j) (hj65 : j < 65536) (hbv : PrimeBin18Valid si j (bins18 j))
    (E : List ℕ) (hbok : binOK bins18 s cap num den j E = true)
    (Y : ℕ × ℕ) (hD : Dom W n s b num den si (j - 1) Y)
    (hstep : match E with
      | [] => true
      | _ => okC W s b E && fitsB W n b (stepC W n s j E Y).1 && fitsB W n b (stepC W n s j E Y).2) :
    Dom W n s b num den si j (if E.isEmpty then Y else stepC W n s j E Y) := by
  set L := binPrimeList si j
  set rest := allPrimesOfBins si (j - 1)
  have hall : allPrimesOfBins si j = L ++ rest := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩; rfl
  have hL_len : L.length = (oddPrimesInBin (binLo si j) (binHi si j)).card := by
    unfold L binPrimeList; rw [List.length_map, Finset.length_sort]
  have hblk := rosserWeighted_block_eq (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (by omega : 0 < j) L rest (fun q hq => (mem_binPrimeList_iff.mp hq).2)
  have hcs_snd : ∀ r, 1 ≤ r → r ≤ cap / j →
      SciHi18.MemUpper (Nat.choose L.length r : ℝ)
        ((binCountCoeffs18 (bins18 j) (cap / j)).getD (r - 1) SciHi18.zero) := by
    intro r hr1 hr2; rw [hL_len]; exact binCountCoeffs18_sound hbv r hr1 hr2
  have hrsc_eq : ∀ side k l, (rosserSupportCount side k l : ℝ) =
      rosserWeightedCount (fun _ => 1) (fun _ => 1) side k l := fun side k l =>
    (rosserWeightedCount_one_eq_supportCount side k l).symm
  cases E with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte]
    unfold binOK at hbok; dsimp only at hbok
    have hcs_empty : (binCountCoeffs18 (bins18 j) (cap / j)).isEmpty = true := by
      split_ifs at hbok with he
      · exact he
      · simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_nil] at hbok
        have hlen0 : (binCountCoeffs18 (bins18 j) (cap / j)).length = 0 := hbok.1.symm
        cases hcs : binCountCoeffs18 (bins18 j) (cap / j) with
        | nil => rfl
        | cons _ _ => simp [hcs] at hlen0
    have hch0 : ∀ r, 1 ≤ r → r ≤ cap / j → (Nat.choose L.length r : ℝ) = 0 := by
      intro r hr1 hr2
      have hm := hcs_snd r hr1 hr2
      have hnil : binCountCoeffs18 (bins18 j) (cap / j) = [] := List.isEmpty_iff.mp hcs_empty
      rw [hnil, List.getD_nil] at hm
      exact le_antisymm (by simpa [SciHi18.MemUpper, SciHi18.zero_val] using hm.2) (Nat.cast_nonneg _)
    obtain ⟨yt, yf, rfl, hy, hT⟩ := hD
    refine ⟨yt, yf, rfl, hy, fun k hk => ?_⟩
    have hkc : k / j ≤ cap / j := Nat.div_le_div_right (by omega)
    have h0 : rosserSupportCount false k (allPrimesOfBins si j) =
        rosserSupportCount false k rest := by
      have hR : (rosserSupportCount false k (allPrimesOfBins si j) : ℝ) =
          (rosserSupportCount false k rest : ℝ) := by
        rw [hall, hrsc_eq, hrsc_eq, hblk.1 k]
        have hz : ∑ r ∈ Icc 1 (k / j), (Nat.choose L.length r : ℝ) *
            (if minCapOrd 0 r j ≤ k then rosserWeightedCount (fun _ => 1) (fun _ => 1) (decide (r % 2 = 1)) (k - r * j) rest else 0) = 0 :=
          Finset.sum_eq_zero fun r hr => by
            have hr1 := (Finset.mem_Icc.mp hr).1
            have hr2 := (Finset.mem_Icc.mp hr).2
            rw [hch0 r hr1 (hr2.trans hkc), zero_mul]
        linarith
      exact_mod_cast hR
    have h1 : rosserSupportCount true k (allPrimesOfBins si j) =
        rosserSupportCount true k rest := by
      have hR : (rosserSupportCount true k (allPrimesOfBins si j) : ℝ) =
          (rosserSupportCount true k rest : ℝ) := by
        rw [hall, hrsc_eq, hrsc_eq, hblk.2.1 k]
        have hz : ∑ r ∈ Icc 1 (k / j), (Nat.choose L.length r : ℝ) *
            (if minCapOrd 1 r j ≤ k then rosserWeightedCount (fun _ => 1) (fun _ => 1) (decide (r % 2 = 0)) (k - r * j) rest else 0) = 0 :=
          Finset.sum_eq_zero fun r hr => by
            have hr1 := (Finset.mem_Icc.mp hr).1
            have hr2 := (Finset.mem_Icc.mp hr).2
            rw [hch0 r hr1 (hr2.trans hkc), zero_mul]
        linarith
      exact_mod_cast hR
    rw [h0, h1]; exact hT k hk
  | cons e0 es =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    set E := e0 :: es
    simp only [Bool.and_eq_true] at hstep
    obtain ⟨⟨hok, hfit1⟩, hfit2⟩ := hstep
    unfold binOK at hbok; dsimp only at hbok
    have hcs_ne : (binCountCoeffs18 (bins18 j) (cap / j)).isEmpty = false := by
      cases hcs : binCountCoeffs18 (bins18 j) (cap / j) with
      | nil => simp [hcs, E] at hbok
      | cons _ _ => rfl
    rw [ite_eq_right (by simp [hcs_ne])] at hbok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbok
    obtain ⟨hlenE, hloop⟩ := hbok
    have hrSci : SciHi18.MemUpper (rRat num den) (SciHi18.divNatCeil (SciHi18.ofNat num) den) :=
      SciHi18.divNatCeil_mem (Nat.cast_nonneg num) hden (SciHi18.ofNat_mem num)
    have hrJ : SciHi18.MemUpper ((rRat num den) ^ (1 * j))
        (sciPow (SciHi18.divNatCeil (SciHi18.ofNat num) den) j) := by
      simpa using sciPow_mem (by positivity) hrSci hj65
    have hE_bound : ∀ i < E.length,
        (Nat.choose L.length (i + 1) : ℝ) * (rRat num den) ^ ((i + 1) * j) ≤ (E.getD i 0 : ℝ) / 2 ^ s := by
      intro i hi
      have hi_cs : i < (binCountCoeffs18 (bins18 j) (cap / j)).length := hlenE ▸ hi
      have hlen_le := binCountCoeffs18_len_le (bins18 j) (cap / j)
      have hmem := hcs_snd (i + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hmem
      have h := binOKLoop_sound hden hj65 _ E 1 _ hrJ hloop i hi_cs _ (Nat.cast_nonneg _) hmem
      simpa [Nat.add_comm 1 i] using h
    obtain ⟨yt, yf, rfl, hy, hT⟩ := hD
    obtain ⟨hst, hlt⟩ := stepC_spec W n s b j hW hsW hbW E hok yt yf hy
    rw [hst] at hfit1 hfit2 ⊢
    refine ⟨outC s 0 j E yt yf, outC s 1 j E yt yf, rfl,
      fun k hk => ⟨fitsB_spec W n b hW hbW _ (hlt 0) hfit1 k hk,
        fitsB_spec W n b hW hbW _ (hlt 1) hfit2 k hk⟩, ?_⟩
    have hs_pos : (0 : ℝ) < 2 ^ s := by positivity
    have hside : ∀ (side : ℕ), (side = 0 ∨ side = 1) → ∀ k < n,
        (rRat num den) ^ k * (rosserSupportCount (decide (side = 1)) k (allPrimesOfBins si j) : ℝ) ≤
          (outC s side j E yt yf k : ℝ) / 2 ^ s := by
      intro side hs01 k hk
      have hnum : (rRat num den) ^ k * (rosserSupportCount (decide (side = 1)) k (allPrimesOfBins si j) : ℝ) ≤
          (numCS s side j E yt yf k : ℝ) / 2 ^ s / 2 ^ s := by
        rw [hall, hrsc_eq]
        have hkc : k / j ≤ cap / j := Nat.div_le_div_right (by omega)
        have hrec_eq : rosserWeightedCount (fun _ => 1) (fun _ => 1) (decide (side = 1)) k (L ++ rest) =
            (rosserSupportCount (decide (side = 1)) k rest : ℝ) +
            ∑ r ∈ Icc 1 (k / j), (Nat.choose L.length r : ℝ) *
              (if minCapOrd side r j ≤ k then
                (rosserSupportCount (if side = 0 then decide (r % 2 = 1) else decide (r % 2 = 0)) (k - r * j) rest : ℝ)
              else 0) := by
          rcases hs01 with rfl | rfl
          · simp only [Nat.zero_ne_one, decide_false, ↓reduceIte, hblk.1 k, rosserWeightedCount_one_eq_supportCount]
          · simp only [decide_true, Nat.one_ne_zero, ↓reduceIte, hblk.2.1 k, rosserWeightedCount_one_eq_supportCount]
        rw [hrec_eq, mul_add, mul_sum, sum_Icc_one_eq_range]
        unfold numCS
        push_cast
        rw [add_div, add_div, sum_div, sum_div]
        apply add_le_add
        · unfold ysel
          rw [mul_div_assoc, div_self hs_pos.ne', mul_one]
          rcases hs01 with rfl | rfl
          · simpa using (hT k hk).1
          · simpa using (hT k hk).2
        · refine sum_range_le_of_tail _ _ (k / j) E.length (fun i => by positivity) ?_ ?_
          · intro i hi hiL
            have hE_i := hE_bound i hiL
            by_cases hmc : minCapOrd side (i + 1) j ≤ k
            · have hrc : (i + 1) * j ≤ k := (mul_le_minCapOrd side (i + 1) j (by omega)).trans hmc
              simp only [hmc, ↓reduceIte]
              have hsrc := src_tilted_le (s := s) (side := side) (i := i) (num := num) (den := den)
                (m := k - (i + 1) * j) (l := rest) (yt := yt) (yf := yf) hs01 (hT _ (by omega))
              have hpow : (rRat num den) ^ k = (rRat num den) ^ ((i + 1) * j) * (rRat num den) ^ (k - (i + 1) * j) := by
                rw [← pow_add, Nat.add_sub_of_le hrc]
              have hterm : (termS side j E yt yf i k : ℝ) =
                  (E.getD i 0 : ℝ) * (srcS side i yt yf (k - (i + 1) * j) : ℝ) := by
                unfold termS shiftF; simp [hmc, hrc]
              rw [hterm, hpow]
              have hA0 : 0 ≤ (rRat num den) ^ (k - (i + 1) * j) *
                  (rosserSupportCount (if side = 0 then decide ((i + 1) % 2 = 1) else decide ((i + 1) % 2 = 0))
                    (k - (i + 1) * j) rest : ℝ) := by positivity
              have hB0 : 0 ≤ (Nat.choose L.length (i + 1) : ℝ) * (rRat num den) ^ ((i + 1) * j) := by positivity
              calc (rRat num den) ^ ((i + 1) * j) * (rRat num den) ^ (k - (i + 1) * j) *
                    ((Nat.choose L.length (i + 1) : ℝ) *
                      (rosserSupportCount (if side = 0 then decide ((i + 1) % 2 = 1) else decide ((i + 1) % 2 = 0))
                        (k - (i + 1) * j) rest : ℝ))
                  = ((Nat.choose L.length (i + 1) : ℝ) * (rRat num den) ^ ((i + 1) * j)) *
                    ((rRat num den) ^ (k - (i + 1) * j) *
                      (rosserSupportCount (if side = 0 then decide ((i + 1) % 2 = 1) else decide ((i + 1) % 2 = 0))
                        (k - (i + 1) * j) rest : ℝ)) := by ring
                _ ≤ ((E.getD i 0 : ℝ) / 2 ^ s) * ((srcS side i yt yf (k - (i + 1) * j) : ℝ) / 2 ^ s) :=
                    mul_le_mul hE_i hsrc hA0 (by positivity)
                _ = (E.getD i 0 : ℝ) * (srcS side i yt yf (k - (i + 1) * j) : ℝ) / 2 ^ s / 2 ^ s := by ring
            · simp only [hmc, ↓reduceIte, mul_zero]; positivity
          · intro i hi hiL
            have hm := hcs_snd (i + 1) (by omega) (by omega)
            simp only [Nat.add_sub_cancel] at hm
            rw [List.getD_eq_default _ _ (by omega)] at hm
            have h0 : (Nat.choose L.length (i + 1) : ℝ) = 0 :=
              le_antisymm (by simpa [SciHi18.MemUpper, SciHi18.zero_val] using hm.2) (Nat.cast_nonneg _)
            rw [h0, zero_mul, mul_zero]
      have hceil : (numCS s side j E yt yf k : ℝ) / 2 ^ s ≤ (outC s side j E yt yf k : ℝ) :=
        div_le_ceilF s (numCS s side j E yt yf) k
      exact hnum.trans (div_le_div_of_nonneg_right hceil hs_pos.le)
    intro k hk
    exact ⟨by simpa using hside 0 (Or.inl rfl) k hk, by simpa using hside 1 (Or.inr rfl) k hk⟩

/-- A checked run of bins preserves tilted domination. -/
theorem runC_dom {bins18 : ℕ → PrimeBin18} {si cap num den : ℕ} (W n s b : ℕ)
    (hW : 1 ≤ W) (hsW : s ≤ W) (hbW : b ≤ W) (hn : n = cap + 1) (hden : 0 < den) :
    ∀ (bs : List (List ℕ)) (j : ℕ) (Y Y' : ℕ × ℕ),
      1 ≤ j → j + bs.length ≤ 65536 →
      (∀ i, j ≤ i → i < j + bs.length → PrimeBin18Valid si i (bins18 i)) →
      binsOK bins18 s cap num den j bs = true →
      runC W n s b j bs Y = some Y' →
      Dom W n s b num den si (j - 1) Y →
      Dom W n s b num den si (j - 1 + bs.length) Y'
  | [], j, Y, Y', _, _, _, _, hr, hD => by
    simp only [runC, Option.some.injEq] at hr; subst hr; simpa using hD
  | E :: bs, j, Y, Y', hj, hj65, hv, hb, hr, hD => by
    simp only [binsOK, Bool.and_eq_true] at hb
    have hvj : PrimeBin18Valid si j (bins18 j) := hv j le_rfl (by simp)
    have hv' : ∀ i, j + 1 ≤ i → i < j + 1 + bs.length → PrimeBin18Valid si i (bins18 i) :=
      fun i h1 h2 => hv i (by omega) (by simp at h2 ⊢; omega)
    have hj65' : j + 1 + bs.length ≤ 65536 := by simp at hj65 ⊢; omega
    have hadd : j - 1 + (E :: bs).length = j + 1 - 1 + bs.length := by simp; omega
    rw [hadd]
    cases E with
    | nil =>
      simp only [runC] at hr
      have hstep := step_dom (bins18 := bins18) (si := si) (cap := cap) (num := num) (den := den)
        (j := j) W n s b hW hsW hbW hn hden hj (by simp at hj65; omega) hvj [] hb.1 Y hD rfl
      simp only [List.isEmpty_nil, ↓reduceIte] at hstep
      exact runC_dom W n s b hW hsW hbW hn hden bs (j + 1) Y Y' (by omega) hj65' hv' hb.2 hr
        (by simpa using hstep)
    | cons e0 es =>
      simp only [runC] at hr
      split_ifs at hr with hc
      have hstep := step_dom (bins18 := bins18) (si := si) (cap := cap) (num := num) (den := den)
        (j := j) W n s b hW hsW hbW hn hden hj (by simp at hj65; omega) hvj (e0 :: es) hb.1 Y hD hc
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hstep
      exact runC_dom W n s b hW hsW hbW hn hden bs (j + 1) _ Y' (by omega) hj65' hv' hb.2 hr
        (by simpa using hstep)

/-! ## 3. Decoding Tilted States to `CountRowsOK` -/

lemma rowOfGo_length (W : ℕ) (invR : SciHi18) (x : ℕ) :
    ∀ (rem k0 : ℕ) (p : SciHi18), (rowOfGo W invR x rem k0 p).length = rem
  | 0, _, _ => rfl
  | rem + 1, k0, p => by simp [rowOfGo, rowOfGo_length W invR x rem]

lemma rowOfGo_getD (W : ℕ) (invR : SciHi18) (x : ℕ) {num den : ℕ} (hnum : 0 < num)
    (hinvR : SciHi18.MemUpper ((den : ℝ) / (num : ℝ)) invR) :
    ∀ (rem k0 : ℕ) (p : SciHi18) (c : ℝ),
      0 ≤ c → SciHi18.MemUpper (c * ((den : ℝ) / (num : ℝ)) ^ k0) p →
      ∀ t < rem,
        SciHi18.MemUpper ((slot W x (k0 + t) : ℝ) * c * ((den : ℝ) / (num : ℝ)) ^ (k0 + t))
          ((rowOfGo W invR x rem k0 p).getD t SciHi18.zero)
  | 0, _, _, _, _, _, t, ht => by omega
  | rem + 1, k0, p, c, hc0, hp, t, ht => by
    cases t with
    | zero =>
      simp only [rowOfGo, List.getD_cons_zero, Nat.add_zero]
      have hmul := SciHi18.mul_mem (Nat.cast_nonneg _) (by positivity)
        (SciHi18.ofNat_mem (slot W x k0)) hp
      simpa [mul_assoc] using hmul
    | succ t' =>
      simp only [rowOfGo, List.getD_cons_succ]
      have hp' : SciHi18.MemUpper (c * ((den : ℝ) / (num : ℝ)) ^ (k0 + 1)) (p.mul invR) := by
        rw [pow_succ, ← mul_assoc]
        exact SciHi18.mul_mem (by positivity) (by positivity) hp hinvR
      have hrec := rowOfGo_getD W invR x hnum hinvR rem (k0 + 1) (p.mul invR) c hc0 hp' t' (by omega)
      simpa [show k0 + (t' + 1) = k0 + 1 + t' by omega] using hrec

/-- Decoding a dominating tilted state gives certified `SciHi18` support-count rows. -/
theorem rows_of_dom {W n s b num den si z cap : ℕ} (hbW : b ≤ W) (hn : n = cap + 1)
    (hnum : 0 < num) (hden : 0 < den)
    {Y : ℕ × ℕ} (hD : Dom W n s b num den si z Y) :
    (rowsOf W n s num den Y).1.length = cap + 1 ∧ (rowsOf W n s num den Y).2.length = cap + 1 ∧
    (∀ k ≤ cap, SciHi18.MemUpper (rosserSupportCount false k (allPrimesOfBins si z) : ℝ)
      ((rowsOf W n s num den Y).1.getD k SciHi18.zero)) ∧
    (∀ k ≤ cap, SciHi18.MemUpper (rosserSupportCount true k (allPrimesOfBins si z) : ℝ)
      ((rowsOf W n s num den Y).2.getD k SciHi18.zero)) := by
  obtain ⟨yt, yf, rfl, hy, hT⟩ := hD
  have hbw : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hbW
  have hinvR : SciHi18.MemUpper ((den : ℝ) / (num : ℝ)) (SciHi18.divNatCeil (SciHi18.ofNat den) num) :=
    SciHi18.divNatCeil_mem (Nat.cast_nonneg den) hnum (SciHi18.ofNat_mem den)
  have hnum_pos : (0 : ℝ) < (num : ℝ) := by exact_mod_cast hnum
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hcancel : ∀ k, (rRat num den) ^ k * ((den : ℝ) / (num : ℝ)) ^ k = 1 := fun k => by
    rw [← mul_pow]; unfold rRat; field_simp [hnum_pos.ne', hden_pos.ne']; rw [one_pow]
  subst hn
  have key : ∀ (y : ℕ → ℕ), (∀ k < cap + 1, y k < 2 ^ b) →
      ∀ (C : ℕ → ℕ), (∀ k < cap + 1, (rRat num den) ^ k * (C k : ℝ) ≤ (y k : ℝ) / 2 ^ s) →
      (rowOf W (cap + 1) s num den (pk W (tab y (cap + 1)))).length = cap + 1 ∧
      ∀ k ≤ cap, SciHi18.MemUpper (C k : ℝ)
        ((rowOf W (cap + 1) s num den (pk W (tab y (cap + 1)))).getD k SciHi18.zero) := by
    intro y hyb C hCy
    refine ⟨by unfold rowOf; simp [rowOfGo_length], fun k hk => ?_⟩
    have hkn : k < cap + 1 := by omega
    have hslot : ∀ j < cap + 1, slot W (pk W (tab y (cap + 1))) j = y j := fun j hj =>
      pk_tab_slot W y (cap + 1) (fun k' hk' => lt_of_lt_of_le (hyb k' hk') hbw) j hj
    cases k with
    | zero =>
      simp only [rowOf, List.getD_cons_zero, hslot 0 (Nat.zero_lt_succ cap)]
      have hCy0 : (C 0 : ℝ) ≤ (y 0 : ℝ) / (2 : ℝ) ^ s := by
        simpa [pow_zero, one_mul] using hCy 0 (Nat.zero_lt_succ cap)
      by_cases hy0 : y 0 = 2 ^ s
      · simp only [hy0, beq_self_eq_true, ↓reduceIte]
        have hle1 : (C 0 : ℝ) ≤ 1 := by
          rw [hy0, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity : (2 : ℝ) ^ s ≠ 0)] at hCy0
          exact hCy0
        exact ⟨SciHi18.one_mem.1, hle1.trans SciHi18.one_mem.2⟩
      · simp only [beq_false_of_ne hy0, Bool.false_eq_true, ↓reduceIte]
        have hmem := SciHi18.mul_mem (Nat.cast_nonneg (y 0)) (by positivity)
          (SciHi18.ofNat_mem (y 0)) (invTwoPowSci_mem s)
        exact ⟨hmem.1, (by simpa [div_eq_mul_inv] using hCy0 : (C 0 : ℝ) ≤ (y 0 : ℝ) * (1 / (2 : ℝ) ^ s)).trans hmem.2⟩
    | succ k' =>
      simp only [rowOf, List.getD_cons_succ]
      have hp1 : SciHi18.MemUpper ((1 / (2 : ℝ) ^ s) * ((den : ℝ) / (num : ℝ)) ^ 1)
          ((invTwoPowSci s).mul (SciHi18.divNatCeil (SciHi18.ofNat den) num)) := by
        simpa [pow_one] using SciHi18.mul_mem (by positivity) (by positivity) (invTwoPowSci_mem s) hinvR
      have hmem := rowOfGo_getD W _ (pk W (tab y (cap + 1))) hnum hinvR cap 1 _ (1 / (2 : ℝ) ^ s)
        (by positivity) hp1 k' (by omega)
      have hk1 : 1 + k' = k' + 1 := by omega
      rw [hk1, hslot (k' + 1) hkn] at hmem
      refine ⟨hmem.1, ?_⟩
      have hle : (C (k' + 1) : ℝ) ≤ (y (k' + 1) : ℝ) * (1 / (2 : ℝ) ^ s) * ((den : ℝ) / (num : ℝ)) ^ (k' + 1) := by
        have h1 := mul_le_mul_of_nonneg_right (hCy (k' + 1) hkn) (by positivity : (0 : ℝ) ≤ ((den : ℝ) / (num : ℝ)) ^ (k' + 1))
        have h2 : (rRat num den) ^ (k' + 1) * (C (k' + 1) : ℝ) * ((den : ℝ) / (num : ℝ)) ^ (k' + 1) = (C (k' + 1) : ℝ) := by
          rw [mul_right_comm, hcancel (k' + 1), one_mul]
        rw [h2] at h1
        linarith [show (y (k' + 1) : ℝ) / 2 ^ s * ((den : ℝ) / (num : ℝ)) ^ (k' + 1) =
          (y (k' + 1) : ℝ) * (1 / (2 : ℝ) ^ s) * ((den : ℝ) / (num : ℝ)) ^ (k' + 1) by ring]
      exact hle.trans hmem.2
  have h1 := key yt (fun k hk => (hy k hk).1) (fun k => rosserSupportCount false k (allPrimesOfBins si z))
    (fun k hk => (hT k hk).1)
  have h2 := key yf (fun k hk => (hy k hk).2) (fun k => rosserSupportCount true k (allPrimesOfBins si z))
    (fun k hk => (hT k hk).2)
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

/-! ## 4. Certificate Interface (`PackedCountOK`) -/

/-- For valid bins `1 .. z`, the packed state dominates the tilted support-count function. -/
def PackedCountOK (bins18 : ℕ → PrimeBin18) (W n s b num den si z : ℕ) (Y : ℕ × ℕ) : Prop :=
  0 < si → (∀ j, 1 ≤ j → j ≤ z → PrimeBin18Valid si j (bins18 j)) → Dom W n s b num den si z Y

theorem packedCountOK_init {bins18 : ℕ → PrimeBin18} {W n s b num den si : ℕ}
    (hW : 1 ≤ W) (hbW : b ≤ W) (hden : 0 < den)
    {Y : ℕ × ℕ} (hok : initOK W n s b num den Y = true) :
    PackedCountOK bins18 W n s b num den si 0 Y :=
  fun _ _ => dom_of_initOK hW hbW hden hok

theorem packedCountOK_run {bins18 : ℕ → PrimeBin18} {si cap num den : ℕ} {W n s b : ℕ}
    (hW : 1 ≤ W) (hsW : s ≤ W) (hbW : b ≤ W) (hn : n = cap + 1) (hden : 0 < den)
    {z z' : ℕ} {bs : List (List ℕ)} {Y Y' : ℕ × ℕ}
    (hz : z + bs.length = z') (hz65 : z' < 65536)
    (hb : binsOK bins18 s cap num den (z + 1) bs = true)
    (hr : runC W n s b (z + 1) bs Y = some Y')
    (h : PackedCountOK bins18 W n s b num den si z Y) :
    PackedCountOK bins18 W n s b num den si z' Y' := by
  intro hsi hv
  have hD := h hsi (fun j h1 h2 => hv j h1 (by omega))
  have := runC_dom W n s b hW hsW hbW hn hden bs (z + 1) Y Y' (by omega) (by omega)
    (fun i h1 h2 => hv i (by omega) (by omega)) hb hr (by simpa using hD)
  rw [show z + 1 - 1 + bs.length = z' by omega] at this
  exact this

theorem countRowsOK_of_packed {bins18 : ℕ → PrimeBin18} {si z cap num den : ℕ} {W n s b : ℕ}
    (hbW : b ≤ W) (hn : n = cap + 1) (hnum : 0 < num) (hden : 0 < den)
    {Y : ℕ × ℕ} (h : PackedCountOK bins18 W n s b num den si z Y) :
    CountRowsOK bins18 si z cap (rowsOf W n s num den Y) :=
  fun hsi hv => rows_of_dom hbW hn hnum hden (h hsi hv)

theorem binsOK_drop {bins18 : ℕ → PrimeBin18} {s cap num den : ℕ} :
    ∀ (bs : List (List ℕ)) (j z : ℕ), binsOK bins18 s cap num den j bs = true →
      binsOK bins18 s cap num den (j + z) (bs.drop z) = true
  | [], j, z, _ => by simp [binsOK]
  | _ :: bs, j, 0, h => by simpa using h
  | _ :: bs, j, z + 1, h => by
    simp only [binsOK, Bool.and_eq_true] at h
    have := binsOK_drop bs (j + 1) z h.2
    simpa [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm 1 z] using this

theorem binsOK_take {bins18 : ℕ → PrimeBin18} {s cap num den : ℕ} :
    ∀ (bs : List (List ℕ)) (j d : ℕ), binsOK bins18 s cap num den j bs = true →
      binsOK bins18 s cap num den j (bs.take d) = true
  | [], j, d, _ => by simp [binsOK]
  | _ :: bs, j, 0, _ => by simp [binsOK]
  | _ :: bs, j, d + 1, h => by
    simp only [binsOK, Bool.and_eq_true] at h
    simp only [List.take_succ_cons, binsOK, Bool.and_eq_true]
    exact ⟨h.1, binsOK_take bs (j + 1) d h.2⟩

/-- A slice `z + 1 .. z + d` of a valid bin list from `1`. -/
theorem binsOK_slice {bins18 : ℕ → PrimeBin18} {s cap num den : ℕ} {bs : List (List ℕ)}
    (h : binsOK bins18 s cap num den 1 bs = true) (z d : ℕ) :
    binsOK bins18 s cap num den (z + 1) ((bs.drop z).take d) = true := by
  have := binsOK_take _ _ d (binsOK_drop bs 1 z h)
  rwa [Nat.add_comm 1 z] at this

/-- One sweep step: from a certified state at `z`, the checked run of the slice gives a
certified state at `z'`. -/
theorem packedCountOK_slice {bins18 : ℕ → PrimeBin18} {si cap num den : ℕ} {W n s b : ℕ}
    (hW : 1 ≤ W) (hsW : s ≤ W) (hbW : b ≤ W) (hn : n = cap + 1) (hden : 0 < den)
    {bs : List (List ℕ)} (hbs : binsOK bins18 s cap num den 1 bs = true)
    {z z' : ℕ} (hzz : z ≤ z') (hz' : z' ≤ bs.length) (hz65 : z' < 65536) {Y Y' : ℕ × ℕ}
    (hr : runC W n s b (z + 1) ((bs.drop z).take (z' - z)) Y = some Y')
    (h : PackedCountOK bins18 W n s b num den si z Y) :
    PackedCountOK bins18 W n s b num den si z' Y' :=
  packedCountOK_run hW hsW hbW hn hden (by simp; omega) hz65 (binsOK_slice hbs z (z' - z)) hr h

end BuchstabSwitchingK2.FiniteSlabs.PackedCount
