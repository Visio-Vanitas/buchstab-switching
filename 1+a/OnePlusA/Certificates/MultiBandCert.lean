import OnePlusA.Sieve.MultiBandSieve
import OnePlusA.Certificates.Soundness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pure-Kernel Multi-Band Weight & Target Exponent Certificates (`1.705` / `1.685` / `1.6795`)

1. Symbolic reduction lemmas `evalMultiBandWeight_singleVec` and `evalMultiBandWeight_pairVec`
   collapsing `O(M^3)` sums on `Ω ≤ 2` basis vectors to closed-form `O(R)` expressions.
2. Computable pure-`Bool` checker `checkMultiBand12Fast` and soundness theorem
   `checkMultiBand12Fast_sound` (pure-kernel decide only).
3. Concrete 22-band `10^9`-scaled weight configuration `peer22BandCfg` (`MultiBandConfig 1 22`)
   verified across all 22 singletons and 253 unordered pairs (`peer22BandCfg_valid`).
4. Certified `D1aTargetCert` records for Tier L1 (`1.705`), Tier L2c (`1.685`), and Tier L4 (`1.6795`).
-/

namespace OnePlusA

open Classical

private lemma ite_pos {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private lemma ite_neg {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

private lemma sum_pairVec {M : ℕ} (i j : Fin M) :
    (∑ b : Fin M, pairVec i j b) = 2 := by
  unfold pairVec
  rw [Finset.sum_add_distrib]
  have hs : ∀ k : Fin M, (∑ b : Fin M, singleVec k b) = 1 := fun k => by simp [singleVec]
  rw [hs i, hs j]

private lemma choose_two_eq_zero_of_le_one {n : ℕ} (h : n ≤ 1) : Nat.choose n 2 = 0 :=
  Nat.choose_eq_zero_of_lt (by omega)

private lemma choose_three_eq_zero_of_le_two {n : ℕ} (h : n ≤ 2) : Nat.choose n 3 = 0 :=
  Nat.choose_eq_zero_of_lt (by omega)

private lemma add_le_sum_two {M : ℕ} (c : Fin M → ℕ) {a b : Fin M} (hab : a ≠ b) :
    c a + c b ≤ ∑ x : Fin M, c x := by
  have hsub : ({a, b} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
  have hle : (∑ x ∈ ({a, b} : Finset (Fin M)), c x) ≤ ∑ x ∈ Finset.univ, c x :=
    Finset.sum_le_sum_of_subset (f := c) hsub
  rwa [Finset.sum_pair hab] at hle

private lemma add_le_sum_three {M : ℕ} (c : Fin M → ℕ) {a b d : Fin M}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    c a + c b + c d ≤ ∑ x : Fin M, c x := by
  have hsub : ({a, b, d} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
  have ha_not : a ∉ ({b, d} : Finset (Fin M)) := by simp [hab, had]
  have hsum3 : (∑ x ∈ ({a, b, d} : Finset (Fin M)), c x) = c a + (c b + c d) := by
    rw [Finset.sum_insert ha_not, Finset.sum_pair hbd]
  have hle : (∑ x ∈ ({a, b, d} : Finset (Fin M)), c x) ≤ ∑ x ∈ Finset.univ, c x :=
    Finset.sum_le_sum_of_subset (f := c) hsub
  rw [hsum3] at hle
  omega

private lemma tripleWays_eq_zero_of_sum_le_two {M : ℕ} {c : Fin M → ℕ}
    (hsum : (∑ x : Fin M, c x) ≤ 2) (a b d : Fin M) :
    tripleWays c a b d = 0 := by
  unfold tripleWays
  by_cases hord : d ≤ b ∧ b ≤ a
  · rw [ite_pos hord]
    by_cases h3 : a = b ∧ b = d
    · rw [ite_pos h3]
      have hle : c a ≤ ∑ x : Fin M, c x :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      exact choose_three_eq_zero_of_le_two (by omega)
    · rw [ite_neg h3]
      by_cases hab : a = b
      · rw [ite_pos hab]
        have hbd : b ≠ d := fun h => h3 ⟨hab, h⟩
        have had : a ≠ d := hab ▸ hbd
        have h2 := add_le_sum_two c had
        by_cases hca : c a ≤ 1
        · rw [choose_two_eq_zero_of_le_one hca, zero_mul]
        · have hcd : c d = 0 := by omega
          rw [hcd, mul_zero]
      · rw [ite_neg hab]
        by_cases hbd : b = d
        · rw [ite_pos hbd]
          have h2 := add_le_sum_two c hab
          by_cases hcb : c b ≤ 1
          · rw [choose_two_eq_zero_of_le_one hcb, mul_zero]
          · have hca : c a = 0 := by omega
            rw [hca, zero_mul]
        · rw [ite_neg hbd]
          have had : a ≠ d := by
            intro heq
            subst heq
            exact hab (le_antisymm hord.1 hord.2)
          have h3sum := add_le_sum_three c hab had hbd
          have hzero : c a = 0 ∨ c b = 0 ∨ c d = 0 := by omega
          rcases hzero with hza | hzb | hzd
          · simp [hza]
          · simp [hzb]
          · simp [hzd]
  · rw [ite_neg hord]

private lemma pairWays_singleVec_eq_zero {M : ℕ} (i a b : Fin M) :
    pairWays (singleVec i) a b = 0 := by
  unfold pairWays
  by_cases hba : b ≤ a
  · rw [ite_pos hba]
    by_cases hab : a = b
    · rw [ite_pos hab]
      have hle : singleVec i a ≤ 1 := by
        unfold singleVec; split_ifs <;> omega
      exact choose_two_eq_zero_of_le_one hle
    · rw [ite_neg hab]
      have h2 := add_le_sum_two (singleVec i) hab
      have hsum1 : (∑ x : Fin M, singleVec i x) = 1 := by simp [singleVec]
      have hz : singleVec i a = 0 ∨ singleVec i b = 0 := by omega
      rcases hz with ha0 | hb0
      · rw [ha0, zero_mul]
      · rw [hb0, mul_zero]
  · rw [ite_neg hba]

private lemma pairWays_pairVec_eq {M : ℕ} {i j : Fin M} (hji : j ≤ i) (a b : Fin M) :
    pairWays (pairVec i j) a b = if a = i ∧ b = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    by_cases htarget : a = i ∧ b = i
    · rcases htarget with ⟨rfl, rfl⟩
      simp [pairWays, pairVec, singleVec]
    · rw [ite_neg htarget]
      unfold pairWays
      by_cases hba : b ≤ a
      · rw [ite_pos hba]
        by_cases hab : a = b
        · subst hab
          rw [ite_pos rfl]
          have hai : a ≠ i := fun h => htarget ⟨h, h⟩
          simp [pairVec, singleVec, hai]
        · rw [ite_neg hab]
          by_cases hai : a = i
          · subst hai
            have hbi : b ≠ a := Ne.symm hab
            simp [pairVec, singleVec, hbi]
          · simp [pairVec, singleVec, hai]
      · rw [ite_neg hba]
  · by_cases htarget : a = i ∧ b = j
    · rcases htarget with ⟨rfl, rfl⟩
      have hba_ne : b ≠ a := Ne.symm hij
      simp [pairWays, hji, hij, hba_ne, pairVec, singleVec]
    · rw [ite_neg htarget]
      unfold pairWays
      by_cases hba : b ≤ a
      · rw [ite_pos hba]
        by_cases hab : a = b
        · subst hab
          rw [ite_pos rfl]
          have hle1 : pairVec i j a ≤ 1 := by
            unfold pairVec singleVec
            by_cases hai : a = i
            · subst hai
              have hne : a ≠ j := hij
              simp [hne]
            · by_cases haj : a = j
              · subst haj
                have hji' : a ≠ i := Ne.symm hij
                simp [hji']
              · simp [hai, haj]
          exact choose_two_eq_zero_of_le_one hle1
        · rw [ite_neg hab]
          have hlt_ab : b < a := lt_of_le_of_ne hba (Ne.symm hab)
          have hlt_ji : j < i := lt_of_le_of_ne hji (Ne.symm hij)
          by_cases hai : a = i
          · subst hai
            have hbj : b ≠ j := fun h => htarget ⟨rfl, h⟩
            have hbi : b ≠ a := Ne.symm hab
            simp [pairVec, singleVec, hbi, hbj]
          · by_cases haj : a = j
            · subst haj
              have hbi : b ≠ i := by
                intro hbi; subst hbi
                exact absurd (lt_trans hlt_ab hlt_ji) (lt_irrefl _)
              have hbj : b ≠ a := Ne.symm hab
              simp [pairVec, singleVec, hbi, hbj]
            · simp [pairVec, singleVec, hai, haj]
      · rw [ite_neg hba]

/-- Closed-form `O(R)` evaluation of `evalMultiBandWeight` on `singleVec i`. -/
theorem evalMultiBandWeight_singleVec {R M : ℕ} (cfg : MultiBandConfig R M) (i : Fin M) :
    evalMultiBandWeight cfg (singleVec i) =
      (∑ r : Fin R, if cfg.rootIdx r ≤ i then (cfg.gamma r : ℤ) else 0) -
        (cfg.phi i : ℤ) := by
  unfold evalMultiBandWeight
  have hroot :
      ∀ r : Fin R,
        (∀ b : Fin M, b < cfg.rootIdx r → singleVec i b = 0) ↔ cfg.rootIdx r ≤ i := by
    intro r
    constructor
    · intro hall
      by_contra hnot
      have hlt : i < cfg.rootIdx r := lt_of_not_ge hnot
      have hz := hall i hlt
      simp [singleVec] at hz
    · intro hle b hblt
      have hbi : b ≠ i := ne_of_lt (lt_of_lt_of_le hblt hle)
      simp [singleVec, hbi]
  have hr_sum :
      (∑ r : Fin R,
          if (∀ b : Fin M, b < cfg.rootIdx r → singleVec i b = 0) then (cfg.gamma r : ℤ) else 0) =
        ∑ r : Fin R, if cfg.rootIdx r ≤ i then (cfg.gamma r : ℤ) else 0 :=
    Finset.sum_congr rfl fun r _ => if_congr (hroot r) rfl rfl
  have hs1 : (∑ a : Fin M, (cfg.phi a : ℤ) * (singleVec i a : ℤ)) = (cfg.phi i : ℤ) := by
    simp [singleVec]
  have hs2 :
      (∑ a : Fin M, ∑ b : Fin M, (cfg.psi a b : ℤ) * (pairWays (singleVec i) a b : ℤ)) = 0 := by
    simp [pairWays_singleVec_eq_zero]
  have hs3 :
      (∑ a : Fin M, ∑ b : Fin M, ∑ d : Fin M,
          (cfg.chi a b d : ℤ) * (tripleWays (singleVec i) a b d : ℤ)) = 0 := by
    have hle2 : (∑ x : Fin M, singleVec i x) ≤ 2 := by simp [singleVec]
    simp [tripleWays_eq_zero_of_sum_le_two hle2]
  rw [hr_sum, hs1, hs2, hs3]
  ring

/-- Closed-form `O(R)` evaluation of `evalMultiBandWeight` on `pairVec i j` (`j ≤ i`). -/
theorem evalMultiBandWeight_pairVec {R M : ℕ} (cfg : MultiBandConfig R M) {i j : Fin M}
    (hji : j ≤ i) :
    evalMultiBandWeight cfg (pairVec i j) =
      (∑ r : Fin R, if cfg.rootIdx r ≤ j then (cfg.gamma r : ℤ) else 0) -
        (cfg.phi i : ℤ) - (cfg.phi j : ℤ) + (cfg.psi i j : ℤ) := by
  unfold evalMultiBandWeight
  have hroot :
      ∀ r : Fin R,
        (∀ b : Fin M, b < cfg.rootIdx r → pairVec i j b = 0) ↔ cfg.rootIdx r ≤ j := by
    intro r
    constructor
    · intro hall
      by_contra hnot
      have hlt : j < cfg.rootIdx r := lt_of_not_ge hnot
      have hz := hall j hlt
      unfold pairVec singleVec at hz
      simp only [↓reduceIte] at hz
      omega
    · intro hle b hblt
      have hbj : b ≠ j := ne_of_lt (lt_of_lt_of_le hblt hle)
      have hbi : b ≠ i := ne_of_lt (lt_of_lt_of_le hblt (le_trans hle hji))
      simp [pairVec, singleVec, hbi, hbj]
  have hr_sum :
      (∑ r : Fin R,
          if (∀ b : Fin M, b < cfg.rootIdx r → pairVec i j b = 0) then (cfg.gamma r : ℤ) else 0) =
        ∑ r : Fin R, if cfg.rootIdx r ≤ j then (cfg.gamma r : ℤ) else 0 :=
    Finset.sum_congr rfl fun r _ => if_congr (hroot r) rfl rfl
  have hs1 :
      (∑ a : Fin M, (cfg.phi a : ℤ) * (pairVec i j a : ℤ)) = (cfg.phi i : ℤ) + (cfg.phi j : ℤ) := by
    have hcast : ∀ a : Fin M,
        (cfg.phi a : ℤ) * (pairVec i j a : ℤ) =
          (cfg.phi a : ℤ) * (singleVec i a : ℤ) + (cfg.phi a : ℤ) * (singleVec j a : ℤ) := by
      intro a; unfold pairVec; push_cast; ring
    simp_rw [hcast]
    rw [Finset.sum_add_distrib]
    simp [singleVec]
  have hs2 :
      (∑ a : Fin M, ∑ b : Fin M, (cfg.psi a b : ℤ) * (pairWays (pairVec i j) a b : ℤ)) =
        (cfg.psi i j : ℤ) := by
    have hinner : ∀ a : Fin M,
        (∑ b : Fin M, (cfg.psi a b : ℤ) * (pairWays (pairVec i j) a b : ℤ)) =
          if a = i then (cfg.psi i j : ℤ) else 0 := by
      intro a
      by_cases hai : a = i
      · subst hai
        have hterm : ∀ b : Fin M,
            (cfg.psi a b : ℤ) * (pairWays (pairVec a j) a b : ℤ) =
              if b = j then (cfg.psi a j : ℤ) else 0 := by
          intro b
          rw [pairWays_pairVec_eq hji a b]
          by_cases hbj : b = j
          · subst hbj; simp
          · simp [hbj]
        simp_rw [hterm]
        simp
      · have hterm : ∀ b : Fin M,
            (cfg.psi a b : ℤ) * (pairWays (pairVec i j) a b : ℤ) = 0 := by
          intro b
          rw [pairWays_pairVec_eq hji a b]
          simp [hai]
        simp [hterm, hai]
    simp_rw [hinner]
    simp
  have hs3 :
      (∑ a : Fin M, ∑ b : Fin M, ∑ d : Fin M,
          (cfg.chi a b d : ℤ) * (tripleWays (pairVec i j) a b d : ℤ)) = 0 := by
    have hle2 : (∑ x : Fin M, pairVec i j x) ≤ 2 := by rw [sum_pairVec]
    simp [tripleWays_eq_zero_of_sum_le_two hle2]
  rw [hr_sum, hs1, hs2, hs3]
  ring

/-- Fast computable `O(R * M^2)` pure-`Bool` checker for `MultiBand12Valid`. -/
def checkMultiBand12Fast {R M : ℕ} (cfg : MultiBandConfig R M) : Bool :=
  decide ((∑ r : Fin R, cfg.gamma r) ≤ cfg.wDen) &&
  decide (∀ i : Fin M,
    (∑ r : Fin R, if cfg.rootIdx r ≤ i then (cfg.gamma r : ℤ) else 0) - (cfg.phi i : ℤ) ≤
      (cfg.wDen : ℤ)) &&
  decide (∀ i : Fin M, ∀ j : Fin M, j ≤ i →
    (∑ r : Fin R, if cfg.rootIdx r ≤ j then (cfg.gamma r : ℤ) else 0) -
      (cfg.phi i : ℤ) - (cfg.phi j : ℤ) + (cfg.psi i j : ℤ) ≤ (cfg.wDen : ℤ))

theorem checkMultiBand12Fast_sound {R M : ℕ} {cfg : MultiBandConfig R M}
    (h : checkMultiBand12Fast cfg = true) : MultiBand12Valid cfg := by
  simp only [checkMultiBand12Fast, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hgam, h1⟩, h2⟩
  refine ⟨hgam, fun i => ?_, fun i j hji => ?_⟩
  · rw [evalMultiBandWeight_singleVec]
    exact h1 i
  · rw [evalMultiBandWeight_pairVec cfg hji]
    exact h2 i j hji

def peer22Phi (i : Fin 22) : ℕ :=
  match i.val with
  | 0 => 817333850
  | 1 => 749811924
  | 2 => 710656179
  | 3 => 668671136
  | 4 => 634667700
  | 5 => 607497417
  | 6 => 589163748
  | 7 => 575745358
  | 8 => 550727208
  | 9 => 466996331
  | 10 => 424254643
  | 11 => 410836253
  | 12 => 392502584
  | 13 => 365332301
  | 14 => 331328865
  | 15 => 289343822
  | 16 => 250188077
  | _ => 0

def peer22Psi (i j : Fin 22) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 634667699
  | 1, 0 => 567145773
  | 1, 1 => 499623846
  | 2, 0 => 527990028
  | 2, 1 => 460468101
  | 2, 2 => 421312356
  | 3, 0 => 486004985
  | 3, 1 => 418483059
  | 3, 2 => 379327314
  | 3, 3 => 337342271
  | 4, 0 => 452001549
  | 4, 1 => 384479623
  | 4, 2 => 345323878
  | 4, 3 => 303338835
  | 4, 4 => 269335399
  | 5, 0 => 424831266
  | 5, 1 => 357309339
  | 5, 2 => 318153595
  | 5, 3 => 276168552
  | 5, 4 => 242165116
  | 5, 5 => 214994833
  | 6, 0 => 406497597
  | 6, 1 => 338975671
  | 6, 2 => 299819926
  | 6, 3 => 257834883
  | 6, 4 => 223831447
  | 6, 5 => 196661164
  | 6, 6 => 178327495
  | 7, 0 => 393079207
  | 7, 1 => 325557280
  | 7, 2 => 286401535
  | 7, 3 => 244416492
  | 7, 4 => 210413056
  | 7, 5 => 183242773
  | 7, 6 => 164909104
  | 7, 7 => 151490714
  | 8, 0 => 368061057
  | 8, 1 => 300539131
  | 8, 2 => 261383386
  | 8, 3 => 219398343
  | 8, 4 => 185394907
  | 8, 5 => 158224624
  | 8, 6 => 139890955
  | 8, 7 => 126472564
  | 9, 0 => 284330180
  | 9, 1 => 216808253
  | 9, 2 => 177652508
  | 9, 3 => 135667466
  | 9, 4 => 101664030
  | 9, 5 => 74493747
  | 9, 6 => 56160078
  | 10, 0 => 241588492
  | 10, 1 => 174066566
  | 10, 2 => 134910821
  | 10, 3 => 92925778
  | 10, 4 => 58922342
  | 10, 5 => 31752059
  | 11, 0 => 228170102
  | 11, 1 => 160648175
  | 11, 2 => 121492430
  | 11, 3 => 79507388
  | 11, 4 => 45503952
  | 12, 0 => 209836433
  | 12, 1 => 142314506
  | 12, 2 => 103158761
  | 12, 3 => 61173719
  | 13, 0 => 182666150
  | 13, 1 => 115144223
  | 13, 2 => 75988478
  | 14, 0 => 148662714
  | 14, 1 => 81140787
  | 15, 0 => 106677671
  | 15, 1 => 13288988
  | 16, 0 => 51397058
  | _, _ => 0

def peer22Chi (i j k : Fin 22) : ℕ :=
  match i.val, j.val, k.val with
  | 0, 0, 0 => 452001550
  | 1, 0, 0 => 384479623
  | 1, 1, 0 => 316957697
  | 1, 1, 1 => 249623847
  | 2, 0, 0 => 345323878
  | 2, 1, 0 => 277801952
  | 2, 1, 1 => 224351102
  | 2, 2, 0 => 242175395
  | 2, 2, 1 => 197160777
  | 2, 2, 2 => 172078587
  | 3, 0, 0 => 303338836
  | 3, 1, 0 => 241098663
  | 3, 1, 1 => 195252960
  | 3, 2, 0 => 214994833
  | 3, 2, 1 => 169149130
  | 3, 2, 2 => 142469624
  | 3, 3, 0 => 185065605
  | 3, 3, 1 => 141713159
  | 3, 3, 2 => 115609329
  | 3, 3, 3 => 86511186
  | 4, 0, 0 => 269335400
  | 4, 1, 0 => 220739023
  | 4, 1, 1 => 172861031
  | 4, 2, 0 => 192174349
  | 4, 2, 1 => 146341658
  | 4, 2, 2 => 120103721
  | 4, 3, 0 => 162124026
  | 4, 3, 1 => 118758567
  | 4, 3, 2 => 93364520
  | 4, 3, 3 => 62993931
  | 4, 4, 0 => 135386085
  | 4, 4, 1 => 96098215
  | 4, 4, 2 => 69442012
  | 4, 4, 3 => 24075942
  | 5, 0, 0 => 245400265
  | 5, 1, 0 => 200433079
  | 5, 1, 1 => 154747509
  | 5, 2, 0 => 173913707
  | 5, 2, 1 => 128228136
  | 5, 2, 2 => 102284439
  | 5, 3, 0 => 144304744
  | 5, 3, 1 => 100792165
  | 5, 3, 2 => 75103878
  | 5, 3, 3 => 34198832
  | 5, 4, 0 => 119464984
  | 5, 4, 1 => 77984693
  | 5, 4, 2 => 39230802
  | 5, 5, 0 => 93217400
  | 5, 5, 1 => 42979526
  | 6, 0, 0 => 224870625
  | 6, 1, 0 => 181551052
  | 6, 1, 1 => 142525063
  | 6, 2, 0 => 162154576
  | 6, 2, 1 => 114358713
  | 6, 2, 2 => 89135362
  | 6, 3, 0 => 138741880
  | 6, 3, 1 => 88569719
  | 6, 3, 2 => 55758534
  | 6, 3, 3 => 4502753
  | 6, 4, 0 => 108139955
  | 6, 4, 1 => 59871752
  | 6, 4, 2 => 20465966
  | 6, 5, 0 => 76729129
  | 6, 5, 1 => 24425129
  | 6, 6, 0 => 51181203
  | 7, 0, 0 => 210413057
  | 7, 1, 0 => 171267550
  | 7, 1, 1 => 135292120
  | 7, 2, 0 => 156902331
  | 7, 2, 1 => 102451725
  | 7, 2, 2 => 72803071
  | 7, 3, 0 => 132126511
  | 7, 3, 1 => 78214609
  | 7, 3, 2 => 30818028
  | 7, 4, 0 => 94721564
  | 7, 4, 1 => 38905704
  | 7, 5, 0 => 61465340
  | 7, 6, 0 => 30959790
  | 8, 0, 0 => 185394908
  | 8, 1, 0 => 150755705
  | 8, 1, 1 => 116900703
  | 8, 2, 0 => 137279328
  | 8, 2, 1 => 86359402
  | 8, 2, 2 => 22766773
  | 8, 3, 0 => 109699172
  | 8, 3, 1 => 28178311
  | 8, 4, 0 => 67987126
  | 8, 5, 0 => 28763819
  | 9, 0, 0 => 130427849
  | 9, 1, 0 => 68701407
  | 9, 2, 0 => 6145637
  | 10, 0, 0 => 58922343
  | 11, 0, 0 => 45503952
  | 12, 0, 0 => 27170283
  | _, _, _ => 0

/-- Audited 22-band `10^9`-scaled multi-band weight configuration (`α_0 = 46/600 .. 243/600, 1`). -/
def peer22BandCfg : MultiBandConfig 1 22 where
  rootIdx := fun _ => ⟨0, by decide⟩
  gamma := fun _ => 1000000000
  phi := peer22Phi
  psi := peer22Psi
  chi := peer22Chi
  wDen := 1000000000

/-- Pure-kernel verification (pure-kernel decide only) of all 22 1-prime and 253 2-prime bounds. -/
theorem peer22BandCfg_valid : MultiBand12Valid peer22BandCfg :=
  checkMultiBand12Fast_sound (by decide)

/-- Tier L1 (`100% Peer-Reviewed ABL 2021 ONLY`, Zero Preprints): `a = 341/200 = 1.705`. -/
def target_L1_PeerABL_1705 : D1aTargetCert where
  d12 := 2373978 / 1000000
  k_hi := 6784009 / 1000000
  a := 341 / 200
  eps := 1 / 100000
  log_hi := 87399679 / 250000000
  margin := 2263 / 1000000
  astar_hi := 340947 / 200000

/-- Tier L2c (`Zhu q₀ = 1 Mixed-Hecke` + `Peer-Reviewed q₀ = e 249/448 & 9/16`): `a = 337/200 = 1.685`. -/
def target_L2c_MHM_Q1_1685 : D1aTargetCert where
  d12 := 2516770 / 1000000
  k_hi := 6633800 / 1000000
  a := 337 / 200
  eps := 1 / 100000
  log_hi := 75675579 / 200000000
  margin := 133 / 20000
  astar_hi := 421071 / 250000

/-- Tier L4 (`Full q₀ = 1 & q₀ = e Mixed-Hecke 505/896`): `a = 3359/2000 = 1.6795 < 1.680`. -/
def target_L4_MHM_Full_16795 : D1aTargetCert where
  d12 := 2566570 / 1000000
  k_hi := 6633800 / 1000000
  a := 3359 / 2000
  eps := 1 / 100000
  log_hi := 386439563 / 1000000000
  margin := 297 / 100000
  astar_hi := 839583 / 500000

theorem target_L1_PeerABL_1705_valid : target_L1_PeerABL_1705.valid := by
  dsimp [D1aTargetCert.valid, D1aTargetCert.tau, target_L1_PeerABL_1705, expPoly12]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  repeat' constructor
  all_goals norm_num

theorem target_L2c_MHM_Q1_1685_valid : target_L2c_MHM_Q1_1685.valid := by
  dsimp [D1aTargetCert.valid, D1aTargetCert.tau, target_L2c_MHM_Q1_1685, expPoly12]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  repeat' constructor
  all_goals norm_num

theorem target_L4_MHM_Full_16795_valid : target_L4_MHM_Full_16795.valid := by
  dsimp [D1aTargetCert.valid, D1aTargetCert.tau, target_L4_MHM_Full_16795, expPoly12]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  repeat' constructor
  all_goals norm_num

end OnePlusA
