import OnePlusA.Core.Definitions
import OnePlusA.Sieve.FinitePartition

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# General Finite-`N` Multi-Band Signed Combinatorial Sieve Identity

Generalizes the 3-band 15-term `WuWeightedSieve` identity to arbitrary `M`-band partitions
`B 0 < B 1 < ... < B M = N`, multiple sifting roots `rootIdx : Fin R → Fin M`, singleton
subtractions `φ_i`, unordered pair recoveries `ψ_{ij}` (`j ≤ i`), unordered triple subtractions
`χ_{ijk}` (`k ≤ j ≤ i`), and positive-part slacks on `Ω(N - p) ≥ 3` multisets.

Proves two main zero-premise theorems:
1. `multiband_pointwise_dominance`: If `evalMultiBandWeight cfg` is bounded by `cfg.wDen` on
   `0`, every `singleVec i`, and every `pairVec i j` (`j ≤ i`), then for **every** multiplicity
   vector `c : Fin M → ℕ`, `evalMultiBandWeight cfg c ≤ cfg.wDen` when `∑ b, c b ≤ 2`, and
   `evalMultiBandWeight cfg c ≤ max 0 (evalMultiBandWeight cfg c)` when `3 ≤ ∑ b, c b`.
2. `multiband_finite_d12_lower_bound`: Exact finite-`N` lower bound on `cfg.wDen * D12Count N`
   valid for all `N` (`0` squarefree or prime-power omission needed because `bandMult`
   partitions `primeFactorsList` with exact multiplicity `∑ b, bandMult B m b = Ω m`).
-/

namespace OnePlusA

open Classical
open scoped ArithmeticFunction.Omega

/-- Multi-band signed sieve integer weight specification across `R` roots and `M` bands. -/
structure MultiBandConfig (R M : ℕ) where
  rootIdx : Fin R → Fin M
  gamma : Fin R → ℕ
  phi : Fin M → ℕ
  psi : Fin M → Fin M → ℕ
  chi : Fin M → Fin M → Fin M → ℕ
  wDen : ℕ

/-- Unit basis multiplicity vector `e_i` on `Fin M`. -/
def singleVec {M : ℕ} (i : Fin M) : Fin M → ℕ :=
  fun b => if b = i then 1 else 0

/-- 2-prime multiplicity vector `e_i + e_j` on `Fin M`. -/
def pairVec {M : ℕ} (i j : Fin M) : Fin M → ℕ :=
  fun b => singleVec i b + singleVec j b

/-- Unordered pair multiplicity count on band indices `(i, j)` (`j ≤ i`). -/
def pairWays {M : ℕ} (c : Fin M → ℕ) (i j : Fin M) : ℕ :=
  if j ≤ i then
    if i = j then Nat.choose (c i) 2 else c i * c j
  else 0

/-- Unordered triple multiplicity count on band indices `(i, j, k)` (`k ≤ j ≤ i`). -/
def tripleWays {M : ℕ} (c : Fin M → ℕ) (i j k : Fin M) : ℕ :=
  if k ≤ j ∧ j ≤ i then
    if i = j ∧ j = k then Nat.choose (c i) 3
    else if i = j then Nat.choose (c i) 2 * c k
    else if j = k then c i * Nat.choose (c j) 2
    else c i * c j * c k
  else 0

/-- Exact signed combinatorial weight assigned to a band multiplicity vector `c : Fin M → ℕ`. -/
noncomputable def evalMultiBandWeight {R M : ℕ} (cfg : MultiBandConfig R M) (c : Fin M → ℕ) : ℤ :=
  (∑ r : Fin R,
      if (∀ b : Fin M, b < cfg.rootIdx r → c b = 0) then (cfg.gamma r : ℤ) else 0) -
  (∑ i : Fin M, (cfg.phi i : ℤ) * (c i : ℤ)) +
  (∑ i : Fin M, ∑ j : Fin M, (cfg.psi i j : ℤ) * (pairWays c i j : ℤ)) -
  (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, (cfg.chi i j k : ℤ) * (tripleWays c i j k : ℤ))

/-- Finite admissibility of a multi-band weight configuration on `Ω ≤ 2` vectors. -/
def MultiBand12Valid {R M : ℕ} (cfg : MultiBandConfig R M) : Prop :=
  (∑ r : Fin R, cfg.gamma r) ≤ cfg.wDen ∧
  (∀ i : Fin M, evalMultiBandWeight cfg (singleVec i) ≤ (cfg.wDen : ℤ)) ∧
  (∀ i j : Fin M, j ≤ i → evalMultiBandWeight cfg (pairVec i j) ≤ (cfg.wDen : ℤ))

private lemma sum_singleVec {M : ℕ} (i : Fin M) :
    (∑ b : Fin M, singleVec i b) = 1 := by
  simp [singleVec]

private lemma vec_eq_zero_of_sum_eq_zero {M : ℕ} {c : Fin M → ℕ}
    (h : (∑ b : Fin M, c b) = 0) : c = fun _ => 0 := by
  funext b
  have hall := Finset.sum_eq_zero_iff.mp h
  exact hall b (Finset.mem_univ b)

private lemma exists_singleVec_of_sum_eq_one {M : ℕ} {c : Fin M → ℕ}
    (h : (∑ b : Fin M, c b) = 1) : ∃ i : Fin M, c = singleVec i := by
  have hex : ∃ i ∈ (Finset.univ : Finset (Fin M)), c i ≠ 0 := by
    by_contra hno
    simp only [not_exists, not_and, ne_eq, Decidable.not_not] at hno
    have hz : (∑ b : Fin M, c b) = 0 := Finset.sum_eq_zero hno
    omega
  rcases hex with ⟨i, _, hci_ne⟩
  refine ⟨i, funext fun b => ?_⟩
  by_cases hbi : b = i
  · subst hbi
    have hle : c b ≤ ∑ x : Fin M, c x :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    simp only [singleVec, ↓reduceIte]
    omega
  · have hpair_le : c b + c i ≤ ∑ x : Fin M, c x := by
      have hsub : ({b, i} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_pair : ∑ x ∈ ({b, i} : Finset (Fin M)), c x = c b + c i :=
        Finset.sum_pair hbi
      rw [← hsum_pair]
      exact Finset.sum_le_sum_of_subset hsub
    simp only [singleVec, hbi, ↓reduceIte]
    omega

private lemma exists_pairVec_of_sum_eq_two {M : ℕ} {c : Fin M → ℕ}
    (h : (∑ b : Fin M, c b) = 2) : ∃ i j : Fin M, j ≤ i ∧ c = pairVec i j := by
  have hex : ∃ k ∈ (Finset.univ : Finset (Fin M)), c k ≠ 0 := by
    by_contra hno
    simp only [not_exists, not_and, ne_eq, Decidable.not_not] at hno
    have hz : (∑ b : Fin M, c b) = 0 := Finset.sum_eq_zero hno
    omega
  rcases hex with ⟨k, _, hck_ne⟩
  set c' : Fin M → ℕ := fun b => c b - singleVec k b
  have hpoint : ∀ b : Fin M, c' b + singleVec k b = c b := by
    intro b
    dsimp [c', singleVec]
    by_cases hbk : b = k
    · subst hbk
      simp only [↓reduceIte]
      omega
    · simp [hbk]
  have hsum_c' : (∑ b : Fin M, c' b) = 1 := by
    have hadd : (∑ b : Fin M, c' b) + (∑ b : Fin M, singleVec k b) = ∑ b : Fin M, c b := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => hpoint b
    rw [sum_singleVec k, h] at hadd
    omega
  obtain ⟨m, hm⟩ := exists_singleVec_of_sum_eq_one hsum_c'
  rcases le_total k m with hkm | hmk
  · refine ⟨m, k, hkm, funext fun b => ?_⟩
    have hb := hpoint b
    rw [hm] at hb
    simpa [pairVec] using hb.symm
  · refine ⟨k, m, hmk, funext fun b => ?_⟩
    have hb := hpoint b
    rw [hm] at hb
    dsimp [pairVec]
    omega

/-- Pointwise combinatorial dominance of `evalMultiBandWeight` over all `c : Fin M → ℕ`. -/
theorem multiband_pointwise_dominance {R M : ℕ} {cfg : MultiBandConfig R M}
    (hvalid : MultiBand12Valid cfg) (c : Fin M → ℕ) :
    evalMultiBandWeight cfg c ≤
      if (∑ b : Fin M, c b) ≤ 2 then (cfg.wDen : ℤ)
      else max 0 (evalMultiBandWeight cfg c) := by
  rcases hvalid with ⟨hgam, h1, h2⟩
  by_cases hle2 : (∑ b : Fin M, c b) ≤ 2
  · simp only [hle2, ↓reduceIte]
    have hcases : (∑ b : Fin M, c b) = 0 ∨ (∑ b : Fin M, c b) = 1 ∨ (∑ b : Fin M, c b) = 2 := by
      omega
    rcases hcases with hz | h_one | h_two
    · have hc0 := vec_eq_zero_of_sum_eq_zero hz
      subst hc0
      have hpz : ∀ i j : Fin M, pairWays (fun _ => 0) i j = 0 := by
        intro i j; unfold pairWays; split_ifs <;> simp
      have htz : ∀ i j k : Fin M, tripleWays (fun _ => 0) i j k = 0 := by
        intro i j k; unfold tripleWays; split_ifs <;> simp
      simp only [evalMultiBandWeight, hpz, htz, imp_true_iff, ↓reduceIte,
        CharP.cast_eq_zero, mul_zero, Finset.sum_const_zero, sub_zero, add_zero]
      exact_mod_cast hgam
    · obtain ⟨i, rfl⟩ := exists_singleVec_of_sum_eq_one h_one
      exact h1 i
    · obtain ⟨i, j, hji, rfl⟩ := exists_pairVec_of_sum_eq_two h_two
      exact h2 i j hji
  · simp only [hle2, ↓reduceIte]
    exact le_max_right 0 _

/-- Strictly increasing band thresholds `B 0 < B 1 < ... < B M`. -/
def BandThresholdsValid (M : ℕ) (B : Fin (M + 1) → ℝ) : Prop :=
  ∀ b : Fin M, B b.castSucc < B b.succ

/-- Exact multiplicity of prime factors of `m` falling in `[B b, B (b + 1))`. -/
noncomputable def bandMult {M : ℕ} (B : Fin (M + 1) → ℝ) (m : ℕ) (b : Fin M) : ℕ :=
  m.primeFactorsList.countP (fun q : ℕ => decide (B b.castSucc ≤ (q : ℝ) ∧ (q : ℝ) < B b.succ))

private lemma strictMono_of_bandThresholds {M : ℕ} {B : Fin (M + 1) → ℝ}
    (hB : BandThresholdsValid M B) : StrictMono B :=
  Fin.strictMono_iff_lt_succ.mpr hB

private lemma unique_band_indicator :
    ∀ (M : ℕ) (B : Fin (M + 1) → ℝ), BandThresholdsValid M B →
      ∀ x : ℝ, B 0 ≤ x → x < B (Fin.last M) →
        (∑ b : Fin M, if B b.castSucc ≤ x ∧ x < B b.succ then (1 : ℕ) else 0) = 1 := by
  intro M
  induction M with
  | zero =>
    intro B _ x hx0 hxM
    have h0eq : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h0eq] at hx0
    linarith
  | succ M ih =>
    intro B hB x hx0 hxlast
    have hsm := strictMono_of_bandThresholds hB
    rw [Fin.sum_univ_castSucc]
    set B' : Fin (M + 1) → ℝ := fun j => B j.castSucc
    have hB' : BandThresholdsValid M B' := fun b => hB b.castSucc
    by_cases hcut : x < B (Fin.last M).castSucc
    · have hih := ih B' hB' x hx0 hcut
      have hlast_zero :
          (if B (Fin.last M).castSucc ≤ x ∧ x < B (Fin.last M).succ then (1 : ℕ) else 0) = 0 := by
        rw [ite_eq_right_iff]
        rintro ⟨hge, _⟩
        linarith
      have hsum_eq :
          (∑ i : Fin M, if B i.castSucc.castSucc ≤ x ∧ x < B i.castSucc.succ then (1 : ℕ) else 0) =
            ∑ b : Fin M, if B' b.castSucc ≤ x ∧ x < B' b.succ then (1 : ℕ) else 0 :=
        rfl
      rw [hsum_eq, hih, hlast_zero]
    · have hge : B (Fin.last M).castSucc ≤ x := le_of_not_gt hcut
      have hsum_zero :
          (∑ i : Fin M, if B i.castSucc.castSucc ≤ x ∧ x < B i.castSucc.succ then (1 : ℕ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [ite_eq_right_iff]
        rintro ⟨_, hlt⟩
        have hi_le : i.castSucc.succ ≤ (Fin.last M).castSucc := by
          rw [Fin.le_def]
          exact Nat.succ_le_of_lt i.isLt
        have hBle : B i.castSucc.succ ≤ B (Fin.last M).castSucc := hsm.monotone hi_le
        linarith
      have hlast_succ : (Fin.last M).succ = Fin.last (M + 1) := rfl
      have hlast_one :
          (if B (Fin.last M).castSucc ≤ x ∧ x < B (Fin.last M).succ then (1 : ℕ) else 0) = 1 := by
        rw [hlast_succ, ite_eq_left_iff]
        intro hnot
        exfalso
        exact hnot ⟨hge, hxlast⟩
      rw [hsum_zero, hlast_one]

/-- Exact multiplicity partition: for every `m > 0` with `siftGe (B 0) m` and `(m : ℝ) < B M`,
the sum of `bandMult B m` across all `M` bands equals `Ω(m)` with zero omission. -/
theorem sum_bandMult_eq_omega {M : ℕ} {B : Fin (M + 1) → ℝ}
    (hB : BandThresholdsValid M B) {m : ℕ} (hm : 0 < m)
    (hsift : siftGe (B 0) m) (hhi : (m : ℝ) < B (Fin.last M)) :
    (∑ b : Fin M, bandMult B m b) = Ω m := by
  have hmem_bounds : ∀ q ∈ m.primeFactorsList, B 0 ≤ (q : ℝ) ∧ (q : ℝ) < B (Fin.last M) := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    have hqd : q ∣ m := Nat.dvd_of_mem_primeFactorsList hq
    have hqle : q ≤ m := Nat.le_of_dvd hm hqd
    have hqleR : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hqle
    exact ⟨hsift q hqp hqd, lt_of_le_of_lt hqleR hhi⟩
  have hlist_sum :
      ∀ L : List ℕ, (∀ q ∈ L, B 0 ≤ (q : ℝ) ∧ (q : ℝ) < B (Fin.last M)) →
        (∑ b : Fin M,
            L.countP (fun q : ℕ => decide (B b.castSucc ≤ (q : ℝ) ∧ (q : ℝ) < B b.succ))) = L.length := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons q qs ih =>
      intro hL
      have hqB := hL q List.mem_cons_self
      have hqsB : ∀ r ∈ qs, B 0 ≤ (r : ℝ) ∧ (r : ℝ) < B (Fin.last M) :=
        fun r hr => hL r (List.mem_cons_of_mem q hr)
      have hstep :
          (∑ b : Fin M,
              (q :: qs).countP (fun r : ℕ => decide (B b.castSucc ≤ (r : ℝ) ∧ (r : ℝ) < B b.succ))) =
            (∑ b : Fin M,
                qs.countP (fun r : ℕ => decide (B b.castSucc ≤ (r : ℝ) ∧ (r : ℝ) < B b.succ))) +
            (∑ b : Fin M, if B b.castSucc ≤ (q : ℝ) ∧ (q : ℝ) < B b.succ then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [List.countP_cons]
        congr 1
        by_cases hb : B b.castSucc ≤ (q : ℝ) ∧ (q : ℝ) < B b.succ <;> simp [hb]
      rw [hstep, ih hqsB, unique_band_indicator M B hB (q : ℝ) hqB.1 hqB.2, List.length_cons]
  rw [ArithmeticFunction.cardFactors_apply]
  exact hlist_sum m.primeFactorsList hmem_bounds

/-- Shifted primes `p ∈ coprimeShiftedPrimes N` whose Goldbach shift `N - p` satisfies `siftGe z (N - p)`. -/
noncomputable def siftedShiftedPrimes (z : ℝ) (N : ℕ) : Finset ℕ :=
  (coprimeShiftedPrimes N).filter (fun p => siftGe z (N - p))

noncomputable def mbRootSum {R M : ℕ} (B : Fin (M + 1) → ℝ) (cfg : MultiBandConfig R M)
    (N : ℕ) (r : Fin R) : ℤ :=
  ∑ p ∈ siftedShiftedPrimes (B 0) N,
    if (∀ b : Fin M, b < cfg.rootIdx r → bandMult B (N - p) b = 0) then (1 : ℤ) else 0

noncomputable def mbSingleSum {M : ℕ} (B : Fin (M + 1) → ℝ) (N : ℕ) (i : Fin M) : ℤ :=
  ∑ p ∈ siftedShiftedPrimes (B 0) N, (bandMult B (N - p) i : ℤ)

noncomputable def mbPairSum {M : ℕ} (B : Fin (M + 1) → ℝ) (N : ℕ) (i j : Fin M) : ℤ :=
  ∑ p ∈ siftedShiftedPrimes (B 0) N, (pairWays (bandMult B (N - p)) i j : ℤ)

noncomputable def mbTripleSum {M : ℕ} (B : Fin (M + 1) → ℝ) (N : ℕ) (i j k : Fin M) : ℤ :=
  ∑ p ∈ siftedShiftedPrimes (B 0) N, (tripleWays (bandMult B (N - p)) i j k : ℤ)

noncomputable def mbPosSlackSum {R M : ℕ} (B : Fin (M + 1) → ℝ) (cfg : MultiBandConfig R M)
    (N : ℕ) : ℤ :=
  ∑ p ∈ siftedShiftedPrimes (B 0) N,
    if 3 ≤ Ω (N - p) then max 0 (evalMultiBandWeight cfg (bandMult B (N - p))) else 0

/-- Exact finite-`N` multi-band weighted sieve lower bound for `cfg.wDen * D12Count N`. -/
theorem multiband_finite_d12_lower_bound {R M : ℕ} {B : Fin (M + 1) → ℝ}
    {cfg : MultiBandConfig R M} {N : ℕ}
    (hB : BandThresholdsValid M B) (hBM : B (Fin.last M) = (N : ℝ))
    (hvalid : MultiBand12Valid cfg) :
    (∑ r : Fin R, (cfg.gamma r : ℤ) * mbRootSum B cfg N r) -
      (∑ i : Fin M, (cfg.phi i : ℤ) * mbSingleSum B N i) +
      (∑ i : Fin M, ∑ j : Fin M, (cfg.psi i j : ℤ) * mbPairSum B N i j) -
      (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, (cfg.chi i j k : ℤ) * mbTripleSum B N i j k) -
      mbPosSlackSum B cfg N ≤
      (cfg.wDen : ℤ) * (D12Count N : ℤ) := by
  set S_primes := siftedShiftedPrimes (B 0) N with hS_def
  have hr_eq :
      (∑ r : Fin R, (cfg.gamma r : ℤ) * mbRootSum B cfg N r) =
        ∑ p ∈ S_primes, ∑ r : Fin R,
          if (∀ b : Fin M, b < cfg.rootIdx r → bandMult B (N - p) b = 0)
          then (cfg.gamma r : ℤ) else 0 := by
    unfold mbRootSum
    rw [← hS_def]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    by_cases hc : ∀ b : Fin M, b < cfg.rootIdx r → bandMult B (N - p) b = 0 <;> simp [hc]
  have hs1_eq :
      (∑ i : Fin M, (cfg.phi i : ℤ) * mbSingleSum B N i) =
        ∑ p ∈ S_primes, ∑ i : Fin M, (cfg.phi i : ℤ) * (bandMult B (N - p) i : ℤ) := by
    unfold mbSingleSum
    rw [← hS_def]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  have hs2_eq :
      (∑ i : Fin M, ∑ j : Fin M, (cfg.psi i j : ℤ) * mbPairSum B N i j) =
        ∑ p ∈ S_primes, ∑ i : Fin M, ∑ j : Fin M,
          (cfg.psi i j : ℤ) * (pairWays (bandMult B (N - p)) i j : ℤ) := by
    unfold mbPairSum
    rw [← hS_def]
    simp_rw [Finset.mul_sum]
    calc
      (∑ i : Fin M, ∑ j : Fin M, ∑ p ∈ S_primes,
          (cfg.psi i j : ℤ) * (pairWays (bandMult B (N - p)) i j : ℤ))
          = ∑ i : Fin M, ∑ p ∈ S_primes, ∑ j : Fin M,
              (cfg.psi i j : ℤ) * (pairWays (bandMult B (N - p)) i j : ℤ) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p ∈ S_primes, ∑ i : Fin M, ∑ j : Fin M,
            (cfg.psi i j : ℤ) * (pairWays (bandMult B (N - p)) i j : ℤ) := Finset.sum_comm
  have hs3_eq :
      (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, (cfg.chi i j k : ℤ) * mbTripleSum B N i j k) =
        ∑ p ∈ S_primes, ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
          (cfg.chi i j k : ℤ) * (tripleWays (bandMult B (N - p)) i j k : ℤ) := by
    unfold mbTripleSum
    rw [← hS_def]
    simp_rw [Finset.mul_sum]
    calc
      (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, ∑ p ∈ S_primes,
          (cfg.chi i j k : ℤ) * (tripleWays (bandMult B (N - p)) i j k : ℤ))
          = ∑ i : Fin M, ∑ j : Fin M, ∑ p ∈ S_primes, ∑ k : Fin M,
              (cfg.chi i j k : ℤ) * (tripleWays (bandMult B (N - p)) i j k : ℤ) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin M, ∑ p ∈ S_primes, ∑ j : Fin M, ∑ k : Fin M,
            (cfg.chi i j k : ℤ) * (tripleWays (bandMult B (N - p)) i j k : ℤ) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p ∈ S_primes, ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
            (cfg.chi i j k : ℤ) * (tripleWays (bandMult B (N - p)) i j k : ℤ) := Finset.sum_comm
  have hcollapse :
      (∑ r : Fin R, (cfg.gamma r : ℤ) * mbRootSum B cfg N r) -
        (∑ i : Fin M, (cfg.phi i : ℤ) * mbSingleSum B N i) +
        (∑ i : Fin M, ∑ j : Fin M, (cfg.psi i j : ℤ) * mbPairSum B N i j) -
        (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, (cfg.chi i j k : ℤ) * mbTripleSum B N i j k) -
        mbPosSlackSum B cfg N =
        ∑ p ∈ S_primes,
          (evalMultiBandWeight cfg (bandMult B (N - p)) -
            if 3 ≤ Ω (N - p) then max 0 (evalMultiBandWeight cfg (bandMult B (N - p))) else 0) := by
    rw [hr_eq, hs1_eq, hs2_eq, hs3_eq]
    unfold mbPosSlackSum evalMultiBandWeight
    rw [← hS_def]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [hcollapse]
  have hpt :
      ∀ p ∈ S_primes,
        evalMultiBandWeight cfg (bandMult B (N - p)) -
          (if 3 ≤ Ω (N - p) then max 0 (evalMultiBandWeight cfg (bandMult B (N - p))) else 0) ≤
        if Ω (N - p) ≤ 2 then (cfg.wDen : ℤ) else 0 := by
    intro p hp
    have hp_mem : p ∈ siftedShiftedPrimes (B 0) N := hS_def ▸ hp
    rw [siftedShiftedPrimes, Finset.mem_filter, coprimeShiftedPrimes, Finset.mem_filter,
        Finset.mem_range] at hp_mem
    rcases hp_mem with ⟨⟨hpN, hp_prime, _⟩, hsift⟩
    have hm_pos : 0 < N - p := by omega
    have hm_lt : ((N - p : ℕ) : ℝ) < B (Fin.last M) := by
      rw [hBM]
      have hlt_nat : N - p < N := by
        have hp2 : 2 ≤ p := hp_prime.two_le
        omega
      exact_mod_cast hlt_nat
    have homega := sum_bandMult_eq_omega hB hm_pos hsift hm_lt
    have hdom := multiband_pointwise_dominance hvalid (bandMult B (N - p))
    rw [homega] at hdom
    by_cases hle2 : Ω (N - p) ≤ 2
    · have hnot3 : ¬ (3 ≤ Ω (N - p)) := by omega
      simp only [hle2, hnot3, ↓reduceIte, sub_zero] at hdom ⊢
      exact hdom
    · have hge3 : 3 ≤ Ω (N - p) := by omega
      simp only [hle2, hge3, ↓reduceIte] at hdom ⊢
      linarith
  have hsum_le :
      (∑ p ∈ S_primes,
        (evalMultiBandWeight cfg (bandMult B (N - p)) -
          if 3 ≤ Ω (N - p) then max 0 (evalMultiBandWeight cfg (bandMult B (N - p))) else 0)) ≤
      ∑ p ∈ S_primes, if Ω (N - p) ≤ 2 then (cfg.wDen : ℤ) else 0 :=
    Finset.sum_le_sum hpt
  have hfilt :
      (∑ p ∈ S_primes, if Ω (N - p) ≤ 2 then (cfg.wDen : ℤ) else 0) =
        ((S_primes.filter (fun p => Ω (N - p) ≤ 2)).card : ℤ) * (cfg.wDen : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsub_chen : S_primes.filter (fun p => Ω (N - p) ≤ 2) ⊆ chenRepSet N := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨hpS, homega2⟩
    have hpS' : p ∈ siftedShiftedPrimes (B 0) N := hS_def ▸ hpS
    rw [siftedShiftedPrimes, Finset.mem_filter, coprimeShiftedPrimes, Finset.mem_filter,
        Finset.mem_range] at hpS'
    rcases hpS' with ⟨⟨hpN, hp_prime, _⟩, _⟩
    rw [chenRepSet, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hp_prime.two_le, hpN⟩, hp_prime, homega2⟩
  have hcard_le : (S_primes.filter (fun p => Ω (N - p) ≤ 2)).card ≤ D12Count N :=
    Finset.card_le_card hsub_chen
  have hcard_mul :
      ((S_primes.filter (fun p => Ω (N - p) ≤ 2)).card : ℤ) * (cfg.wDen : ℤ) ≤
        (cfg.wDen : ℤ) * (D12Count N : ℤ) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_le) (by positivity)
  exact le_trans hsum_le (hfilt ▸ hcard_mul)

end OnePlusA
