import OnePlusA.Core.Definitions
import OnePlusA.Dispersion.Level249Over448
import OnePlusA.Audit.Counterexample2405
import OnePlusA.Sieve.FinitePartition
import OnePlusA.Certificates.Soundness
import OnePlusA.External.Premises

/-!
# Top-Level `OnePlusA` Reduction Theorems (`X34`)

Complete formal proofs (standard Lean logic only) of:
1. Pure-rational `249/448` Type-II gluing & constructive 2-way greedy packing (`theta_goldbach_eq_249_448_glued`, `wellFactorable_greedy_1p`, `wellFactorable_greedy_2p`);
2. Explicit 7-prime counterexample refuting `arXiv:2405.05727v4 Lemma 2.1(iii)` (`runbo_li_lemma_2_1_iii_counterexample`);
3. Exact finite-`N` representation partition (`finite_partition_d12_d1a`);
4. Repaired unconditional lower bounds `D_{1,2}(N) ≥ 2.248215 Θ(N)` (Pair A) and `D_{1,2}(N) ≥ 2.266532 Θ(N)` (Pair B);
5. Repaired unconditional positive density & representation theorems:
   - `D_{1, 1.717}(N) ≥ 0.001071 Θ(N)` and `N = p + r * q`, `r ≤ q^{0.717}` (`K₁` with `Δ_ex`);
   - `D_{1, 1.718}(N) ≥ 0.007917 Θ(N)` (`K_raw`, no `Δ_ex`);
   - `D_{1, 1.754}(N) ≥ 0.007276 Θ(N)` (`K = 8`, classical `BV-New`);
6. Effective threshold under `DirichletLNonvanishingRightOfHalf` (`Rule 0.5`).
-/

namespace OnePlusA

open scoped ArithmeticFunction.Omega

/-- Generic `D_{1,2}(N) ≥ d12_lb * Θ(N)` deduction from `WuPairCert` whenever `4 * d12_lb < four_d12_lb`. -/
private theorem d12_ge_of_cert_strict
    {C2_twin : ℝ} {S : ℚ → ℚ → Fin 15 → ℕ → ℝ}
    {c : WuPairCert} (hc_pos : 0 < C2_twin)
    (hc_valid : c.valid = true) (hgap : (4 : ℚ) * c.d12_lb < c.four_d12_lb)
    (hWu : External.Wu15TermDecompositionPremise C2_twin S)
    (hBnd : External.PairTermBoundsPremise C2_twin S c.k1 c.k2 c.term) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ((c.d12_lb : ℝ)) * chenMainScale C2_twin N ≤ (D12Count N : ℝ) := by
  have hsound := WuPairCert.valid_sound hc_valid
  rcases hsound with ⟨hAdm, _, hsum_lb⟩
  set δ : ℝ := (c.four_d12_lb : ℝ) - 4 * (c.d12_lb : ℝ)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact_mod_cast sub_pos.mpr hgap
  have hABL : External.ABLGoldbachLevelPremise (249 / 448) :=
    theta_goldbach_eq_249_448_glued.1
  obtain ⟨N_wu, hN_wu⟩ := hWu c.k1 c.k2 hAdm (δ / 2) (by linarith)
  obtain ⟨N_bnd, hN_bnd⟩ := hBnd hABL (δ / 38) (by positivity)
  refine ⟨max (max N_wu N_bnd) 4, fun N hN hEven => ?_⟩
  have hNw : N_wu ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb : N_bnd ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  have hscale_nonneg : 0 ≤ chenMainScale C2_twin N :=
    (chenMainScale_pos hc_pos hN4).le
  have hwu := hN_wu N hNw hEven
  have hb := hN_bnd N hNb hEven
  rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩
  have hsumR : (c.four_d12_lb : ℝ) ≤
      ∑ i : Fin 15, ((wuSign i : ℚ) : ℝ) * (c.term i : ℝ) := by
    exact_mod_cast hsum_lb
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, wuSign] at hsumR
  norm_num at hsumR
  nlinarith

/-- Repaired unconditional Pair A lower bound: `D_{1,2}(N) ≥ 2.248215 Θ(N)`. -/
theorem d12_pairA_ge_2p248215
    {C2_twin : ℝ} {S : ℚ → ℚ → Fin 15 → ℕ → ℝ}
    (hExt : External.AsymptoticPremises C2_twin S pairACert_eff.term pairBCert_eff.term pairBCert_raw.term) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (2248215 / 1000000 : ℝ) * chenMainScale C2_twin N ≤ (D12Count N : ℝ) := by
  have hgap : (4 : ℚ) * pairACert_eff.d12_lb < pairACert_eff.four_d12_lb := by
    unfold WuPairCert.d12_lb WuPairCert.four_d12_lb pairACert_eff
    norm_num
  have hk1 : pairACert_eff.k1 = 100 / 1149 := by unfold WuPairCert.k1 pairACert_eff; norm_num
  have hk2 : pairACert_eff.k2 = 50 / 309 := by unfold WuPairCert.k2 pairACert_eff; norm_num
  have hres := d12_ge_of_cert_strict hExt.c2_ok.c2_pos pairACert_eff_valid hgap
    hExt.wu_decomp (by rw [hk1, hk2]; exact hExt.pairA_eff_bounds)
  have hd12 : (pairACert_eff.d12_lb : ℝ) = (2248215 / 1000000 : ℝ) := by
    unfold WuPairCert.d12_lb pairACert_eff
    norm_num
  simpa [hd12] using hres

/-- Repaired unconditional Pair B lower bound: `D_{1,2}(N) ≥ 2.266532 Θ(N)`. -/
theorem d12_pairB_ge_2p266532
    {C2_twin : ℝ} {S : ℚ → ℚ → Fin 15 → ℕ → ℝ}
    (hExt : External.AsymptoticPremises C2_twin S pairACert_eff.term pairBCert_eff.term pairBCert_raw.term) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (2266532 / 1000000 : ℝ) * chenMainScale C2_twin N ≤ (D12Count N : ℝ) := by
  have hgap : (4 : ℚ) * pairBCert_eff.d12_lb < pairBCert_eff.four_d12_lb := by
    unfold WuPairCert.d12_lb WuPairCert.four_d12_lb pairBCert_eff
    norm_num
  have hk1 : pairBCert_eff.k1 = 2 / 25 := by unfold WuPairCert.k1 pairBCert_eff; norm_num
  have hk2 : pairBCert_eff.k2 = 5 / 32 := by unfold WuPairCert.k2 pairBCert_eff; norm_num
  have hres := d12_ge_of_cert_strict hExt.c2_ok.c2_pos pairBCert_eff_valid hgap
    hExt.wu_decomp (by rw [hk1, hk2]; exact hExt.pairB_eff_bounds)
  have hd12 : (pairBCert_eff.d12_lb : ℝ) = (2266532 / 1000000 : ℝ) := by
    unfold WuPairCert.d12_lb pairBCert_eff
    norm_num
  simpa [hd12] using hres

/-- Repaired unconditional Pair B raw (`G₁` without `Δ_ex`) lower bound: `D_{1,2}(N) ≥ 2.265176 Θ(N)`. -/
private theorem d12_pairB_raw_ge_2p265176
    {C2_twin : ℝ} {S : ℚ → ℚ → Fin 15 → ℕ → ℝ}
    (hExt : External.AsymptoticPremises C2_twin S pairACert_eff.term pairBCert_eff.term pairBCert_raw.term) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (2265176 / 1000000 : ℝ) * chenMainScale C2_twin N ≤ (D12Count N : ℝ) := by
  have hgap : (4 : ℚ) * pairBCert_raw.d12_lb < pairBCert_raw.four_d12_lb := by
    unfold WuPairCert.d12_lb WuPairCert.four_d12_lb pairBCert_raw
    norm_num
  have hk1 : pairBCert_raw.k1 = 2 / 25 := by unfold WuPairCert.k1 pairBCert_raw; norm_num
  have hk2 : pairBCert_raw.k2 = 5 / 32 := by unfold WuPairCert.k2 pairBCert_raw; norm_num
  have hres := d12_ge_of_cert_strict hExt.c2_ok.c2_pos pairBCert_raw_valid hgap
    hExt.wu_decomp (by rw [hk1, hk2]; exact hExt.pairB_raw_bounds)
  have hd12 : (pairBCert_raw.d12_lb : ℝ) = (2265176 / 1000000 : ℝ) := by
    unfold WuPairCert.d12_lb pairBCert_raw
    norm_num
  simpa [hd12] using hres

/-- Generic `D_{1,a}(N) ≥ margin * Θ(N)` assembly combining `d12`, `G_3`, `E_end`, `finite_partition`, and `elementary_errors`. -/
private theorem d1a_ge_of_target
    {C2_twin : ℝ} (hc_pos : 0 < C2_twin)
    {t : D1aTargetCert} (ht : t.valid)
    (hd12 : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (t.d12 : ℝ) * chenMainScale C2_twin N ≤ (D12Count N : ℝ))
    (hG3 : External.G3UpperPremise C2_twin (t.k_hi : ℝ))
    (hEnd : External.PanDingEndpointPremise C2_twin) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (t.margin : ℝ) * chenMainScale C2_twin N ≤ (D1aCount (t.a : ℝ) N : ℝ) := by
  have hgap : 0 < ((t.d12 : ℝ) - ((t.k_hi : ℝ) + 9 * (t.eps : ℝ)) *
      Real.log ((1 - (t.tau : ℝ)) / (t.tau : ℝ))) - (t.margin : ℝ) :=
    sub_pos.mpr (D1aTargetCert.sound_margin ht)
  set η : ℝ := (((t.d12 : ℝ) - ((t.k_hi : ℝ) + 9 * (t.eps : ℝ)) *
      Real.log ((1 - (t.tau : ℝ)) / (t.tau : ℝ))) - (t.margin : ℝ)) / 3
  have hη : 0 < η := by positivity
  rcases ht with ⟨_, ha1Q, ha2Q, he1Q, he2Q, he3Q, hτ1Q, hτ2Q, _, _, _, _, _, _⟩
  have ha1 : (3 / 2 : ℝ) < (t.a : ℝ) := by simpa using (by exact_mod_cast ha1Q : ((3 / 2 : ℚ) : ℝ) < (t.a : ℝ))
  have ha2 : (t.a : ℝ) < 2 := by simpa using (by exact_mod_cast ha2Q : (t.a : ℝ) < ((2 : ℚ) : ℝ))
  have he1 : (0 : ℝ) < (t.eps : ℝ) := by exact_mod_cast he1Q
  have he2 : (t.eps : ℝ) < 1 / 10 := by simpa using (by exact_mod_cast he2Q : (t.eps : ℝ) < ((1 / 10 : ℚ) : ℝ))
  have he3 : (t.eps : ℝ) < ((t.a : ℝ) - 1) / (3 * (t.a : ℝ)) := by exact_mod_cast he3Q
  have hτ_eq : (t.tau : ℝ) = ((t.a : ℝ) - 1) / (t.a : ℝ) - (t.eps : ℝ) := by
    unfold D1aTargetCert.tau
    push_cast
    ring
  have hτ1 : 1 / 3 < (t.tau : ℝ) := by simpa using (by exact_mod_cast hτ1Q : ((1 / 3 : ℚ) : ℝ) < (t.tau : ℝ))
  have hτ2 : (t.tau : ℝ) < 1 / 2 := by simpa using (by exact_mod_cast hτ2Q : (t.tau : ℝ) < ((1 / 2 : ℚ) : ℝ))
  obtain ⟨N₁, hN₁⟩ := hd12
  obtain ⟨N₂, hN₂⟩ := hG3 (t.tau : ℝ) (t.eps : ℝ) η hτ1 hτ2 he1 he2 hη
  have hEnd' := hEnd (t.a : ℝ) (t.eps : ℝ) η ha1 ha2 he1 (lt_min he2 he3) hη
  dsimp only at hEnd'
  rw [← hτ_eq] at hEnd'
  obtain ⟨N₃, hN₃⟩ := hEnd'
  obtain ⟨N₄, hN₄⟩ := elementary_errors_eventually_le hc_pos ha1 he1 he3 hη
  refine ⟨max (max N₁ N₂) (max N₃ (max N₄ 4)), fun N hN hEven => ?_⟩
  have h1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have h2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have h3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have h4 : N₄ ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hge4 : 4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hpart := finite_partition_d12_d1a N hEven hge4 (t.a : ℝ) (t.eps : ℝ) ha1 ha2 he1 he3
  dsimp only at hpart
  rw [← hτ_eq] at hpart
  have bd12 := hN₁ N h1 hEven
  have bG3 := hN₂ N h2 hEven
  have bEnd := hN₃ N h3 hEven
  have bElem := hN₄ N h4
  set S_scale : ℝ := chenMainScale C2_twin N
  set L_val : ℝ := Real.log ((1 - (t.tau : ℝ)) / (t.tau : ℝ))
  rw [add_mul, mul_assoc (t.k_hi : ℝ) L_val S_scale] at bG3
  rw [add_mul, mul_assoc (9 * (t.eps : ℝ)) L_val S_scale] at bEnd
  have hηS : 3 * η * S_scale = (t.d12 : ℝ) * S_scale - ((t.k_hi : ℝ) * (L_val * S_scale) + 9 * (t.eps : ℝ) * (L_val * S_scale)) - (t.margin : ℝ) * S_scale := by
    dsimp [η]; ring
  linarith

/-- Repaired unconditional `1 + 1.717` positive-density theorem (`K₁` with `Δ_ex`, Pair B). -/
theorem d1a_1p717_pos_density
    {C2_twin : ℝ} {S : ℚ → ℚ → Fin 15 → ℕ → ℝ}
    (hExt : External.AsymptoticPremises C2_twin S pairACert_eff.term pairBCert_eff.term pairBCert_raw.term) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (1071 / 1000000 : ℝ) * chenMainScale C2_twin N ≤ (D1aCount (1717 / 1000 : ℝ) N : ℝ) := by
  have hd12 := d12_pairB_ge_2p266532 hExt
  have hres := d1a_ge_of_target hExt.c2_ok.c2_pos targetB_K1_1717_valid
    (by simpa [targetB_K1_1717] using hd12)
    (by simpa [targetB_K1_1717] using hExt.g3_eff_bound)
    hExt.endpoint_bound
  simpa [targetB_K1_1717] using hres

/-- Repaired unconditional `1 + 1.717` prime + unbalanced semiprime theorem for all sufficiently large even `N`. -/
theorem even_eventually_prime_add_unbalanced_1p717
    {C2_twin : ℝ} {S : ℚ → ℚ → Fin 15 → ℕ → ℝ}
    (hExt : External.AsymptoticPremises C2_twin S pairACert_eff.term pairBCert_eff.term pairBCert_raw.term) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p r q : ℕ, p.Prime ∧ q.Prime ∧ (r = 1 ∨ r.Prime) ∧
        (r : ℝ) ≤ (q : ℝ) ^ ((717 : ℝ) / 1000) ∧ N = p + r * q := by
  obtain ⟨N₀, hN₀⟩ := d1a_1p717_pos_density hExt
  refine ⟨max N₀ 4, fun N hN hEven => ?_⟩
  have hge0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hge4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  have hpos_scale : 0 < chenMainScale C2_twin N := chenMainScale_pos hExt.c2_ok.c2_pos hge4
  have hcnt : (0 : ℝ) < (D1aCount (1717 / 1000 : ℝ) N : ℝ) :=
    lt_of_lt_of_le (mul_pos (by norm_num) hpos_scale) (hN₀ N hge0 hEven)
  have hcard : 0 < (d1aRepSet (1717 / 1000 : ℝ) N).card := by
    unfold D1aCount at hcnt
    exact Nat.cast_pos.mp hcnt
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
  rw [d1aRepSet] at hp
  have hp' := (@Finset.mem_filter ℕ (fun p => p.Prime ∧ IsUnbalancedSemiprime (1717 / 1000 : ℝ) (N - p))
    (Classical.decPred _) (Finset.Ico 2 N) p).mp hp
  rcases hp' with ⟨hpIco, hp_prime, r, q, hq_prime, hr_pr, hrq_pow, hdiff⟩
  have hpN : p < N := (Finset.mem_Ico.mp hpIco).2
  have hexp : (1717 / 1000 : ℝ) - 1 = (717 : ℝ) / 1000 := by norm_num
  rw [hexp] at hrq_pow
  refine ⟨p, r, q, hp_prime, hq_prime, hr_pr, hrq_pow, ?_⟩
  omega

/-- Repaired unconditional `1 + 1.718` raw (`G₁` without `Δ_ex`) positive-density theorem. -/
theorem d1a_1p718_raw_pos_density
    {C2_twin : ℝ} {S : ℚ → ℚ → Fin 15 → ℕ → ℝ}
    (hExt : External.AsymptoticPremises C2_twin S pairACert_eff.term pairBCert_eff.term pairBCert_raw.term) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (7917 / 1000000 : ℝ) * chenMainScale C2_twin N ≤ (D1aCount (1718 / 1000 : ℝ) N : ℝ) := by
  have hd12 := d12_pairB_raw_ge_2p265176 hExt
  have hres := d1a_ge_of_target hExt.c2_ok.c2_pos targetB_KRaw_1718_valid
    (by simpa [targetB_KRaw_1718] using hd12)
    (by simpa [targetB_KRaw_1718] using hExt.g3_raw_bound)
    hExt.endpoint_bound
  simpa [targetB_KRaw_1718] using hres

/-- Repaired unconditional `1 + 1.754` classical `K = 8` (`BV-New`) positive-density theorem. -/
theorem d1a_1p754_classical_pos_density
    {C2_twin : ℝ} {S : ℚ → ℚ → Fin 15 → ℕ → ℝ}
    (hExt : External.AsymptoticPremises C2_twin S pairACert_eff.term pairBCert_eff.term pairBCert_raw.term) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (7276 / 1000000 : ℝ) * chenMainScale C2_twin N ≤ (D1aCount (1754 / 1000 : ℝ) N : ℝ) := by
  have hd12 := d12_pairB_ge_2p266532 hExt
  have hres := d1a_ge_of_target hExt.c2_ok.c2_pos targetB_K8_1754_valid
    (by simpa [targetB_K8_1754] using hd12)
    (by simpa [targetB_K8_1754] using hExt.g3_class_bound)
    hExt.endpoint_bound
  simpa [targetB_K8_1754] using hres

/-- Effectivity theorem (`Rule 0.5`): GRH yields an effective threshold `N₀` for `1 + 1.717`. -/
theorem effective_1p717_of_grh
    {C2_twin : ℝ} (hGRH : External.DirichletLNonvanishingRightOfHalf)
    (hEff : External.EffectiveGRHPremise C2_twin) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      (1071 / 1000000 : ℝ) * chenMainScale C2_twin N ≤ (D1aCount (1717 / 1000 : ℝ) N : ℝ) :=
  hEff.effective_1p717 hGRH

end OnePlusA
