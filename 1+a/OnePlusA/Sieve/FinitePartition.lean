import OnePlusA.Core.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact Finite-`N` Partition Between `D_{1,2}(N)` and `D_{1,a}(N)` (`T1-RL Lemma 1.1`)

Zero-premise formalization of `finite_partition_d12_d1a` and `elementary_errors_eventually_le`.
-/

namespace OnePlusA

open scoped ArithmeticFunction.Omega

private lemma mem_cfilter {s : Finset ℕ} {p : ℕ → Prop} {x : ℕ} :
    x ∈ @Finset.filter ℕ p (Classical.decPred _) s ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter ℕ p (Classical.decPred _) s x

private noncomputable def e1Set (N : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun p => N - p = 1) (Classical.decPred _) (chenRepSet N)

private noncomputable def eSqSet (N : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun p => ∃ q : ℕ, q.Prime ∧ N - p = q * q) (Classical.decPred _) (chenRepSet N)

private noncomputable def eSubSet (N : ℕ) (a τ : ℝ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun p => ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ (q : ℝ) ^ (a - 1) < (r : ℝ) ∧
      (r : ℝ) < (N : ℝ) ^ τ ∧ N - p = r * q)
    (Classical.decPred _) (chenRepSet N)

private noncomputable def eGcdSet (N : ℕ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun p => ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ ¬ Nat.Coprime (r * q) N ∧ N - p = r * q)
    (Classical.decPred _) (chenRepSet N)

private lemma e1Set_card_le (N : ℕ) : (e1Set N).card ≤ 1 := by
  have hsub : e1Set N ⊆ {N - 1} := by
    intro p hp
    rw [e1Set, mem_cfilter, chenRepSet, Finset.mem_filter, Finset.mem_Ico] at hp
    have hpN : p < N := hp.1.1.2
    have hdiff : N - p = 1 := hp.2
    have hpeq : p = N - 1 := by omega
    simp [hpeq]
  simpa using Finset.card_le_card hsub

private lemma eSqSet_card_le (N : ℕ) : (eSqSet N).card ≤ Nat.sqrt N := by
  have hcard : (eSqSet N).card ≤ (Finset.Icc 1 (Nat.sqrt N)).card := by
    refine Finset.card_le_card_of_injOn (fun p => Nat.sqrt (N - p)) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, eSqSet, mem_cfilter, chenRepSet, Finset.mem_filter, Finset.mem_Ico] at hp
      rcases hp.2 with ⟨q, hq, hdiff⟩
      have hq_sqrt : Nat.sqrt (N - p) = q := by rw [hdiff]; exact Nat.sqrt_eq q
      rw [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨by simpa only [] using hq_sqrt ▸ hq.pos,
        by dsimp only; rw [hq_sqrt]; exact Nat.le_sqrt.mpr (by rw [← hdiff]; omega)⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, eSqSet, mem_cfilter, chenRepSet, Finset.mem_filter, Finset.mem_Ico] at hp₁ hp₂
      rcases hp₁.2 with ⟨q₁, _, hd₁⟩
      rcases hp₂.2 with ⟨q₂, _, hd₂⟩
      have h1 : Nat.sqrt (N - p₁) = q₁ := by rw [hd₁]; exact Nat.sqrt_eq q₁
      have h2 : Nat.sqrt (N - p₂) = q₂ := by rw [hd₂]; exact Nat.sqrt_eq q₂
      dsimp only at heq
      rw [h1, h2] at heq
      subst heq
      have hp₁N : p₁ < N := hp₁.1.1.2
      have hp₂N : p₂ < N := hp₂.1.1.2
      omega
  simpa using hcard

private lemma eGcdSet_card_le (N : ℕ) (hN : 4 ≤ N) : (eGcdSet N).card ≤ N.primeFactors.card := by
  have hsub : eGcdSet N ⊆ N.primeFactors := by
    intro p hp
    rw [eGcdSet, mem_cfilter, chenRepSet, Finset.mem_filter, Finset.mem_Ico] at hp
    rcases hp with ⟨⟨⟨_, hpN⟩, hp_prime, _⟩, r, q, _, _, hncop, hdiff⟩
    obtain ⟨d, hd_prime, hd_rq, hd_N⟩ : ∃ d : ℕ, d.Prime ∧ d ∣ r * q ∧ d ∣ N :=
      Nat.Prime.not_coprime_iff_dvd.mp hncop
    have hd_sub : d ∣ N - p := hdiff ▸ hd_rq
    have hpeq_sub : p = N - (N - p) := by omega
    have hdp : d ∣ p := hpeq_sub ▸ Nat.dvd_sub hd_N hd_sub
    have hd_eq_p : d = p := (Nat.dvd_prime hp_prime).mp hdp |>.resolve_left hd_prime.ne_one
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hd_eq_p ▸ hd_N, by omega⟩
  exact Finset.card_le_card hsub

private lemma eSubSet_card_le (N : ℕ) (_hN : 4 ≤ N) {a ε : ℝ}
    (ha_lo : 3 / 2 < a) (_ha_hi : a < 2) (_heps : 0 < ε) (_heps_hi : ε < (a - 1) / (3 * a)) :
    let τ := (a - 1) / a - ε
    (eSubSet N a τ).card ≤ (N : ℝ) ^ (1 - a * ε / (a - 1)) := by
  intro τ
  set expδ : ℝ := 1 - a * ε / (a - 1)
  have ha1 : 0 < a - 1 := by linarith
  have ha0 : 0 < a := by linarith
  have hpow_nonneg : 0 ≤ (N : ℝ) ^ expδ := Real.rpow_nonneg (by positivity) _
  set M : ℕ := Nat.floor ((N : ℝ) ^ expδ)
  have hcard_le_M : (eSubSet N a τ).card ≤ M := by
    have hinj : (eSubSet N a τ).card ≤ (Finset.Icc 1 M).card := by
      refine Finset.card_le_card_of_injOn (fun p => N - p) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, eSubSet, mem_cfilter, chenRepSet, Finset.mem_filter, Finset.mem_Ico] at hp
        rcases hp with ⟨⟨⟨_, hpN⟩, _⟩, r, q, hr, hq, _, hqr, hrN, hdiff⟩
        have hpos : 1 ≤ N - p := by omega
        have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.one_lt.le
        have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.one_lt.le
        have hq_lt : (q : ℝ) < (r : ℝ) ^ (1 / (a - 1)) := by
          have h1 : ((q : ℝ) ^ (a - 1)) ^ (1 / (a - 1)) < (r : ℝ) ^ (1 / (a - 1)) :=
            Real.rpow_lt_rpow (by positivity) hqr (one_div_pos.mpr ha1)
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel ha1.ne', Real.rpow_one] at h1
          exact h1
        have hr_rpow : (r : ℝ) ^ (1 / (a - 1)) < ((N : ℝ) ^ τ) ^ (1 / (a - 1)) :=
          Real.rpow_lt_rpow (by positivity) hrN (one_div_pos.mpr ha1)
        have hq_N : (q : ℝ) < (N : ℝ) ^ (τ / (a - 1)) := by
          refine lt_trans hq_lt ?_
          rw [← Real.rpow_mul (by positivity), mul_one_div] at hr_rpow
          exact hr_rpow
        have hrq_N : ((r : ℝ) * (q : ℝ)) < (N : ℝ) ^ (τ + τ / (a - 1)) := by
          rw [Real.rpow_add (by positivity)]
          exact mul_lt_mul' (le_of_lt hrN) hq_N (by positivity) (by positivity)
        have hexp_eq : τ + τ / (a - 1) = expδ := by
          dsimp [τ, expδ]
          field_simp [ha0.ne', ha1.ne']
          ring
        have hdiff_lt : ((N - p : ℕ) : ℝ) < (N : ℝ) ^ expδ := by
          rw [hdiff]
          push_cast
          simpa [hexp_eq] using hrq_N
        rw [Finset.mem_coe, Finset.mem_Icc]
        exact ⟨hpos, Nat.le_floor (le_of_lt hdiff_lt)⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_coe, eSubSet, mem_cfilter, chenRepSet, Finset.mem_filter, Finset.mem_Ico] at hp₁ hp₂
        dsimp only at heq
        have h1 : p₁ < N := hp₁.1.1.2
        have h2 : p₂ < N := hp₂.1.1.2
        omega
    simpa using hinj
  exact le_trans (by exact_mod_cast hcard_le_M) (Nat.floor_le hpow_nonneg)

private lemma card_union7_le {α : Type*} [DecidableEq α] (s₁ s₂ s₃ s₄ s₅ s₆ s₇ : Finset α) :
    (s₁ ∪ s₂ ∪ s₃ ∪ s₄ ∪ s₅ ∪ s₆ ∪ s₇).card ≤
      s₁.card + s₂.card + s₃.card + s₄.card + s₅.card + s₆.card + s₇.card := by
  have h12 := Finset.card_union_le s₁ s₂
  have h123 := le_trans (Finset.card_union_le (s₁ ∪ s₂) s₃) (Nat.add_le_add_right h12 _)
  have h1234 := le_trans (Finset.card_union_le (s₁ ∪ s₂ ∪ s₃) s₄) (Nat.add_le_add_right h123 _)
  have h12345 := le_trans (Finset.card_union_le (s₁ ∪ s₂ ∪ s₃ ∪ s₄) s₅) (Nat.add_le_add_right h1234 _)
  have h123456 := le_trans (Finset.card_union_le (s₁ ∪ s₂ ∪ s₃ ∪ s₄ ∪ s₅) s₆) (Nat.add_le_add_right h12345 _)
  exact le_trans (Finset.card_union_le (s₁ ∪ s₂ ∪ s₃ ∪ s₄ ∪ s₅ ∪ s₆) s₇) (Nat.add_le_add_right h123456 _)

/-- **Exact finite-`N` representation partition (`T1-RL Lemma 1.1`)**: zero external premises! -/
theorem finite_partition_d12_d1a
    (N : ℕ) (_hEven : Even N) (hN : 4 ≤ N)
    (a ε : ℝ) (ha_lo : 3 / 2 < a) (ha_hi : a < 2)
    (heps : 0 < ε) (heps_hi : ε < (a - 1) / (3 * a)) :
    let τ := (a - 1) / a - ε
    (D12Count N : ℝ) ≤
      (D1aCount a N : ℝ) + (G3CoreCount N τ ε : ℝ) + (EEndCount N τ ε : ℝ) +
        1 + (Nat.sqrt N : ℝ) + (N : ℝ) ^ (1 - a * ε / (a - 1)) +
        (N.primeFactors.card : ℝ) := by
  intro τ
  have hcover :
      chenRepSet N ⊆
        d1aRepSet a N ∪ g3CoreSet N τ ε ∪ eEndSet N τ ε ∪
          e1Set N ∪ eSqSet N ∪ eSubSet N a τ ∪ eGcdSet N := by
    intro p hp
    have hp_orig := hp
    rw [chenRepSet, Finset.mem_filter, Finset.mem_Ico] at hp
    rcases hp with ⟨⟨hp2, hpN⟩, hp_prime, hω⟩
    have hm_pos : 0 < N - p := by omega
    have h_or : Ω (N - p) = 0 ∨ Ω (N - p) = 1 ∨ Ω (N - p) = 2 := by omega
    rcases h_or with h0 | h1 | h2
    · have h1_eq : N - p = 1 := (omega_eq_zero_iff hm_pos).mp h0
      have hmem : p ∈ e1Set N := by rw [e1Set, mem_cfilter]; exact ⟨hp_orig, h1_eq⟩
      simp only [Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inr hmem)))
    · have hq_prime : (N - p).Prime := (omega_eq_one_iff_prime hm_pos).mp h1
      have hpow : (1 : ℝ) ≤ ((N - p : ℕ) : ℝ) ^ (a - 1) :=
        Real.one_le_rpow (by exact_mod_cast hq_prime.one_lt.le) (by linarith)
      have hunb : IsUnbalancedSemiprime a (N - p) :=
        ⟨1, N - p, hq_prime, Or.inl rfl, by simpa using hpow, (one_mul _).symm⟩
      have hmem : p ∈ d1aRepSet a N := by
        rw [d1aRepSet, mem_cfilter, Finset.mem_Ico]
        exact ⟨⟨hp2, hpN⟩, hp_prime, hunb⟩
      simp only [Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hmem)))))
    · rcases (omega_eq_two_iff_mul_primes hm_pos).mp h2 with ⟨r, q, hr, hq, hrq, hdiff⟩
      by_cases hreq : r = q
      · subst hreq
        have hmem : p ∈ eSqSet N := by rw [eSqSet, mem_cfilter]; exact ⟨hp_orig, r, hr, hdiff⟩
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inr hmem))
      · have hr_lt_q : r < q := lt_of_le_of_ne hrq hreq
        by_cases hunb_cond : (r : ℝ) ≤ (q : ℝ) ^ (a - 1)
        · have hunb : IsUnbalancedSemiprime a (N - p) :=
            ⟨r, q, hq, Or.inr hr, hunb_cond, hdiff⟩
          have hmem : p ∈ d1aRepSet a N := by
            rw [d1aRepSet, mem_cfilter, Finset.mem_Ico]
            exact ⟨⟨hp2, hpN⟩, hp_prime, hunb⟩
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hmem)))))
        · have hqr : (q : ℝ) ^ (a - 1) < (r : ℝ) := lt_of_not_ge hunb_cond
          by_cases hrN : (r : ℝ) < (N : ℝ) ^ τ
          · have hmem : p ∈ eSubSet N a τ := by
              rw [eSubSet, mem_cfilter]
              exact ⟨hp_orig, r, q, hr, hq, hr_lt_q, hqr, hrN, hdiff⟩
            simp only [Finset.mem_union]
            exact Or.inl (Or.inr hmem)
          · have hN_le_r : (N : ℝ) ^ τ ≤ (r : ℝ) := le_of_not_gt hrN
            by_cases hcop : Nat.Coprime (r * q) N
            · by_cases hpend : (p : ℝ) < (1 - ε) * (N : ℝ)
              · have hmem : p ∈ g3CoreSet N τ ε := by
                  rw [g3CoreSet, mem_cfilter, Finset.mem_Ico]
                  exact ⟨⟨hp2, hpN⟩, hp_prime, hpend, r, q, hr, hq, hr_lt_q, hN_le_r, hcop, hdiff⟩
                simp only [Finset.mem_union]
                exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hmem)))))
              · have hmem : p ∈ eEndSet N τ ε := by
                  rw [eEndSet, mem_cfilter, Finset.mem_Ico]
                  exact ⟨⟨hp2, hpN⟩, hp_prime, le_of_not_gt hpend, r, q, hr, hq, hr_lt_q, hN_le_r, hcop, hdiff⟩
                simp only [Finset.mem_union]
                exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hmem))))
            · have hmem : p ∈ eGcdSet N := by
                rw [eGcdSet, mem_cfilter]
                exact ⟨hp_orig, r, q, hr, hq, hcop, hdiff⟩
              simp only [Finset.mem_union]
              exact Or.inr hmem
  have hcard :
      D12Count N ≤
        D1aCount a N + G3CoreCount N τ ε + EEndCount N τ ε +
          (e1Set N).card + (eSqSet N).card + (eSubSet N a τ).card + (eGcdSet N).card := by
    unfold D12Count D1aCount G3CoreCount EEndCount
    exact le_trans (Finset.card_le_card hcover)
      (card_union7_le (d1aRepSet a N) (g3CoreSet N τ ε) (eEndSet N τ ε)
        (e1Set N) (eSqSet N) (eSubSet N a τ) (eGcdSet N))
  have hcardR :
      (D12Count N : ℝ) ≤
        (D1aCount a N : ℝ) + (G3CoreCount N τ ε : ℝ) + (EEndCount N τ ε : ℝ) +
          ((e1Set N).card : ℝ) + ((eSqSet N).card : ℝ) + ((eSubSet N a τ).card : ℝ) +
          ((eGcdSet N).card : ℝ) := by
    exact_mod_cast hcard
  have he1 : ((e1Set N).card : ℝ) ≤ 1 := by exact_mod_cast e1Set_card_le N
  have hesq : ((eSqSet N).card : ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast eSqSet_card_le N
  have hesub := eSubSet_card_le N hN ha_lo ha_hi heps heps_hi
  have hegcd : ((eGcdSet N).card : ℝ) ≤ (N.primeFactors.card : ℝ) := by
    exact_mod_cast eGcdSet_card_le N hN
  dsimp only at hesub
  linarith

private lemma card_primeFactors_le_log_div_log_two {N : ℕ} (hN : 1 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
  have h2pow : 2 ^ N.primeFactors.card ≤ N := by
    have hprod_le : ∏ _q ∈ N.primeFactors, 2 ≤ ∏ q ∈ N.primeFactors, q :=
      Finset.prod_le_prod (fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le)
    have hdvd : ∏ q ∈ N.primeFactors, q ∣ N := Nat.prod_primeFactors_dvd N
    have hleN : ∏ q ∈ N.primeFactors, q ≤ N := Nat.le_of_dvd hN hdvd
    simpa [Finset.prod_const] using le_trans hprod_le hleN
  have h2powR : (2 : ℝ) ^ N.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast h2pow
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  have hlog_pow : (N.primeFactors.card : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ N.primeFactors.card) := by
    rw [Real.log_pow]
  rw [hlog_pow]
  exact Real.log_le_log (by positivity) h2powR

/-- All four elementary remainder terms `1 + √N + N^{1 - aε/(a-1)} + ω(N)` are
eventually `≤ η * chenMainScale C2_twin N` for any `η > 0` and `C2_twin > 0`. -/
theorem elementary_errors_eventually_le
    {C2_twin : ℝ} (hC : 0 < C2_twin)
    {a ε η : ℝ} (ha_lo : 3 / 2 < a) (heps : 0 < ε) (_heps_hi : ε < (a - 1) / (3 * a))
    (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      1 + (Nat.sqrt N : ℝ) + (N : ℝ) ^ (1 - a * ε / (a - 1)) + (N.primeFactors.card : ℝ) ≤
        η * chenMainScale C2_twin N := by
  have ha1 : 0 < a - 1 := by linarith
  have ha0 : 0 < a := by linarith
  have hδ : 0 < a * ε / (a - 1) := by positivity
  have hratio_main : Filter.Tendsto
      (fun N : ℕ => (N : ℝ) ^ (1 - a * ε / (a - 1)) / ((N : ℝ) / (Real.log (N : ℝ)) ^ 2))
      Filter.atTop (nhds 0) := by
    have ht := (tendsto_log_sq_div_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
    refine ht.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    simp only [Function.comp_apply]
    rw [div_div_eq_mul_div, Real.rpow_sub hN0, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hN0 _).ne']
  have hratio_sqrt : Filter.Tendsto
      (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ) / ((N : ℝ) / (Real.log (N : ℝ)) ^ 2))
      Filter.atTop (nhds 0) := by
    have ht := (tendsto_log_sq_div_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    refine ht.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hsqN : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hN0]
      norm_num
    simp only [Function.comp_apply]
    rw [div_div_eq_mul_div]
    calc (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ (1 / 2 : ℝ)
        = ((Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (1 / 2 : ℝ)) / ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by
          field_simp [(Real.rpow_pos_of_pos hN0 _).ne']
      _ = (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by
          rw [hsqN]; ring
  have hratio_one : Filter.Tendsto
      (fun N : ℕ => (1 : ℝ) / ((N : ℝ) / (Real.log (N : ℝ)) ^ 2))
      Filter.atTop (nhds 0) := by
    have ht := (tendsto_log_sq_div_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    refine ht.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N _
    simp [Function.comp_apply, one_div, inv_div]
  have hratio_log : Filter.Tendsto
      (fun N : ℕ => (Real.log (N : ℝ) / Real.log 2) / ((N : ℝ) / (Real.log (N : ℝ)) ^ 2))
      Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x) Filter.atTop (nhds 0) := by
      have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)
      have h3 : (fun x : ℝ => (Real.log x) ^ 3) =o[Filter.atTop] fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ 3 := by
        have h2 := h1.mul h1
        simpa [pow_succ, mul_assoc] using h2.mul h1
      have h3eq : (fun x : ℝ => (Real.log x) ^ 3) =o[Filter.atTop] fun x : ℝ => x := by
        refine h3.trans_eventuallyEq ?_
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
        norm_num
      exact h3eq.tendsto_div_nhds_zero
    have ht' : Filter.Tendsto (fun N : ℕ => ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) / Real.log 2)
        Filter.atTop (nhds 0) := by
      simpa using (ht.comp tendsto_natCast_atTop_atTop).div_const (Real.log 2)
    refine ht'.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hlog0 : Real.log (N : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    field_simp [hlog0, hN0]
  have hc_pos : 0 < η * C2_twin / 4 := by positivity
  have h1 := hratio_one.eventually (gt_mem_nhds hc_pos)
  have h2 := hratio_sqrt.eventually (gt_mem_nhds hc_pos)
  have h3 := hratio_main.eventually (gt_mem_nhds hc_pos)
  have h4 := hratio_log.eventually (gt_mem_nhds hc_pos)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h1.and (h2.and (h3.and (h4.and (Filter.eventually_ge_atTop 4)))))
  refine ⟨max N₀ 4, fun N hN => ?_⟩
  rcases hN₀ N (le_trans (le_max_left _ _) hN) with ⟨e1, e2, e3, e4, hN4⟩
  have hN1 : 1 ≤ N := by omega
  have hscale_pos : 0 < (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    positivity
  have b1 : (1 : ℝ) ≤ (η * C2_twin / 4) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
    le_of_lt ((div_lt_iff₀ hscale_pos).mp e1)
  have b2_pre : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (η * C2_twin / 4) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
    le_of_lt ((div_lt_iff₀ hscale_pos).mp e2)
  have b2 : (Nat.sqrt N : ℝ) ≤ (η * C2_twin / 4) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    have hsq : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq]
      exact_mod_cast Nat.sqrt_le N
    exact le_trans hsq b2_pre
  have b3 : (N : ℝ) ^ (1 - a * ε / (a - 1)) ≤ (η * C2_twin / 4) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
    le_of_lt ((div_lt_iff₀ hscale_pos).mp e3)
  have b4 : (N.primeFactors.card : ℝ) ≤ (η * C2_twin / 4) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
    le_trans (card_primeFactors_le_log_div_log_two hN1) (le_of_lt ((div_lt_iff₀ hscale_pos).mp e4))
  have hmain : (η * C2_twin) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤ η * chenMainScale C2_twin N := by
    unfold chenMainScale
    rw [mul_div_assoc]
    have hsing := le_goldbachSingularC hC.le N
    nlinarith
  linarith

end OnePlusA
