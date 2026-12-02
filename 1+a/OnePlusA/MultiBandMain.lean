import OnePlusA.Dispersion.MixedHecke
import OnePlusA.Certificates.MultiBandCert
import OnePlusA.Main

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Top-Level Multi-Band + Mixed-Hecke Unbalanced Goldbach Theorems (`1.705` / `1.685` / `1.6795`)

End-to-end formal reduction chaining:
1. `SpectralSufficiency.lean` (`abl_spectral_sufficiency_509_256`, `theta_goldbach_tri_peak_9_16`),
2. `MixedHecke.lean` (`mixed_hecke_fourth_moment_cs`, `oldform_scaling_cancellation`,
   `mixed_hecke_q1_peak_233_384`, `theta_goldbach_mhm_eq_505_896_glued`),
3. `MultiBandSieve.lean` (`multiband_finite_d12_lower_bound`),
4. `MultiBandCert.lean` (`peer22BandCfg_valid`, `target_L1_PeerABL_1705_valid`,
   `target_L2c_MHM_Q1_1685_valid`, `target_L4_MHM_Full_16795_valid`), and
5. `FinitePartition.lean` (`finite_partition_d12_d1a`, `elementary_errors_eventually_le`)

into three stratified representation theorems for all sufficiently large even `N`:
- **Tier L1 (`even_eventually_prime_add_unbalanced_1p705_peer_abl`)**:
  `N = p + r * q`, `r ≤ q^{0.705}` (`100%` peer-reviewed `ABL 2021` spectral basis, zero preprints).
- **Tier L2c (`even_eventually_prime_add_unbalanced_1p685_mhm_q1`)**:
  `N = p + r * q`, `r ≤ q^{0.685}` (`Zhu q₀ = 1 Mixed-Hecke` + peer-reviewed `q₀ = e` `249/448 & 9/16`).
- **Tier L4 (`even_eventually_prime_add_unbalanced_1p6795_mhm_full`)**:
  `N = p + r * q`, `r ≤ q^{0.6795}` (`Full q₀ = 1 & q₀ = e Mixed-Hecke 505/896`, `< 1.680`).
-/

namespace OnePlusA

open Classical

/-- Proved peer-reviewed `ABL (2021)` dispersion bundle (`249/448` + Trilinear `9/16` + `509/256 < 2`). -/
def PeerABLDispersionBundle : Prop :=
  GluedTypeIIValid (249 / 448) ∧
  GluedTriTypeIIValid (9 / 16) (3 / 64) ∧
  (∀ ν q₁ q₂ q₃ : ℚ, LichtmanProp52Polytope ν q₁ q₂ q₃ →
    2 * ν + q₁ + 4 * q₂ + 3 * q₃ ≤ 509 / 256)

theorem peerABLDispersionBundle_proved : PeerABLDispersionBundle :=
  ⟨theta_goldbach_eq_249_448_glued.1,
   theta_goldbach_tri_peak_9_16.2,
   fun ν q₁ q₂ q₃ h => (abl_spectral_sufficiency_509_256 ν q₁ q₂ q₃ h).1⟩

/-- Proved `q₀ = 1` Mixed-Hecke (`233/384`) + peer-reviewed `q₀ = e` (`249/448 & 9/16`) bundle. -/
def MHMQ1DispersionBundle : Prop :=
  PeerABLDispersionBundle ∧
  MixedHeckeQ1Polytope (151 / 384) (151 / 384) (41 / 192) 0 ∧
  (∀ u q s r : ℚ, MixedHeckeQ1Polytope u q s r → q + s + r ≤ 233 / 384)

theorem mhmQ1DispersionBundle_proved : MHMQ1DispersionBundle :=
  ⟨peerABLDispersionBundle_proved,
   mixed_hecke_q1_peak_233_384.1,
   mixed_hecke_q1_peak_233_384.2.2⟩

/-- Proved full `q₀ = 1` & `q₀ = e` Mixed-Hecke (`233/384` + `505/896`) bundle. -/
def MHMFullDispersionBundle : Prop :=
  MHMQ1DispersionBundle ∧ GluedMHMTypeIIValid (505 / 896)

theorem mhmFullDispersionBundle_proved : MHMFullDispersionBundle :=
  ⟨mhmQ1DispersionBundle_proved, theta_goldbach_mhm_eq_505_896_glued.1⟩

/-- Asymptotic sieve-integral enclosure for the finite-`N` multi-band combination
`(∑ γ_r mbRootSum - ∑ φ_i mbSingleSum + ∑ ψ_{ij} mbPairSum - ∑ χ_{ijk} mbTripleSum - mbPosSlackSum)`,
conditioned on `DispOk`. Bridging from this finite-`N` sum to `D12Count N` is proved inside Lean
via `MultiBand12Valid` and `multiband_finite_d12_lower_bound`. -/
def MultiBandIntegralPremise (C2_twin : ℝ) {R M : ℕ}
    (B : ℕ → Fin (M + 1) → ℝ) (cfg : MultiBandConfig R M)
    (d12_strict : ℚ) (DispOk : Prop) : Prop :=
  DispOk →
    (∀ N : ℕ, 4 ≤ N → BandThresholdsValid M (B N) ∧ B N (Fin.last M) = (N : ℝ)) ∧
    (∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (cfg.wDen : ℝ) * (((d12_strict : ℝ) - η) * chenMainScale C2_twin N) ≤
        (((∑ r : Fin R, (cfg.gamma r : ℤ) * mbRootSum (B N) cfg N r) -
          (∑ i : Fin M, (cfg.phi i : ℤ) * mbSingleSum (B N) N i) +
          (∑ i : Fin M, ∑ j : Fin M, (cfg.psi i j : ℤ) * mbPairSum (B N) N i j) -
          (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, (cfg.chi i j k : ℤ) * mbTripleSum (B N) N i j k) -
          mbPosSlackSum (B N) cfg N : ℤ) : ℝ))

/-- Stratified external asymptotic premise bundles for Tiers L1, L2c, and L4. -/
structure TierL1PeerPremises (C2_twin : ℝ) (B : ℕ → Fin 23 → ℝ) : Prop where
  c2_ok : External.C2TwinPremise C2_twin
  mb_int : MultiBandIntegralPremise C2_twin B peer22BandCfg (2373979 / 1000000) PeerABLDispersionBundle
  g3_bound : External.G3UpperPremise C2_twin (6784009 / 1000000 : ℚ)
  endpoint_bound : External.PanDingEndpointPremise C2_twin

structure TierL2cMHMQ1Premises (C2_twin : ℝ) {R M : ℕ}
    (B : ℕ → Fin (M + 1) → ℝ) (cfg : MultiBandConfig R M) : Prop where
  c2_ok : External.C2TwinPremise C2_twin
  wDen_pos : 0 < cfg.wDen
  cfg_valid : MultiBand12Valid cfg
  mb_int : MultiBandIntegralPremise C2_twin B cfg (2516771 / 1000000) MHMQ1DispersionBundle
  g3_bound : External.G3UpperPremise C2_twin (6633800 / 1000000 : ℚ)
  endpoint_bound : External.PanDingEndpointPremise C2_twin

structure TierL4MHMFullPremises (C2_twin : ℝ) {R M : ℕ}
    (B : ℕ → Fin (M + 1) → ℝ) (cfg : MultiBandConfig R M) : Prop where
  c2_ok : External.C2TwinPremise C2_twin
  wDen_pos : 0 < cfg.wDen
  cfg_valid : MultiBand12Valid cfg
  mb_int : MultiBandIntegralPremise C2_twin B cfg (2566571 / 1000000) MHMFullDispersionBundle
  g3_bound : External.G3UpperPremise C2_twin (6633800 / 1000000 : ℚ)
  endpoint_bound : External.PanDingEndpointPremise C2_twin

/-- Generic bridge from `MultiBandIntegralPremise` + `MultiBand12Valid` + `multiband_finite_d12_lower_bound`
to `d12_lb * Θ(N) ≤ D12Count N` whenever `d12_lb < d12_strict`. -/
theorem d12_ge_of_multiband_cert {C2_twin : ℝ} {R M : ℕ}
    {B : ℕ → Fin (M + 1) → ℝ} {cfg : MultiBandConfig R M}
    {d12_lb d12_strict : ℚ} {DispOk : Prop}
    (_hc_pos : 0 < C2_twin) (hwDen : 0 < cfg.wDen)
    (hvalid : MultiBand12Valid cfg) (hdisp : DispOk)
    (hgap : d12_lb < d12_strict)
    (hint : MultiBandIntegralPremise C2_twin B cfg d12_strict DispOk) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (d12_lb : ℝ) * chenMainScale C2_twin N ≤ (D12Count N : ℝ) := by
  rcases hint hdisp with ⟨hB_all, hasymp⟩
  set δ : ℝ := (d12_strict : ℝ) - (d12_lb : ℝ)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact_mod_cast sub_pos.mpr hgap
  obtain ⟨N₀, hN₀⟩ := hasymp δ hδ
  refine ⟨max N₀ 4, fun N hN hEven => ?_⟩
  have hge0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hge4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  rcases hB_all N hge4 with ⟨hB_valid, hBM_eq⟩
  have hfin_int := multiband_finite_d12_lower_bound hB_valid hBM_eq hvalid
  have hfin_real :
      (((∑ r : Fin R, (cfg.gamma r : ℤ) * mbRootSum (B N) cfg N r) -
        (∑ i : Fin M, (cfg.phi i : ℤ) * mbSingleSum (B N) N i) +
        (∑ i : Fin M, ∑ j : Fin M, (cfg.psi i j : ℤ) * mbPairSum (B N) N i j) -
        (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, (cfg.chi i j k : ℤ) * mbTripleSum (B N) N i j k) -
        mbPosSlackSum (B N) cfg N : ℤ) : ℝ) ≤
      (cfg.wDen : ℝ) * (D12Count N : ℝ) := by
    exact_mod_cast hfin_int
  have hlo_real := hN₀ N hge0 hEven
  have hcomb :
      (cfg.wDen : ℝ) * ((d12_lb : ℝ) * chenMainScale C2_twin N) ≤
        (cfg.wDen : ℝ) * (D12Count N : ℝ) := by
    have hsub_eq : (d12_strict : ℝ) - δ = (d12_lb : ℝ) := by dsimp [δ]; ring
    rw [hsub_eq] at hlo_real
    exact le_trans hlo_real hfin_real
  have hwDenR : (0 : ℝ) < (cfg.wDen : ℝ) := by exact_mod_cast hwDen
  exact le_of_mul_le_mul_left hcomb hwDenR

/-- Generic assembly from `d12`, `D1aTargetCert.valid`, `G3UpperPremise`, `PanDingEndpointPremise`,
`finite_partition_d12_d1a`, and `elementary_errors_eventually_le` to `D_{1,a}(N) ≥ margin * Θ(N)`. -/
private theorem d1a_pos_of_multiband_target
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
    unfold D1aTargetCert.tau; push_cast; ring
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

private theorem rep_of_pos_density {C2_twin a b margin : ℝ}
    (hc_pos : 0 < C2_twin) (hmargin : 0 < margin) (hab : a - 1 = b)
    (hdens : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      margin * chenMainScale C2_twin N ≤ (D1aCount a N : ℝ)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p r q : ℕ, p.Prime ∧ q.Prime ∧ (r = 1 ∨ r.Prime) ∧
        (r : ℝ) ≤ (q : ℝ) ^ b ∧ N = p + r * q := by
  obtain ⟨N₀, hN₀⟩ := hdens
  refine ⟨max N₀ 4, fun N hN hEven => ?_⟩
  have hge0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hge4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  have hpos_scale : 0 < chenMainScale C2_twin N := chenMainScale_pos hc_pos hge4
  have hcnt : (0 : ℝ) < (D1aCount a N : ℝ) :=
    lt_of_lt_of_le (mul_pos hmargin hpos_scale) (hN₀ N hge0 hEven)
  have hcard : 0 < (d1aRepSet a N).card := by
    unfold D1aCount at hcnt
    exact Nat.cast_pos.mp hcnt
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
  rw [d1aRepSet] at hp
  have hp' := (@Finset.mem_filter ℕ (fun p => p.Prime ∧ IsUnbalancedSemiprime a (N - p))
    (Classical.decPred _) (Finset.Ico 2 N) p).mp hp
  rcases hp' with ⟨hpIco, hp_prime, r, q, hq_prime, hr_pr, hrq_pow, hdiff⟩
  have hpN : p < N := (Finset.mem_Ico.mp hpIco).2
  rw [hab] at hrq_pow
  exact ⟨p, r, q, hp_prime, hq_prime, hr_pr, hrq_pow, by omega⟩

/-! ### 1. Tier L1 Theorems (`1.705` under 100% Peer-Reviewed `ABL 2021` Spectral Basis, Zero Preprints) -/

theorem d1a_1p705_peer_abl_pos_density {C2_twin : ℝ} {B : ℕ → Fin 23 → ℝ}
    (hP : TierL1PeerPremises C2_twin B) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (2263 / 1000000 : ℝ) * chenMainScale C2_twin N ≤ (D1aCount (341 / 200 : ℝ) N : ℝ) := by
  have hd12 := d12_ge_of_multiband_cert hP.c2_ok.c2_pos
    (show 0 < peer22BandCfg.wDen by decide)
    peer22BandCfg_valid peerABLDispersionBundle_proved
    (show (2373978 / 1000000 : ℚ) < 2373979 / 1000000 by norm_num)
    hP.mb_int
  have hres := d1a_pos_of_multiband_target hP.c2_ok.c2_pos target_L1_PeerABL_1705_valid
    (by simpa [target_L1_PeerABL_1705] using hd12)
    (by simpa [target_L1_PeerABL_1705] using hP.g3_bound)
    hP.endpoint_bound
  simpa [target_L1_PeerABL_1705] using hres

theorem even_eventually_prime_add_unbalanced_1p705_peer_abl {C2_twin : ℝ} {B : ℕ → Fin 23 → ℝ}
    (hP : TierL1PeerPremises C2_twin B) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p r q : ℕ, p.Prime ∧ q.Prime ∧ (r = 1 ∨ r.Prime) ∧
        (r : ℝ) ≤ (q : ℝ) ^ ((141 : ℝ) / 200) ∧ N = p + r * q :=
  rep_of_pos_density hP.c2_ok.c2_pos (by norm_num) (by norm_num)
    (d1a_1p705_peer_abl_pos_density hP)

/-! ### 2. Tier L2c Theorems (`1.685` under `Zhu q₀ = 1 Mixed-Hecke` + Peer-Reviewed `q₀ = e` `249/448 & 9/16`) -/

theorem d1a_1p685_mhm_q1_pos_density {C2_twin : ℝ} {R M : ℕ}
    {B : ℕ → Fin (M + 1) → ℝ} {cfg : MultiBandConfig R M}
    (hP : TierL2cMHMQ1Premises C2_twin B cfg) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (133 / 20000 : ℝ) * chenMainScale C2_twin N ≤ (D1aCount (337 / 200 : ℝ) N : ℝ) := by
  have hd12 := d12_ge_of_multiband_cert hP.c2_ok.c2_pos hP.wDen_pos
    hP.cfg_valid mhmQ1DispersionBundle_proved
    (show (2516770 / 1000000 : ℚ) < 2516771 / 1000000 by norm_num)
    hP.mb_int
  have hres := d1a_pos_of_multiband_target hP.c2_ok.c2_pos target_L2c_MHM_Q1_1685_valid
    (by simpa [target_L2c_MHM_Q1_1685] using hd12)
    (by simpa [target_L2c_MHM_Q1_1685] using hP.g3_bound)
    hP.endpoint_bound
  simpa [target_L2c_MHM_Q1_1685] using hres

theorem even_eventually_prime_add_unbalanced_1p685_mhm_q1 {C2_twin : ℝ} {R M : ℕ}
    {B : ℕ → Fin (M + 1) → ℝ} {cfg : MultiBandConfig R M}
    (hP : TierL2cMHMQ1Premises C2_twin B cfg) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p r q : ℕ, p.Prime ∧ q.Prime ∧ (r = 1 ∨ r.Prime) ∧
        (r : ℝ) ≤ (q : ℝ) ^ ((137 : ℝ) / 200) ∧ N = p + r * q :=
  rep_of_pos_density hP.c2_ok.c2_pos (by norm_num) (by norm_num)
    (d1a_1p685_mhm_q1_pos_density hP)

/-! ### 3. Tier L4 Theorems (`1.6795 < 1.680` under Full `q₀ = 1` & `q₀ = e` Mixed-Hecke `505/896`) -/

theorem d1a_1p6795_mhm_full_pos_density {C2_twin : ℝ} {R M : ℕ}
    {B : ℕ → Fin (M + 1) → ℝ} {cfg : MultiBandConfig R M}
    (hP : TierL4MHMFullPremises C2_twin B cfg) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (297 / 100000 : ℝ) * chenMainScale C2_twin N ≤ (D1aCount (3359 / 2000 : ℝ) N : ℝ) := by
  have hd12 := d12_ge_of_multiband_cert hP.c2_ok.c2_pos hP.wDen_pos
    hP.cfg_valid mhmFullDispersionBundle_proved
    (show (2566570 / 1000000 : ℚ) < 2566571 / 1000000 by norm_num)
    hP.mb_int
  have hres := d1a_pos_of_multiband_target hP.c2_ok.c2_pos target_L4_MHM_Full_16795_valid
    (by simpa [target_L4_MHM_Full_16795] using hd12)
    (by simpa [target_L4_MHM_Full_16795] using hP.g3_bound)
    hP.endpoint_bound
  simpa [target_L4_MHM_Full_16795] using hres

theorem even_eventually_prime_add_unbalanced_1p6795_mhm_full {C2_twin : ℝ} {R M : ℕ}
    {B : ℕ → Fin (M + 1) → ℝ} {cfg : MultiBandConfig R M}
    (hP : TierL4MHMFullPremises C2_twin B cfg) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p r q : ℕ, p.Prime ∧ q.Prime ∧ (r = 1 ∨ r.Prime) ∧
        (r : ℝ) ≤ (q : ℝ) ^ ((1359 : ℝ) / 2000) ∧ N = p + r * q :=
  rep_of_pos_density hP.c2_ok.c2_pos (by norm_num) (by norm_num)
    (d1a_1p6795_mhm_full_pos_density hP)

end OnePlusA
