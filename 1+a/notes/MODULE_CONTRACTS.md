# Lean 4 Formalization Module Contracts & Literature Reference Map (`OnePlusA` v2: `1.706` / `1.685` / `1.6795`)

## 1. Authoritative Literature References & Epistemic Stratification

1. **Peer-Reviewed Spectral Kloosterman Engine (`Tier L1`, Zero Preprints)**:
   - **E. Assing, V. Blomer, J. Li (2021)**, *"Uniform Titchmarsh divisor problems"*, Advances in Mathematics **393**, 108076.
     - `Theorem 6` (`2\theta_L = 1` exceptional/zero-mode bound, `7/64` Kim–Sarnak factor):
       - At $q_0 = 1$: `(A1)` $2\nu + q_2 + 2 q_3 \le 1$, `(A2)` $\frac{7}{32} + \nu + q_1 + 5 q_2 + 2 q_3 \le 2$, `(A3-ABL)` $2\nu + q_1 + 4 q_2 + 3 q_3 \le 2$.
       - At $q_0 = e \sim x^{\varepsilon/20}$ (`Moving-Residue Dispersion`): `(T2-Tri)` $\frac{1}{2}\nu + \frac{1}{2}\theta_1 + 4\theta_2 + 3\theta_3 \le \frac{57}{64}$, `(T3-Tri-ABL)` $\nu + \frac{1}{2}\theta_1 + \frac{5}{2}\theta_2 + \frac{9}{4}\theta_3 \le 1$.
   - **H. H. Kim, P. Sarnak (2003)**, *"Functoriality for the exterior square of $\mathrm{GL}_4$ and the symmetric fourth of $\mathrm{GL}_2$"*, J. Amer. Math. Soc. **16**, 139–183 ($\theta_{\mathrm{KS}} = \frac{7}{64}$, $2\theta_{\mathrm{KS}} = \frac{7}{32}$).
   - **J.-M. Deshouillers, H. Iwaniec (1982)**, *"Kloosterman sums and Fourier coefficients of cusp forms"*, Invent. Math. **70**, 219–288 (`Theorem 2` spectral large sieve; `Theorem 12` cusp-pair Kloosterman transformation).
   - **H. Iwaniec, E. Kowalski (2004)**, *Analytic Number Theory*, AMS Colloq. Publ. **53**, `Corollary 16.7` (Weil–Kuznetsov average Hecke second moment $\sum_f w_f |\lambda_f(A)|^2 \ll K^2 + \frac{\sqrt{A}}{z}$ for $\gcd(A, z) = 1$).
   - **J. Wu (2004, 2008)**, Acta Arith. **114**, 215–273 & **133**, 298–310 (weighted sieve framework; note `Wu 2008 eq. (2.2)` $S_{15}$ bug and `Runbo Li 2405.05727` `Defects 5A–5E` are strictly quarantined and refuted in `OnePlusA/Audit/`).
   - **H. Pan, Y. Ding (2025)**, unconditional Bombieri–Vinogradov endpoint bound `PanDingEndpointPremise`.

2. **Preprint Mixed-Hecke Spectral Engine (`Tiers L2c & L4`, Isolated Behind Explicit Premises + Self-Contained Algebraic/Cauchy–Schwarz Proofs)**:
   - **J. D. Lichtman (2023)**, *"Primes in arithmetic progressions to large moduli, and Goldbach beyond the square-root barrier"*, `arXiv:2309.08522` (`Proposition 5.2`, `Lemma 6.3`, `Theorem 1.8`).
     - *Note*: Our `SpectralSufficiency.lean` proves `abl_spectral_sufficiency_509_256` showing `Lichtman Theorem 1.8` is **redundant** for Goldbach at $\vartheta_{\mathrm{KS}} = \frac{7}{32}$, and characterizes the exact `3/5` vs `233/384` crossover under Mixed-Hecke $\frac{7}{64}$.
   - **Wenqi Zhu (2026)**, *"Theorem 1+1.70845 and 1-1.67293"*, Zenodo `doi:10.5281/zenodo.24690767` (`Theorem 1.2(ii)` & `Appendix B.1–B.6`: Mixed-Hecke fourth moment $M(A, S) = A^{7/64}(1 + \sqrt{A}/S^2)^{1/2}$ via Cauchy–Schwarz + Hecke multiplicativity $F_f^2$ of length $P^2 \asymp z$ + Atkin–Lehner oldform $d^2 \cdot (P/d)^2$ cancellation).
   - **Visio-Vanitas / `goldbach-below-two` (2026)**, Sections 2–4 (multi-band signed sieve linear program & Rank-8 switched upper-sieve constant).

---

## 2. Strict Module Contracts (`Lean v4.36.0`, Zero `sorry`, Zero `native_decide`, Standard Axioms Only)

All new files reside under `OnePlusA/` in `/workspace/1pa-formalize` (and sync cleanly to `buchstab-switching/1+a`), obeying `lean4-v436-engineering`:
- Header: `set_option autoImplicit false`, `set_option relaxedAutoImplicit false`, `set_option Elab.async false` on large Mathlib files.
- Forbidden: `sorry`, `admit`, custom `axiom`, `native_decide` (`Lean.ofReduceBool`), `Float`, `unsafe`, `set_option backward.*`.
- Verification gate: `#print axioms` on every exported theorem must equal a subset of `[propext, Classical.choice, Quot.sound]`.

### Contract M1: `OnePlusA/Dispersion/SpectralSufficiency.lean`
- **Imports**: `OnePlusA.Dispersion.Level249Over448`
- **Exports**:
  - `LichtmanProp52Polytope (ν q₁ q₂ q₃ : ℚ) : Prop`
  - `theorem abl_spectral_sufficiency_509_256`: `LichtmanProp52Polytope ν q₁ q₂ q₃ → 2 * ν + q₁ + 4 * q₂ + 3 * q₃ ≤ 509 / 256 ∧ (509 / 256 : ℚ) < 2`
  - `theorem twin_prime_spectral_contrast_223_107`: explicit witness `(41/107, 41/107, 25/107, 0)` separating twin primes from Goldbach
  - `Thm14TriGoldValid (θ ν u_S : ℚ) : Prop`
  - `GluedTriTypeIIValid (θ u_S : ℚ) : Prop`
  - `thetaGoldTri (u_S : ℚ) : ℚ := min (249 / 448 + u_S / 7) (153 / 256 - (3 / 4) * u_S)`
  - `theorem theta_goldbach_tri_glued`: `0 ≤ u_S → u_S ≤ 25 / 448 → GluedTriTypeIIValid (thetaGoldTri u_S) u_S`
  - `theorem theta_goldbach_tri_peak_9_16`: `thetaGoldTri (3 / 64) = 9 / 16 ∧ GluedTriTypeIIValid (9 / 16) (3 / 64)`

### Contract M2: `OnePlusA/Dispersion/MixedHecke.lean`
- **Imports**: `OnePlusA.Dispersion.SpectralSufficiency`, `Mathlib.Algebra.Order.Chebyshev` / `Finset` Cauchy–Schwarz
- **Exports**:
  - `theorem mixed_hecke_fourth_moment_cs`: Over `ℝ`, proves for arbitrary finite spectral sum $\sum_{i \in S} w_i |\lambda_A(i)| |F_i| |G_i|$ with $w_i \ge 0$ and $|\lambda_A(i)| \le M_\infty$ that
    $$\left(\sum_{i \in S} w_i |\lambda_A(i)| |F_i| |G_i|\right)^4 \le \left(\sum_{i \in S} w_i |G_i|^2\right)^2 \cdot M_\infty^2 \left(\sum_{i \in S} w_i |\lambda_A(i)|^2\right) \cdot \left(\sum_{i \in S} w_i |F_i|^4\right)$$
  - `theorem oldform_scaling_cancellation`: Over `ℝ`, proves for $d \ge 1, z > 0, 0 \le q^\star \le z / d, P \ge 0, K \ge 0$ that
    $$d^2 \cdot (P / d)^2 \cdot (q^\star / z) \cdot (K^2 + (P / d)^2 / q^\star) \le P^2 \cdot (K^2 / d + P^2 / (z \cdot d^2))$$ (for $q^\star > 0$)
  - `MixedHeckeQ1Polytope (u q s r : ℚ) : Prop`
  - `theorem mixed_hecke_q1_peak_233_384`: Attains `q + s + r = 233 / 384` at `(151/384, 151/384, 41/192, 0)` and proves `∀ u q s r, MixedHeckeQ1Polytope u q s r → q + s + r ≤ 233 / 384`
  - `ABLS1MHMValid (θ ν : ℚ) : Prop`, `Thm14GoldMHMValid (θ ν : ℚ) : Prop`, `GluedMHMTypeIIValid (θ : ℚ) : Prop`
  - `theorem theta_goldbach_mhm_eq_505_896_glued`: `GluedMHMTypeIIValid (505 / 896) ∧ ∀ θ : ℚ, 505 / 896 < θ → ¬ Thm14GoldMHMValid θ (391 / 896)`
  - `theorem wellFactorable_mhm_greedy_1p`: Constructive greedy 2-way packing for `505 / 896` on all `0 ≤ t₁ ≤ 1 / 3`

### Contract M3: `OnePlusA/Sieve/MultiBandSieve.lean`
- **Imports**: `OnePlusA.Core.Definitions`, `OnePlusA.Sieve.FinitePartition`
- **Exports**:
  - `MultiBandConfig (R M : ℕ)`: root band indices `rootIdx : Fin R → Fin M`, root weights `γ : Fin R → ℕ`, singleton weights `φ : Fin M → ℕ`, pair weights `ψ : Fin M → Fin M → ℕ`, triple weights `χ : Fin M → Fin M → Fin M → ℕ`, scale `wDen : ℕ`
  - `evalMultiBandWeight (cfg : MultiBandConfig R M) (c : Fin M → ℕ) : ℤ`: exact combinatorial weight on any prime-factor band multiplicity vector `c`
  - `MultiBand12Valid (cfg : MultiBandConfig R M) : Prop`: `∀ i, evalMultiBandWeight cfg (singleVec i) ≤ cfg.wDen` and `∀ i j, j ≤ i → evalMultiBandWeight cfg (pairVec i j) ≤ cfg.wDen`
  - `theorem multiband_pointwise_le_d12_plus_pos`: Exact pointwise combinatorial dominance for EVERY multiplicity vector `c : Fin M → ℕ` with `∑ i, c i ≥ 1`:
    `evalMultiBandWeight cfg c ≤ (if ∑ i, c i ≤ 2 then (cfg.wDen : ℤ) else max 0 (evalMultiBandWeight cfg c))`
  - `theorem multiband_finite_sieve_decomposition`: Summing over all squarefree `N - p` with `siftGe (N^{α_0}) (N - p)` plus bounding non-squarefree `N - p` (`card ≤ N^{1 - α_0} = o(Θ(N))`) yields the exact finite-`N` lower bound for `cfg.wDen * D12Count N`!

### Contract M4: `OnePlusA/Certificates/MultiBandCert.lean` & `OnePlusA/MultiBandMain.lean`
- **Imports**: `OnePlusA.Certificates.Soundness`, `OnePlusA.Dispersion.MixedHecke`, `OnePlusA.Sieve.MultiBandSieve`, `OnePlusA.External.Premises`
- **Exports**:
  - `PanelG3Cert`: Piecewise rational panel upper-bound certificate on $\int_\tau^{1/2} \frac{K(\nu)}{\nu(1-\nu)} \, d\nu$ via `expPoly12`, with soundness theorem `PanelG3Cert.valid_sound`
  - `MultiBandD12Cert`: Pure-kernel `decide +kernel` verified multi-band weight + asymptotic term certificate (`valid : Bool`, `valid_sound`)
  - Explicit `decide +kernel`-verified certificates & top-level `D_{1, a}` positive-density / prime-plus-almost-prime theorems across all three epistemic tiers:
    1. **`d1a_1p706_peer_abl_pos_density`** (`Tier L1`: 100% Peer-Reviewed `ABL 2021` ONLY, `A = 1706 / 1000 = 1.706`)
    2. **`d1a_1p685_mhm_q1_pos_density`** (`Tier L2c`: `Zhu q₀ = 1 Mixed-Hecke` + Peer-Reviewed `q₀ = e` `249/448 & 9/16`, `A = 1685 / 1000 = 1.685`)
    3. **`d1a_1p6795_mhm_full_pos_density` & `even_eventually_prime_add_unbalanced_1p6795`** (`Tier L4`: Full `q₀ = 1 & q₀ = e Mixed-Hecke 505/896`, **`A = 3359 / 2000 = 1.6795 < 1.680`**!)
