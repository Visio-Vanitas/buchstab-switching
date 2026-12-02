# `1+a/` (`OnePlusA`) — Lean 4 (`v4.36.0`) + `lake comparator` Formalization of `X34`

Formalizes in Lean 4 (`leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with **zero `sorry`**, **zero custom `axiom`**, and **zero `native_decide`**:

1. **Moving-Residue Type-II Gluing (`θ_Gold = 249/448`):** Exact rational gluing of `Assing–Blomer–Li (2021) Theorem 6` (`S = 1`, `[1/3, 199/448]`) and `Theorem 1.4-Goldbach` (`[199/448, 1/2]`), sharpness of `249/448`, `t = 25/112` crossover, and constructive 2-way greedy well-factorable splitting (`wellFactorable_greedy_1p`, `wellFactorable_greedy_2p`).
2. **Explicit 7-Prime Refutation of `arXiv:2405.05727v4 Lemma 2.1(iii)` (`Finding 5B`):** Formal proof (`runbo_li_lemma_2_1_iii_counterexample`) that `(21/200, (69/1000)^6)` at `u = 100/1149` satisfies `D_7^well` and even-index `D^-` strictly at `θ_claim = 273929/459600`, while all `2^7 = 128` subset sums miss the critical interval `[44129/229800, 541609/2757600]`.
3. **Exact Finite-`N` Partition (`T1-RL Lemma 1.1`):** Zero-premise proof (`finite_partition_d12_d1a`) partitioning `chenRepSet N` into `d1aRepSet a N`, `g3CoreSet N τ ε`, `eEndSet N τ ε`, and elementary error sets `1 + √N + N^{1 - aε/(a-1)} + ω(N)`, plus asymptotic disposal `elementary_errors_eventually_le` into `o(chenMainScale C2_twin N)`.
4. **Pure-Integer Interval Certificates & Degree-12 Taylor `exp`/`log` Verification:** `SCALE = 10^18` outward-rounded certifier (`scripts/certify_x34_thm14_goldbach_d12.py`), `10^9`-scaled exact rational witnesses in `OnePlusA/Certificates/Data.lean` (`by decide`), and rigorous `Real.log` / `Real.exp` verification via `Real.sum_le_exp_of_nonneg` in `OnePlusA/Certificates/Soundness.lean`.
5. **Conditional Sieve Reductions & Effectivity (`OnePlusA/Main.lean`):**
   - `d12_pairA_ge_2p248215`: $D_{1,2}(N) \ge 2.248215\,\Theta(N)$ (Pair A `(100/1149, 50/309)`, $H = h = 0$)
   - `d12_pairB_ge_2p266532`: $D_{1,2}(N) \ge 2.266532\,\Theta(N)$ (Pair B `(2/25, 5/32)`, $H = h = 0$, closed-form $S_{11}, S_{12}, S_{13}$)
   - `d1a_1p717_pos_density` & `even_eventually_prime_add_unbalanced_1p717`: $D_{1, 1.717}(N) \ge 0.001071\,\Theta(N)$ and $N = p + r q$ with $r \in \{1\} \cup \mathbb{P}$, $r \le q^{0.717}$ under $\mathcal{K}_1$ (with $\Delta_{\mathrm{ex}}$)
   - `d1a_1p718_raw_pos_density`: $D_{1, 1.718}(N) \ge 0.007917\,\Theta(N)$ ($\mathcal{K}_{\mathrm{raw}}$, no $\Delta_{\mathrm{ex}}$)
   - `d1a_1p754_classical_pos_density`: $D_{1, 1.754}(N) \ge 0.007276\,\Theta(N)$ (classical $\mathcal{K} = 8$ `BV-New`)
   - `effective_1p717_of_grh`: effective threshold $N_0$ under `DirichletLNonvanishingRightOfHalf` (exact match to `k3/` & `k2/`).

## Directory Layout

- `OnePlusA/Core/{MultiplicativeOmega,Defs,Definitions}.lean`
- `OnePlusA/Dispersion/{Defs,Level249Over448}.lean`
- `OnePlusA/Audit/{Defs,Counterexample2405}.lean`
- `OnePlusA/Sieve/FinitePartition.lean`
- `OnePlusA/Certificates/{Types,Data,Soundness}.lean`
- `OnePlusA/External/Premises.lean`
- `OnePlusA/Main.lean`, `OnePlusA.lean`, `AxiomsCheckOnePlusA.lean`
- `comparator/` — standalone challenge (`ChallengeOnePlusAReduction.lean`), `reduction.json`, `reduction-export-targets.txt`, `run_comparator.sh`
- `comparator_output.txt` — clean single-run `lake comparator` transcript (`Lean paranoid`, `nanoda`, default kernel + `sorryAx` rehearsal rejection)
- `scripts/certify_x34_thm14_goldbach_d12.py`, `data/certify_x34_thm14_goldbach_d12_output.txt`, `notes/X34-thm14-goldbach-and-repaired-d12-1p717.md`

## Reproduce

```bash
# 1. Pure-integer 10^18 interval certification
python3 scripts/certify_x34_thm14_goldbach_d12.py

# 2. Lean 4.36.0 build, axiom audit & 3-kernel comparator check
lake build OnePlusA
lake env lean AxiomsCheckOnePlusA.lean
bash comparator/run_comparator.sh
```

---

## v2 Extension: Spectral Sufficiency (`509/256`), Trilinear `9/16`, Mixed-Hecke (`233/384` & `505/896`), and General Multi-Band Signed Sieve (`1.705` / `1.685` / `1.6795`)

Five additional Lean 4 (`v4.36.0`) modules (`0` `sorry`, `0` warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only; see `notes/MODULE_CONTRACTS.md` for full literature attribution and epistemic boundaries):

- `OnePlusA/Dispersion/SpectralSufficiency.lean`:
  - `abl_spectral_sufficiency_509_256`: Proves `2ν + q₁ + 4q₂ + 3q₃ ≤ 509/256 < 2` across the entire Goldbach `Proposition 5.2` polytope under peer-reviewed `Assing–Blomer–Li (2021) Theorem 6`, plus twin-prime contrast `twin_prime_spectral_contrast_223_107`.
  - `theta_goldbach_tri_glued` & `theta_goldbach_tri_peak_9_16`: Proves 4-regime trilinear moving-residue gluing peaking at `9/16 = 0.5625` (`u_S = 3/64`).
- `OnePlusA/Dispersion/MixedHecke.lean`:
  - `mixed_hecke_fourth_moment_cs` & `oldform_scaling_cancellation`: Self-contained polynomial Lagrange/Cauchy–Schwarz proof of the Mixed-Hecke fourth-moment `L^∞` exponent halving and Atkin–Lehner oldform `d² · (P/d)²` cancellation (`Wenqi Zhu 2026`, `doi:10.5281/zenodo.24690767`, Appendix B).
  - `mixed_hecke_q1_peak_233_384`, `mixed_hecke_q1_abl_cap_3_5`, `theta_goldbach_mhm_eq_505_896_glued`, `wellFactorable_mhm_greedy_1p`: Exact polytope optimization (`233/384` at `q₀ = 1`) and `q₀ = e` gluing (`505/896 ≈ 0.563616` under `(T3-ABL)`).
- `OnePlusA/Sieve/MultiBandSieve.lean`:
  - `sum_bandMult_eq_omega`, `multiband_pointwise_dominance`, `multiband_finite_d12_lower_bound`: Unconditional finite-`N` combinatorial lower bound for arbitrary `R`-root, `M`-band signed weighted sieves (`γ_r, φ_i, ψ_{ij}, χ_{ijk}`) and `Ω ≥ 3` positive-part slacks.
- `OnePlusA/Certificates/MultiBandCert.lean` (`scripts/gen_multiband_cert.py` + `data/multiband_peer_weights.json`):
  - Symbolic `O(R)` reductions `evalMultiBandWeight_singleVec` / `evalMultiBandWeight_pairVec`, pure-kernel `decide` verification of the 22-band weight configuration `peer22BandCfg_valid` (22 singletons + 253 pairs), and `expPoly12` target certificates (`1.705`, `1.685`, `1.6795`).
- `OnePlusA/MultiBandMain.lean`:
  - Stratified positive-density and unbalanced semiprime representation theorems (`N = p + r q`, `r ≤ q^{a - 1}`):
    - **Tier L1 (`100%` peer-reviewed `ABL 2021` basis)**: `even_eventually_prime_add_unbalanced_1p705_peer_abl` (`a = 1.705`).
    - **Tier L2c (`Zhu q₀ = 1 Mixed-Hecke` + peer-reviewed `q₀ = e` `249/448 & 9/16`)**: `even_eventually_prime_add_unbalanced_1p685_mhm_q1` (`a = 1.685`).
    - **Tier L4 (Full `q₀ = 1 & q₀ = e` Mixed-Hecke `505/896`)**: `even_eventually_prime_add_unbalanced_1p6795_mhm_full` (`a = 1.6795`, conditional on `TierL4MHMFullPremises`; rigorous outward-rounded multi-band quadrature, independent Rank-8 `K ≤ 6.634` certification, and ramified `(m, q) > 1` analytic write-up remain explicit open closure items for `< 1.680`).
