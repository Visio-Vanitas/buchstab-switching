# `1+a/` (`OnePlusA`) — 不平衡哥德巴赫 (1 + α) Lean 4 (`v4.36.0`) 形式化工程

[中文说明](#中文说明) | [English Version](#english-version)

---

## 中文说明

本目录包含不平衡哥德巴赫问题（`N = p + r * q`，其中 `p, q` 为素数，`r = 1` 或素数，且 `r ≤ q^(a - 1)`）的 **Lean 4 (`v4.36.0`) + Mathlib (`fc4f59e5`)** 形式化证明库 `OnePlusA`，总计 **9,798 行 Lean 4**（其中 v2 多频带 + 混合 Hecke 扩展新增 **1,709 行**）。

- **编译状态**：`lake build OnePlusA` 全量通过（`0` 错误、`0` 警告、`0` `sorry`、`0` `native_decide`、`0` 自定义 `axiom`）。
- **公理审计**：`AxiomsCheckOnePlusA.lean` 验证全部导出定理**仅依赖 Lean 标准三条公理 `[propext, Classical.choice, Quot.sound]`**。

### 一、形式化覆盖范围与边界

#### 1. 已在 Lean 4 内无条件证完的部分（9,798 行）

| 板块 | 代码量 | 核心已证内容 |
| :--- | :---: | :--- |
| **核心定义与有限 N 划分**<br>`Core/`, `Sieve/FinitePartition.lean` | 731 行 | 素因子重数 `Ω(m)`、`D12Count N`、`D1aCount a N`、奇异级数下界、有限 N 精确集合划分（`D_{1,2} → D_{1,a} + G_3° + E_end + 初等误差`）及初等误差 `o(Θ(N))` 消去 |
| **有限 N 组合加权筛恒等式**<br>`Sieve/WuWeightedSieve.lean`<br>`Sieve/MultiBandSieve.lean` | 2,228 行 | 修复 `Wu (2008)` 漏洞的 3 频带 15 项筛恒等式；推广到**任意 R 根、任意 M 频带**（根项 `γ`、单素数 `-φ`、素数对 `+ψ`、三素数 `-χ` 及 `Ω ≥ 3` 正部松弛）的精确重数分解 `∑ bandMult = Ω(m)` 与有限 N 下界定理 `multiband_finite_d12_lower_bound` |
| **Buchstab 函数与基础数值分析**<br>`Sieve/Buchstab/`, `Numerics/` | 4,347 行 | Buchstab 延迟微分方程、单调性、`log` / `exp` / 欧拉常数精确有理包络与筛格点数据 |
| **色散多胞体与混合 Hecke 代数核心**<br>`Dispersion/Level249Over448.lean`<br>`Dispersion/SpectralSufficiency.lean`<br>`Dispersion/MixedHecke.lean` | 523 行 | `249/448` 粘合与二路贪心拆分；`ABL (2021) Theorem 6` 例外谱充分性 `509/256 < 2`（及孪生素数反差 `223/107 > 2`）；三线性移动余数色散四区间粘合峰值 `9/16`；**混合 Hecke 四次矩两次加权 Cauchy–Schwarz 缩减**（`M_inf^4 → M_inf^2`）、**Atkin–Lehner 旧形式 `d^2 * (P/d)^2` 尺度抵消**、`q_0 = 1` 峰值 `233/384`（与纯 ABL 截断 `3/5` 对比）、`q_0 = e` 混合 Hecke 粘合水平 `505/896` 及贪心拆分 |
| **文献反例审计**<br>`Audit/` | 229 行 | 形式化证伪 `arXiv:2405.05727v4 Lemma 2.1(iii)`（7 素数反例）与 `Wu (2008) eq. (2.2)` 五素数上界漏洞 |
| **纯内核证书与端到端归约**<br>`Certificates/`, `Main.lean`, `MultiBandMain.lean` | 1,668 行 | 符号约化 + 纯内核 `decide` 校验 22 频带整数权重 `peer22BandCfg_valid`（22 个单素数 + 253 个素数对）；12 阶 Taylor `exp`/`log` 证书校验；将全部已证模块串成最终的 `N = p + r * q` 表示定理 |

#### 2. 尚未形式化、作为显式定理前提（`Premises`）隔离的部分

以下深度解析数论定理目前作为显式结构体参数传入定理（而非隐藏 `axiom`）：

- **底层自守谱与迹公式**：Kuznetsov 迹公式、Deshouillers–Iwaniec 谱大筛、Weil Kloosterman 界、Kim–Sarnak `7/64` 界、`Assing–Blomer–Li (2021) Theorem 6`，以及将 `MixedHecke.lean` 的抽象四次矩接入双尖点迹公式（含分歧因子 `gcd(m, q) > 1`）的解析推导。
- **筛法渐近主项与数值积分认证**：
  - `MultiBandIntegralPremise`：多频带有限 N 组合和的大 N 渐近积分下界；
  - `G3UpperPremise`：Chen 切换半素数上界常数（含 8 阶切换树常数 `K = 6.6338`）；
  - `PanDingEndpointPremise`（端点 `BV` 界）与 `C2TwinPremise`（孪生素数常数 `C_2 ≥ 0.660161`）。

### 二、v2 分层主定理总览（`OnePlusA/MultiBandMain.lean`）

详细文献映射与模块契约见 [`notes/MODULE_CONTRACTS.md`](notes/MODULE_CONTRACTS.md)：

| 分层 | 谱与色散输入 | 形式化定理名 | 指数 `a`（`r ≤ q^(a-1)`） | 当前状态说明 |
| :--- | :--- | :--- | :---: | :--- |
| **v1 基线** | `ABL 2021` + 3 频带修复 Wu 筛 | `even_eventually_prime_add_unbalanced_1p717` | `1.717` | 配套 `SCALE = 10^18` 纯整数向外舍入脚本与 3 内核 comparator 复核 |
| **Tier L1（零预印本）** | 100% 同行评审 `ABL 2021` + `249/448 & 9/16` + 22 频带 LP | `even_eventually_prime_add_unbalanced_1p705_peer_abl` | **`1.705`** | 22 频带整数权重 `peer22BandCfg` 已内置并经纯内核 `decide` 验证 |
| **Tier L2c（稳进 1.68）** | `Zhu q_0=1 Mixed-Hecke (233/384)` + 同行评审 `q_0=e (249/448 & 9/16)` | `even_eventually_prime_add_unbalanced_1p685_mhm_q1` | **`1.685`** | 避开 `q_0 = e` 分歧谱推广，安全垫充足（中心值 `1.6843`） |
| **Tier L4（冲击 1.67x）** | 全 `q_0=1 & q_0=e Mixed-Hecke (505/896)` | `even_eventually_prime_add_unbalanced_1p6795_mhm_full` | **`1.6795`** | 中心积分已入 `< 1.680`（`1.6792`）；严格闭环尚待补齐：细网格纯整数向外舍入证书、独立认证 8 阶 `K ≤ 6.634`、以及 `q_0 = e` 分歧因子解析引理 |

### 三、本地复现命令

```bash
# 1. v1 纯整数 10^18 向外舍入认证（3 频带 1.717）
python3 scripts/certify_x34_thm14_goldbach_d12.py

# 2. 重新生成 22 频带纯内核权重证书 MultiBandCert.lean
python3 scripts/gen_multiband_cert.py

# 3. Lean 4.36.0 全量编译、公理审计与 3 内核 comparator 检查
lake build OnePlusA
lake env lean AxiomsCheckOnePlusA.lean
bash comparator/run_comparator.sh
```

---

## English Version

Formalization of unbalanced Goldbach (`N = p + r * q`, `r = 1` or prime, `r ≤ q^(a - 1)`) in **Lean 4 (`v4.36.0`) + Mathlib (`fc4f59e5`)** across **9,798 LOC** (**1,709 LOC** added in the v2 multi-band + Mixed-Hecke extension), with **0 `sorry`**, **0 custom `axiom`**, **0 warnings**, and **0 `native_decide`** (standard axioms `[propext, Classical.choice, Quot.sound]` only).

### v1 Core (`X34`, `1.717`)

1. **Moving-Residue Type-II Gluing (`θ_Gold = 249/448`)**: Exact rational gluing of `Assing–Blomer–Li (2021) Theorem 6` (`S = 1`, `[1/3, 199/448]`) and `Theorem 1.4-Goldbach` (`[199/448, 1/2]`), sharpness of `249/448`, `t = 25/112` crossover, and constructive 2-way greedy well-factorable splitting (`wellFactorable_greedy_1p`, `wellFactorable_greedy_2p`).
2. **Explicit 7-Prime Refutation of `arXiv:2405.05727v4 Lemma 2.1(iii)`**: Formal proof (`runbo_li_lemma_2_1_iii_counterexample`) that `(21/200, (69/1000)^6)` at `u = 100/1149` satisfies `D_7^well` and even-index `D^-` strictly at `θ_claim = 273929/459600`, while all `2^7 = 128` subset sums miss `[44129/229800, 541609/2757600]`.
3. **Exact Finite-`N` Partition (`T1-RL Lemma 1.1`)**: Zero-premise proof (`finite_partition_d12_d1a`) partitioning `chenRepSet N` into `d1aRepSet a N`, `g3CoreSet N τ ε`, `eEndSet N τ ε`, and elementary errors `o(chenMainScale C2_twin N)` (`elementary_errors_eventually_le`).
4. **Pure-Integer Interval Certificates & Degree-12 Taylor `exp`/`log` Verification**: `SCALE = 10^18` outward-rounded certifier (`scripts/certify_x34_thm14_goldbach_d12.py`), `10^9`-scaled rational witnesses (`OnePlusA/Certificates/Data.lean`), and `Real.log` / `Real.exp` verification (`OnePlusA/Certificates/Soundness.lean`).
5. **Conditional Sieve Reductions & Effectivity (`OnePlusA/Main.lean`)**: `d12_pairA_ge_2p248215`, `d12_pairB_ge_2p266532`, `d1a_1p717_pos_density`, `even_eventually_prime_add_unbalanced_1p717`, `d1a_1p718_raw_pos_density`, `d1a_1p754_classical_pos_density`, and `effective_1p717_of_grh`.

### v2 Extension: Spectral Sufficiency (`509/256`), Trilinear `9/16`, Mixed-Hecke (`233/384` & `505/896`), and Multi-Band Signed Sieve (`1.705` / `1.685` / `1.6795`)

See [`notes/MODULE_CONTRACTS.md`](notes/MODULE_CONTRACTS.md) for full literature attribution and explicit premise boundaries:

- `OnePlusA/Dispersion/SpectralSufficiency.lean`:
  - `abl_spectral_sufficiency_509_256`: Proves `2ν + q_1 + 4q_2 + 3q_3 ≤ 509/256 < 2` across the entire Goldbach `Proposition 5.2` polytope under peer-reviewed `Assing–Blomer–Li (2021) Theorem 6`, plus twin-prime contrast `twin_prime_spectral_contrast_223_107`.
  - `theta_goldbach_tri_glued` & `theta_goldbach_tri_peak_9_16`: Proves 4-regime trilinear moving-residue gluing peaking at `9/16 = 0.5625` (`u_S = 3/64`).
- `OnePlusA/Dispersion/MixedHecke.lean`:
  - `mixed_hecke_fourth_moment_cs` & `oldform_scaling_cancellation`: Self-contained polynomial Lagrange/Cauchy–Schwarz proof of the Mixed-Hecke fourth-moment `L^∞` exponent halving and Atkin–Lehner oldform `d^2 * (P/d)^2` cancellation (`Wenqi Zhu 2026`, `doi:10.5281/zenodo.24690767`, Appendix B).
  - `mixed_hecke_q1_peak_233_384`, `mixed_hecke_q1_abl_cap_3_5`, `theta_goldbach_mhm_eq_505_896_glued`, `wellFactorable_mhm_greedy_1p`: Exact polytope optimization (`233/384` at `q_0 = 1`) and `q_0 = e` gluing (`505/896 ≈ 0.563616` under `(T3-ABL)`).
- `OnePlusA/Sieve/MultiBandSieve.lean`:
  - `sum_bandMult_eq_omega`, `multiband_pointwise_dominance`, `multiband_finite_d12_lower_bound`: Unconditional finite-`N` combinatorial lower bound for arbitrary `R`-root, `M`-band signed weighted sieves (`γ`, `φ`, `ψ`, `χ`) and `Ω ≥ 3` positive-part slacks.
- `OnePlusA/Certificates/MultiBandCert.lean` (`scripts/gen_multiband_cert.py` + `data/multiband_peer_weights.json`):
  - Symbolic `O(R)` reductions `evalMultiBandWeight_singleVec` / `evalMultiBandWeight_pairVec`, pure-kernel `decide` verification of the 22-band weight configuration `peer22BandCfg_valid` (22 singletons + 253 pairs), and `expPoly12` target certificates (`1.705`, `1.685`, `1.6795`).
- `OnePlusA/MultiBandMain.lean`:
  - **Tier L1 (`100%` peer-reviewed `ABL 2021` basis)**: `even_eventually_prime_add_unbalanced_1p705_peer_abl` (`a = 1.705`).
  - **Tier L2c (`Zhu q_0 = 1 Mixed-Hecke` + peer-reviewed `q_0 = e` `249/448 & 9/16`)**: `even_eventually_prime_add_unbalanced_1p685_mhm_q1` (`a = 1.685`).
  - **Tier L4 (Full `q_0 = 1 & q_0 = e` Mixed-Hecke `505/896`)**: `even_eventually_prime_add_unbalanced_1p6795_mhm_full` (`a = 1.6795`, conditional on `TierL4MHMFullPremises`; rigorous outward-rounded multi-band quadrature, independent Rank-8 `K ≤ 6.634` certification, and ramified `gcd(m, q) > 1` analytic write-up remain explicit open closure items for `< 1.680`).

### Directory Layout

- `OnePlusA/Core/` — `MultiplicativeOmega.lean`, `Defs.lean`, `Definitions.lean`
- `OnePlusA/Dispersion/` — `Defs.lean`, `Level249Over448.lean`, `SpectralSufficiency.lean`, `MixedHecke.lean`
- `OnePlusA/Audit/` — `Defs.lean`, `Counterexample2405.lean`, `CounterexampleWu2008.lean`
- `OnePlusA/Sieve/` — `FinitePartition.lean`, `WuWeightedSieve.lean`, `MultiBandSieve.lean`, `Buchstab/*.lean`
- `OnePlusA/Numerics/` — `BTab.lean`, `BuchstabGrid.lean`, `BuchstabGridData.lean`, `LogExpGamma.lean`
- `OnePlusA/Certificates/` — `Types.lean`, `Data.lean`, `Soundness.lean`, `MultiBandCert.lean`
- `OnePlusA/External/Premises.lean`, `OnePlusA/Main.lean`, `OnePlusA/MultiBandMain.lean`, `OnePlusA.lean`, `AxiomsCheckOnePlusA.lean`
- `comparator/` — standalone challenge (`ChallengeOnePlusAReduction.lean`), `run_comparator.sh`, `comparator_output.txt`
- `scripts/` — `certify_x34_thm14_goldbach_d12.py`, `gen_buchstab_grid.py`, `gen_multiband_cert.py`, `explore_multiband_lp.py`, `probe_167_ceiling.py`
- `data/` — `certify_x34_thm14_goldbach_d12_output.txt`, `multiband_peer_weights.json`
- `notes/` — `MODULE_CONTRACTS.md`, `X34-thm14-goldbach-and-repaired-d12-1p717.md`
