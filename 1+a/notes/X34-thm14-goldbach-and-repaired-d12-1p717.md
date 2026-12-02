# X34: Uniform Moving-Residue Type-II Distribution (`Theorem 1.4-Goldbach`), Well-Factorable Level `249/448` (`Corollary 1.5-Goldbach`), and Repaired `D_{1,2}(N)` / `D_{1,a}(N)` Bounds

**Track / Work Item**: Goldbach (`X34`, Lean 4 formalization in `1+a/`)  
**Claim Level**: Formal reduction checked in Lean `v4.36.0` + 3-kernel `lake comparator` (`OnePlusA`, zero `sorry` / zero custom `axiom` / zero `native_decide`); external analytical inputs isolated in `OnePlusA/External/Premises.lean`  
**Date**: `2026-11-28`  
**Numerical Certifier & Lean Package**: [`certify_x34_thm14_goldbach_d12.py`](../scripts/certify_x34_thm14_goldbach_d12.py) (`SCALE = 10^{18}`, `GUARD = 10^{24}`, pure stdlib / zero IEEE-754 floats; output in [`certify_x34_thm14_goldbach_d12_output.txt`](../data/certify_x34_thm14_goldbach_d12_output.txt)) + Lean 4 [`OnePlusA`](../OnePlusA/Main.lean) ([`comparator_output.txt`](../comparator_output.txt))

> **Premise & Style Convention (`docs/COLLABORATION.md`, Rules 0, 0.5, 2, 3, 6):** Every asymptotic theorem in this note is stated and proved **unconditionally** first. Effectivity of the implied threshold $N \ge N_0$ is stated separately in `Corollary 4.1b` under the research group's formalized RH/GRH premise (`Rule 0.5`: the Generalized Riemann Hypothesis for all Dirichlet $L$-functions is used directly as a theorem to discharge Siegel's ineffective constant). Per `Rule 2`, this document is formatted as a self-contained packet for batched verification: every external input is quoted with exact source, theorem/lemma number, hypotheses, and equation form, and every application outside the fixed-residue setting of its source carries an explicit proof that all hypotheses remain valid.

---

## Executive Summary & Dependencies Table

### 0.1 Overview of Analytical Results

This note establishes a self-contained Goldbach-uniform lifting of the Type-II dispersion machinery near $x^{1/2}$ from Runbo Li (`arXiv:2611.29075v1`, Nov 2026, `Theorem 1.4` and `Section 7`), repairs three mathematical defects identified in Runbo Li's earlier $D_{1,2}(N)$ paper (`arXiv:2405.05727v4`, *Mathematical Reports* `28(1-2)` (2026), 39–61), and combines the resulting well-factorable level $\theta_{\mathrm{Gold}} = \frac{249}{448}$ with `T1`'s strictly proved outer-prime levels (`Lemma 2.2` of `T1_unconditional_1_plus_1_767.md`) inside Wu's 15-term weighted sieve (`arXiv:0709.3764`, `Lemma 2.2`) to obtain clean, repaired unconditional lower bounds for $D_{1,2}(N)$ and $D_{1,a}(N)$.

1. **`Theorem 1.4-Goldbach` (Section 2):** A moving-residue Type-II equidistribution estimate near $x^{1/2}$ for bilinear moduli $q r$ ($q \sim Q$, $r \sim R$) valid uniformly over $0 < |a| \le x(\log x)^B$ (with auxiliary modulus $E = x^{\varepsilon/20}$) and over $0 < |a| \le x^{1+\varepsilon/20}$ (with $E = x^{\varepsilon/10}$ and joint $(\tau, f, n_1, n_2)$ Cauchy–Schwarz), under the three exponent conditions
   $$(\text{T1})\;\; Q x^\varepsilon \le N \le x^{1/2 + \varepsilon/200}, \qquad (\text{T2-Gold})\;\; N^{1/2} Q^{1/2} R^4 \le x^{1 - \vartheta_{\mathrm{KS}}/2 - \varepsilon} = x^{57/64 - \varepsilon}, \qquad (\text{T3-ABL})\;\; N Q^{1/2} R^{5/2} \le x^{1 - \varepsilon},$$
   where $\vartheta_{\mathrm{KS}} = 2\theta_{\mathrm{ABL}} \le \frac{7}{32}$ is the Kim–Sarnak exponent. At $N = x^{1/2}$ alongside $Q^2 R \le x$, `(T2-Gold)` yields the bilinear Type-II cap $\frac{53}{96} \approx 0.552083$ at $(\theta_1, \theta_2) = (\frac{43}{96}, \frac{5}{48})$, where `(T3-ABL)` holds with strict slack $\frac{1}{64}$.
2. **`Corollary 1.5-Goldbach` (`Theorem 3.3`, Section 3):** Combining `Theorem 1.4-Goldbach` on the upper Type-II interval $[\frac{199}{448}, \frac{1}{2} + \frac{\varepsilon}{300}]$ with a self-contained `ABL S = 1` dispersion estimate on the lower Type-II interval $[\frac{1}{3} - \delta, \frac{199}{448}]$ (`L`-cap $\frac{89}{160} > \frac{249}{448}$, `ABL` exceptional slack $\frac{37}{336} > 0$) inside a moving-$a$ simple Harman's sieve (`Proposition 3.1`) yields the unconditional well-factorable distribution level
   $$\theta_{\mathrm{Gold}} = \frac{4 - \vartheta_{\mathrm{KS}}/2}{7} = \frac{249}{448} \approx 0.555804$$
   for primes $p \equiv a \pmod q$ ($0 < |a| \le N(\log N)^B$) weighted by Iwaniec's upper or lower linear sieve weights $\widetilde{\lambda}^\pm(c)$ on both:
   - single-outer-prime moduli $q = p_1 c$ with $p_1 \sim N^{t_1}$, $t_1 < \frac{1}{3} - \eta_0$, and $c \mid P(N^{\kappa})$ ($\kappa < t_1$), and
   - two-outer-prime moduli $q = p_1 p_2 c$ with $p_2 \sim N^{t_2} \le p_1 \sim N^{t_1}$, $t_1 < \frac{1}{3} - \eta_0$, $t_1 + 2 t_2 < \frac{249}{448} - 20\varepsilon$, and $c \mid P(N^{\kappa})$ ($\kappa < t_2$).
3. **Repair of Three Defects in `arXiv:2405.05727v4` (Section 4):**
   - **Defect `5A` ($S_2$ invalid corner):** On the corner $t_1 + t_2 + 2 t_3 \ge \boldsymbol{\vartheta}_1(t_1, t_2, t_3)$ of $S_2$ (which lies outside $\mathbf{D}_3^{\mathrm{well}}(D)$ and evaluates $F(s)$ at $s \le 1$), replace the invalid direct bound by Chen switching (`T1 Proposition 3.1` / `Corollary 3.3`).
   - **Defect `5B` (falsified non-monotone `Lemma 2.1(ii)–(iii)`):** Replace the falsified claims $\boldsymbol{\vartheta}_1(t_1, u, u)$ and $\boldsymbol{\vartheta}_1(t_1, t_2, u)$ on $S_3, S_8, S_9$ (refuted below by an explicit 7-prime counterexample $(t_1, t_2, \dots, t_7) = (\frac{21}{200}, \frac{69}{1000}, \dots, \frac{69}{1000})$) by the strictly proved uniform levels of `T1 Lemma 2.2` and `Corollary 1.5-Goldbach` (and restrict the 3-variable direct bound in $S_{15}$ strictly to $t_4 \le \frac{25}{128}$).
   - **Defect `5C` (unproved elevated-level Wu double sieve):** Remove the unproved and mismatched $H, h$ double-sieve terms (setting $H = h = 0$ identically across all $S_3..S_{10}$).
4. **Repaired $D_{1,2}(N)$ and $D_{1,a}(N)$ Theorems (`Theorem 4.1` & `Corollary 4.1b`, Section 4):** Evaluated under both **Pair A** $(\kappa_1, \kappa_2) = (\frac{100}{1149}, \frac{50}{309})$ (Runbo Li's parameter pair) and **Pair B** $(\kappa_1, \kappa_2) = (\frac{2}{25}, \frac{5}{32})$ (where $\frac{1}{2} - 3\kappa_1 = \frac{13}{50} > \frac{1}{4}$ puts $S_{11}$, $S_{12}$, and $S_{13}$ into exact closed form with $\omega(u) = 1/u$), lifting the $S_6$ bottleneck ($t_1 \in [\frac{57}{224}, \frac{1}{3})$) and parts of $S_4, S_5, S_7, S_{10}$ from level $\frac{1}{2}$ up to $\frac{249}{448}$ across all three $G_3(\tau)$ regimes ($\mathcal{K}_1$, $\mathcal{K}_{\mathrm{raw}}$, and classical $\mathcal{K}_{\mathrm{class}} = 8$).

### 0.2 Epistemic Architecture & Dependencies Table

A crucial epistemic advantage of this construction is that **both halves of the $\frac{249}{448}$ distribution machinery (`Theorem 1.4-Goldbach` and the `ABL S = 1` lower-half estimate in `Lemma 3.2`) rely exclusively on the peer-reviewed `Assing–Blomer–Li (2021) Theorem 6`** (*Adv. Math.* **393**, Paper No. 108076). Neither `Theorem 1.4-Goldbach` nor `Corollary 1.5-Goldbach` invokes the unrefereed exceptional-spectrum sections (Sections 9–10) of Lichtman (`arXiv:2309.08522v1`), nor does it depend on `arXiv:2309.08522v1`'s unproved simultaneous-$(q_0, a)$ comment at `primesAPGold2.tex#L2350`. Meanwhile, the complementary sieve terms at $t_1 \le \frac{25}{112}$ and switched terms ($S_1, S_2, S_3, S_8, S_9, S_{11}..S_{15}$, $G_1$, and $G_3(\tau)$ in Regimes (i)–(ii)) continue to use `T1` / `Lichtman3` levels $\le \frac{19101}{32000}$, whose exact dependency boundaries are isolated in the table below.

| Component in `X34` | Exact Statement / Level | Kloosterman / Spectral Source | Peer-Reviewed Spectral Basis? | Moving-$a$ (`\|a\| \asymp x`) Repair Included Here / Cited |
| :--- | :--- | :--- | :--- | :--- |
| **`Theorem 1.4-Goldbach`** (§2) | `(T1)`, `(T2-Gold)` $N^{1/2}Q^{1/2}R^4 \le x^{57/64-\varepsilon}$, `(T3-ABL)` $N Q^{1/2}R^{5/2} \le x^{1-\varepsilon}$; cap $\frac{53}{96}$ | `ABL (2021) Thm 6` (*Adv. Math.* **393**, $q_0 = e$, $2\theta_{\mathrm{ABL}} = \frac{7}{32}$) | **YES** (no `Lichtman3` §§9–10) | **Self-contained here** (`Lemmas 2.1–2.4`: pre-dispersion split, $(e,a)=1$ count, shifted-Fourier Bezout, $1/n''$ decay) |
| **Lower-half `ABL (S = 1)`** (`Lemma 3.2(a)`) | $Q x^\varepsilon \le N$, $N^2 R \le x^{1-8\varepsilon}$, $|a|^{7/32}(1+|a|/x)N Q R^5 \le x^{2-15\varepsilon}$, $N^2 Q R^4 \le x^{2-15\varepsilon}$; cap $\frac{89}{160}$ | `ABL (2021) Thm 6` (*Adv. Math.* **393**, $q_0 = 1$, $S_{\mathrm{DI}} = 1$) | **YES** (no `Lichtman3` §§9–10) | **Self-contained here** (`Lemma 3.2` + `T1 Prop. 2.4d`, `Lemmas 2.4a–2.4b`) |
| **`Corollary 1.5-Goldbach`** (`Theorem 3.3`) | Level $\theta_{\mathrm{Gold}} = \frac{249}{448}$ for $q = p_1 c$ ($t_1 < \frac{1}{3}$) and $q = p_1 p_2 c$ ($t_1 < \frac{1}{3},\; t_1 + 2t_2 \le \frac{249}{448}$) | `ABL (2021) Thm 6` only (via `Prop. 3.1` + `Lemma 3.2`) | **YES** (no `Lichtman3` §§9–10) | **Self-contained here** (`Prop. 3.1`, `Lemma 3.2`, `Thm 3.3` + `T1 Lemma 2.1b`) |
| **Direct terms $S_1, S_2, S_3, S_8, S_9$ & $S_4, S_7$ on $[\frac{25}{128}, \frac{25}{112}]$** (§4) | `T1 Lemma 2.2` & `T1 Cor. 3.3` levels $\le \frac{19101}{32000}$ | `Lichtman3` (`arXiv:2309.08522v1`) `Thm 1.8`, §§9–10 ($q_0 = 1$) | Unrefereed preprint (`Lichtman3` §§9–10) | `T1_unconditional_1_plus_1_767.md` §§2.1–2.4 (`Lemmas 2.1b, 2.2, 2.4a–2.4g'`, `Props. 2.3, 2.4c, 2.4d`) |
| **Switched terms $S_{11}..S_{15}$ & $S_2$ corner** (§4) | $k \ge 3$ switched sets via $G_1$ / $\mathcal{K}_1$ (`T1 Prop. 3.1`, `Cor. 3.3`) | `Lichtman3` `Thm 1.8`, §§9–10 ($q_0 = 1$) | Unrefereed preprint (`Lichtman3` §§9–10) | `T1_unconditional_1_plus_1_767.md` §2.4 & `Prop. 3.1`, `Cor. 3.3` |
| **$G_3(\tau)$ in Regimes (i)–(ii)** (`Theorem 4.1`) | $\mathcal{K}_1 = \frac{2}{e^\gamma}(G_1 - \Delta_{\mathrm{ex}})$ and $\mathcal{K}_{\mathrm{raw}} = \frac{2}{e^\gamma}G_1$ | `Lichtman3` `Thm 1.8`, §§9–10 ($q_0 = 1$) + `T1 Prop. 3.2` ($k=2$) | Unrefereed preprint (`Lichtman3` §§9–10) | `T1_unconditional_1_plus_1_767.md` `Prop. 3.2` & `Lemma 2.4g'`; `T1-RL` `Thm 1.1` (`Lemmas 1.1–1.2`) |
| **$G_3(\tau)$ in Regime (iii) fallback** (`Theorem 4.1`) | Classical $\mathcal{K}_{\mathrm{class}} = 8$ on $G_3(\tau)$ | Pan–Ding `BV-New` (`arXiv:2606.05224v2`, `Lemma 3.1`) | **YES** (classical BV on $G_3(\tau)$) | `T1-RL` `Lemmas 1.1–1.2` & `Thm 1.1` (no `T1 Prop. 3.2` on $G_3(\tau)$) |

---

## Section 1 — Verbatim Published Inputs

We state every external result used in Sections 2–4 with exact paper, theorem/lemma numbering, hypotheses, and equation form.

### 1.1 Assing–Blomer–Li (2021) Theorem 6 (*Adv. Math.* **393**)

**Source:** Edgar Assing, Valentin Blomer, and Junxian Li, *Uniform Titchmarsh divisor problems*, *Advances in Mathematics* **393** (2021), Paper No. 108076 (`arXiv:2005.13915`, `main.tex`, Section 2.2, lines 206–223, `\label{thm-dr}`, proved in Section 3, lines 290–566). In Section 2 (line 160), the authors define $a \mid b^\infty$ to mean every prime divisor of $a$ divides $b$, and denote by $\theta \le \frac{7}{64}$ an admissible exponent for the Ramanujan–Petersson conjecture (Kim–Sarnak 2003, Appendix 2).

> **Verbatim Statement (`ABL (2021) Theorem 6`, `\label{thm-dr}`):**  
> *"Let $C, D, N, R, S \ge 1$, $a, q, c_0, d_0 \in \mathbb{N}$ with $(c_0 d_0, q) = 1$. Let $b_{n, r, s}$ be a sequence supported inside $(0, N] \times (R, 2R] \times (S, 2S] \cap \mathbb{N}^3$. Let $g : \mathbb{R}_{>0}^5 \to \mathbb{C}$ be a smooth function with compact support in $(C, 2C] \times (D, 2D] \times \mathbb{R}_{>0}^3$ such that*
> $$\frac{\partial^{\nu_1 + \dots + \nu_5}}{\partial c^{\nu_1} \partial d^{\nu_2} \partial n^{\nu_3} \partial r^{\nu_4} \partial s^{\nu_5}} g(c, d, n, r, s) \ll_{\boldsymbol{\nu}} \left(c^{-\nu_1} d^{-\nu_2} n^{-\nu_3} r^{-\nu_4} s^{-\nu_5}\right)^{1 - \varepsilon_0}$$
> *for all $\boldsymbol{\nu} \in \mathbb{N}_0^5$ and some small fixed $\varepsilon_0 > 0$. Then*
> $$\sum_{\substack{c, d, n, r, s \\ c \equiv c_0,\, d \equiv d_0 \pmod q \\ (q r d, s c) = 1}} b_{n, r, s}\, g(c, d, n, r, s)\, e\!\left(a n \frac{\overline{r d}}{s c}\right) \ll_{\varepsilon, \varepsilon_0} (a q C D N R S)^{\varepsilon + O(\varepsilon_0)} q^{3/2} K(a, C, D, N, R, S)$$
> *where*
> $$\begin{aligned}
> K(a, C, D, N, R, S)^2 &= a^{2\theta} q^2 \sum_{\substack{n'' \mid a^\infty \\ n'' \le 2N}} (n'')^{2\theta} \left(C S \left(R S + \frac{N}{n''}\right)(C + R D) + a S N R\right) \|\tilde{\mathbf{b}}(n'')\|_2^2 \\
> &\quad + q \left(C^2 D S \sqrt{R(R S + N)} + D^2 N R\right) \|\mathbf{b}\|_2^2
> \end{aligned}$$
> *with $\tilde{b}_{n, r, s}(n'') = b_{n n'', r, s}$."*

**Notation conversion and signed-shift extension (`Remark 1.1`):**
1. **Ramanujan–Petersson / Kim–Sarnak convention:** Throughout this note we write $\theta_{\mathrm{ABL}} \le \frac{7}{64}$ for ABL's parameter $\theta$ and $\vartheta_{\mathrm{KS}} := 2\theta_{\mathrm{ABL}} \le \frac{7}{32}$ for the doubled Kim–Sarnak exponent matching `Lichtman3` (`arXiv:2309.08522v1`) and `arXiv:2611.29075v1`. Thus $a^{2\theta_{\mathrm{ABL}}} = |a|^{\vartheta_{\mathrm{KS}}}$ and $(n'')^{2\theta_{\mathrm{ABL}}} = (n'')^{\vartheta_{\mathrm{KS}}}$ with $\vartheta_{\mathrm{KS}} = \frac{7}{32}$. To avoid notational collision with the modulus $q$ of arithmetic progressions, we write $q_0$ for ABL's congruence modulus $q$ in applications.
2. **Two-line conjugation extension to $a \in \mathbb{Z} \setminus \{0\}$:** If $a < 0$, write $a = -|a|$ with $|a| \in \mathbb{N}$ and take the complex conjugate of the entire sum in `ABL Theorem 6`. Complex conjugation preserves the modulus of the sum, leaves the support and derivative bounds of $\overline{g}$ identical to those of $g$, replaces $b_{n, r, s}$ by $\overline{b_{n, r, s}}$ (preserving $\|\tilde{\mathbf{b}}(n'')\|_2$ and $\|\mathbf{b}\|_2$ identically), and replaces $e(a n \frac{\overline{r d}}{s c})$ by $e(|a| n \frac{\overline{r d}}{s c})$, to which `ABL Theorem 6` applies directly with shift $|a| \in \mathbb{N}$.
3. **Uniformity in the congruence modulus $q_0 = e$:** In `ABL Theorem 6`, the proof in Section 3 (`main.tex`, lines 294–563) handles arbitrary $q_0 \in \mathbb{N}$ and arbitrary $(c_0 d_0, q_0) = 1$ simultaneously with arbitrary $a \in \mathbb{Z}\setminus\{0\}$ (no coprimality $(a, q_0) = 1$ is even required, and the reduction step in §3.1 reduces to $(a, r s) = 1$ cleanly at every $q_0$). The total $q_0$-dependence is $q_0^{3/2}$ outside $K$ plus $q_0^2$ in the regular term and $q_0$ in the exceptional and zero-mode terms of $K^2$. When $q_0 = e \sim E = x^{\varepsilon/20}$ (or $E = x^{\varepsilon/10}$), all $E^{O(1)}$ powers contribute $x^{O(\varepsilon)}$ and are absorbed cleanly by $x^{-\varepsilon}$ in `(T2-Gold)` and `(T3-ABL)`.

### 1.2 Rough-Moduli Reduction (`JM1 Lemma 13.10` / `JM3 Lemma 10.11` / `Lichtman3 Lemma 4.4`)

**Source:** James Maynard, *Primes in arithmetic progressions to large moduli I* (`arXiv:2006.06572v2`, `Lemma 13.10`) and *III* (`arXiv:2006.08250v1`, `Lemma 10.11`), quoted verbatim in `Lichtman3` (`arXiv:2309.08522v1`, `Section 4`, `Lemma 4.4`, `\label{lemma:RoughModuli}`, `primesAPGold2.tex` lines 713–718).

> **Verbatim Statement (`Lichtman3 Lemma 4.4` / `JM1 Lemma 13.10`):**  
> *"Let $Q < x^{1-\varepsilon}$ and $A, B > 0$. Let $\gamma_b$ be a complex sequence with $|\gamma_b| \le \tau(b)^B$ and set $z_0 := x^{1/(\log\log x)^3}$ and $y_0 := x^{1/\log\log x}$. Let $\operatorname{sm}(n; z)$ denote the $z$-smooth part of $n$ (i.e. $\operatorname{sm}(n; z) = \prod_{p \le z} p^{v_p(n)}$). Then we have that*
> $$\sum_{\substack{q \sim Q \\ \operatorname{sm}(q; z_0) \ge y_0}} \sup_{(a, q) = 1} \left|\sum_{b \le x} \gamma_b \left(\mathbf{1}_{b \equiv a \pmod q} - \frac{\mathbf{1}_{(b, q) = 1}}{\varphi(q)}\right)\right| \ll_{A, B} \frac{x}{(\log x)^A}\text{."}$$

Because $\sup_{(a, q) = 1}$ sits inside the modulus sum and depends only on the reduced residue class $a \bmod q \in \{1, \dots, q - 1\}$, this lemma is unconditionally uniform across all $a \in \mathbb{Z}\setminus\{0\}$ (and by Cauchy–Schwarz or trivial multiplication by $\tau(q)^{B_1} \le (\log x)^{C_1}$ on the truncated part, or noting the proof carries any divisor-bounded modulus weight $\tau(q)^{B_1}$ as in `2611.29075v1` line 762, it covers $|\sum_{q r = n} \lambda_q \nu_r| \le \tau(n)^{2B_0 + 1}$).

### 1.3 Shiu (1980) Theorem 1 and Large-Shift Divisor-Moment Lemma (`T1 Lemma 2.4e`)

**Source:** Peter Shiu, *A Brun–Titchmarsh theorem for multiplicative functions*, *J. Reine Angew. Math.* **313** (1980), 161–170, `Theorem 1`, and its large-shift extension in `T1_unconditional_1_plus_1_767.md`, Section 2.4 (`Lemma 2.4e`, lines 252–265).

> **Statement (`Shiu 1980, Theorem 1`):** Let $f$ be a nonnegative multiplicative function such that $f(p^\ell) \le A_1^\ell$ for all primes $p$ and $\ell \ge 1$, and $f(n) \ll_\delta n^\delta$ for every $\delta > 0$. Let $0 < \alpha, \beta < \frac{1}{2}$. Then uniformly for $1 \le q < y^{1-\alpha}$ and $(c_0, q) = 1$ with $x^\beta < y \le x$,
> $$\sum_{\substack{x - y < n \le x \\ n \equiv c_0 \pmod q}} f(n) \ll_{\alpha, \beta, A_1} \frac{y}{\varphi(q) \log x} \exp\!\left(\sum_{\substack{p \le x \\ p \nmid q}} \frac{f(p)}{p}\right).$$

> **Corollary (`T1 Lemma 2.4e`, generalized to $M \ge q d x^{\varepsilon/4}$):** Let $B_1 \ge 1$, $C \ge 1$, and $\varepsilon > 0$ be fixed.
> 1. For $x \ge 3$, $1 \le q \le x$, $y \ge q x^\varepsilon$ ($y \le x$), $(c_0, q) = 1$, and any $b \in \mathbb{Z}$ with $|b| \le x^{B_1}$,
>    $$\sum_{\substack{x - y \le n \le x,\; n \neq b \\ n \equiv c_0 \pmod q}} \tau(n)^C \tau(|n - b|)^C \ll_{B_1, C, \varepsilon} \frac{y}{q}\big(\tau(q)\log x\big)^{O_C(1)}.$$
> 2. If $N, M \ge 1$ satisfy $M N \asymp x$, $q d \le M x^{-\varepsilon/4}$, $(q d, a) = 1$, $0 < |a| \le x^{B_1}$, and $n_1 \sim N$ satisfies $n_1 > 1$, $(n_1, a q d) = 1$, and $P^-(n_1) \ge z_0 = x^{1/(\log\log x)^3}$, then $m n_1 \neq a$ for all $m \in \mathbb{Z}$ and
>    $$\sum_{\substack{m \sim M \\ m n_1 \equiv a \pmod{q d}}} \tau(|m n_1 - a|)^C \ll_{B_1, C, \varepsilon} \frac{M}{q d}\tau(q d)^C (\log x)^{2^C}.$$

*Verification of the weakened hypothesis $q d \le M x^{-\varepsilon/4}$ in Part 2:* In the proof of `T1 Lemma 2.4e` (`T1_unconditional_1_plus_1_767.md`, lines 263–265), writing $|m n_1 - a| = q d u'$ places $u'$ in the coprime residue class $u' \equiv \mp a \overline{q d} \pmod{n_1}$ over an interval $\subset [1, 3 x^{B_1}]$ of length $L' \le \frac{M n_1}{q d}$. The sole condition needed to enlarge any cut sub-interval to $\widetilde{L}' = \max(L', n_1 x^{\varepsilon/4}) \le \frac{M n_1}{q d}$ and apply Shiu's `Theorem 1` modulo $n_1$ is $\frac{M n_1}{q d} \ge n_1 x^{\varepsilon/4} \iff q d \le M x^{-\varepsilon/4}$. (In particular, `T1`'s stronger hypothesis $N^2 \le x^{1 - 4\varepsilon}$ is NOT needed once $q d \le M x^{-\varepsilon/4}$ holds, which is satisfied up to $N \le x^{1/2 + \varepsilon/200}$ in `Theorem 1.4-Goldbach`.)

### 1.4 Wu (2008) Weighted Sieve (`Lemma 2.2`) and Double Sieve Setup (`Lemma 3.1`)

**Source:** Jie Wu, *Chen's double sieve, Goldbach's conjecture and the twin prime problem, 2*, *Acta Arith.* **131** (2008), 367–387 (`arXiv:0709.3764`, `ChenSieve2Paper.tex`, Section 2, `Lemma 2.2`, lines 286–362, and Section 3, `Lemma 3.1`, lines 555–696).

Let $N \ge 4$ be a large even integer, $\mathcal{A} := \{N - p : p \le N\}$, $\mathcal{P}(q) := \{p : (p, 2 q) = 1\}$ (note for even $N$, $(p, N) = 1 \iff (p, 2N) = 1$), $P(z) := \prod_{p < z,\, p \in \mathcal{P}(N)} p$, and $C(N) := \prod_{p > 2}(1 - \frac{1}{(p-1)^2})\prod_{p > 2,\, p \mid N}\frac{p - 1}{p - 2}$, $\Theta(N) := \frac{C(N)N}{(\log N)^2}$.

> **Verbatim Statement (`Wu 2008, Lemma 2.2`, `eq. (2.2)`):**  
> *"Let $\kappa_2 > \kappa_1 \ge \frac{1}{18}$ such that $3\kappa_1 + \kappa_2 < \frac{1}{2}$ and $3\kappa_1 - \kappa_2 < \frac{1}{6}$. Then we have*
> $$4 D_{1,2}(N) \ge 3\Upsilon_1 + \Upsilon_2 - \Upsilon_3 - \Upsilon_4 + \Upsilon_5 + \Upsilon_6 - 2\Upsilon_7 - \Upsilon_8 - \Upsilon_9 - \Upsilon_{10} - \Upsilon_{11} + O(N^{1-\kappa_1}),$$
> *where $\Upsilon_i := S(\mathcal{A}; \mathcal{P}(N), N^{\kappa_i})$ ($i = 1, 2$), and*
> $$\begin{aligned}
> \Upsilon_3 &:= \sum_{\substack{N^{\kappa_1} \le p < N^{1/3} \\ (p, N) = 1}} S(\mathcal{A}_p; \mathcal{P}(N), N^{\kappa_1}), &
> \Upsilon_4 &:= \sum_{\substack{N^{\kappa_1} \le p < N^{1/2 - 3\kappa_1} \\ (p, N) = 1}} S(\mathcal{A}_p; \mathcal{P}(N), N^{\kappa_1}), \\
> \Upsilon_5 &:= \sum_{\substack{N^{\kappa_1} \le p_1 < p_2 < N^{\kappa_2} \\ (p_1 p_2, N) = 1}} S(\mathcal{A}_{p_1 p_2}; \mathcal{P}(N), N^{\kappa_1}), &
> \Upsilon_6 &:= \sum_{\substack{N^{\kappa_1} \le p_1 < N^{\kappa_2} \le p_2 < N^{1/2 - 3\kappa_1} \\ (p_1 p_2, N) = 1}} S(\mathcal{A}_{p_1 p_2}; \mathcal{P}(N), N^{\kappa_1}), \\
> \Upsilon_7 &:= \sum_{\substack{N^{1/2 - 3\kappa_1} \le p_1 < p_2 < (N/p_1)^{1/2} \\ (p_1 p_2, N) = 1}} S(\mathcal{A}_{p_1 p_2}; \mathcal{P}(N p_1), p_2), &
> \Upsilon_8 &:= \sum_{\substack{N^{\kappa_1} \le p_1 < N^{1/3} \le p_2 < (N/p_1)^{1/2} \\ (p_1 p_2, N) = 1}} S(\mathcal{A}_{p_1 p_2}; \mathcal{P}(N p_1), p_2), \\
> \Upsilon_9 &:= \sum_{\substack{N^{\kappa_2} \le p_1 < N^{1/2 - 3\kappa_1} \le p_2 < (N/p_1)^{1/2} \\ (p_1 p_2, N) = 1}} S\!\left(\mathcal{A}_{p_1 p_2}; \mathcal{P}(N p_1), \left(\frac{N}{p_1 p_2}\right)^{1/2}\right), \\
> \Upsilon_{10} &:= \sum_{\substack{N^{\kappa_1} \le p_1 < p_2 < p_3 < p_4 < N^{\kappa_2} \\ (p_1 p_2 p_3 p_4, N) = 1}} S(\mathcal{A}_{p_1 p_2 p_3 p_4}; \mathcal{P}(N), p_2), &
> \Upsilon_{11} &:= \sum_{\substack{N^{\kappa_1} \le p_1 < p_2 < p_3 < N^{\kappa_2} \le p_4 < N^{1/2 - 2\kappa_1}/p_3 \\ (p_1 p_2 p_3 p_4, N) = 1}} S(\mathcal{A}_{p_1 p_2 p_3 p_4}; \mathcal{P}(N), p_2)\text{."}\end{aligned}$$

For reference in the Defect `5C` audit (Section 4.4), we also quote `Wu (2008) Lemma 3.1` (`eqs. (3.4)–(3.7)`): with $Q := N^{1/2 - \delta}$, $\underline{d} := Q/d$, $A(s) := \frac{s F(s)}{2 e^\gamma}$, $a(s) := \frac{s f(s)}{2 e^\gamma}$, $\Phi(N, \sigma, s) := \sum_d \sigma(d) S(\mathcal{A}_d; \mathcal{P}(d N), \underline{d}^{1/s})$, and $\Theta(N, \sigma) := 4\operatorname{li}(N) \sum_d \frac{\sigma(d) C(d N)}{\varphi(d) \log \underline{d}}$, the bounds
$$\Phi(N, \sigma, s) \le \{A(s) - H_{k, N_0}(s)\} \Theta(N, \sigma), \qquad \Phi(N, \sigma, s) \ge \{a(s) + h_{k, N_0}(s)\} \Theta(N, \sigma)$$
hold for $\sigma \in \mathcal{U}_k(N)$ with **one single** reduced modulus scale $\underline{d} = Q/d$ controlling both $s = \frac{\log \underline{d}}{\log z}$ and $\log \underline{d}$ in the denominator of $\Theta(N, \sigma)$.

### 1.5 Auxiliary Combinatorial, Sieve, and Elementary Inputs

All auxiliary results below are used strictly within their stated hypotheses (and with moving-$a$ uniformity established):
- **Linear sieve box weights (`T1 Lemma 2.1b`, `Opera de Cribro` Theorems 6.9, 6.12 & §12.4):** Iwaniec's upper and lower linear sieve weights $\widetilde{\lambda}^\pm_{\widetilde{D}, z}(d) = \sum_{0 \le r \le \eta_1^{-2}} \sum_{\mathbf{D} \in \mathbf{D}_r^\pm(\widetilde{D})} \frac{(-1)^r}{\gamma(\mathbf{D})} (\lambda_{\mathbf{D}} * \lambda^{(r)})(d)$ supported on squarefree $d \mid P(z)$ with $d \le \widetilde{D}^{1+\eta_1+\tau_0}$ and $\mathbf{D}_r^\pm(\widetilde{D}) \subset \mathbf{D}_r^{\mathrm{well}}(\widetilde{D})$.
- **Coprime pair partition (`[JM1, Lemma 13.2]` / `2611.29075v1 Lemma 2.3`):** Purely arithmetic partition of $\{(u, v) : u, v \le x,\; (u, v) = 1,\; P^-(u v) \ge z_0\}$ into $J \ll \exp(O((\log\log x)^7))$ classes $\mathcal{N}_j$ such that $(u, v') = (u', v) = 1$ for all $(u, v), (u', v') \in \mathcal{N}_j$ (zero $a$-dependence).
- **Exact reciprocity and phase combination (`2611.29075v1 Lemmas 2.2 & 2.3`):** Purely algebraic identities mod $1$ (`Lemma 2.2`: for $(r_1, r_2) = (n_1, n_2) = (n_1, r_1) = (n_2, r_2) = 1$, $n_1 \equiv n_2 \pmod \ell$, $f = (n_1 - n_2)/\ell$, the unique solution $\mu \pmod{\ell r_1 r_2}$ of $m n_1 \equiv b \pmod{\ell r_1},\; m n_2 \equiv b \pmod{\ell r_2}$ satisfies $\frac{\mu}{\ell r_1 r_2} \equiv b f \frac{\overline{n_2 r_1}}{n_1 r_2} + \frac{b}{\ell r_1 r_2 n_1} \pmod 1$; `Lemma 2.3`: for $(n_2 r_1 r_1', n_1 r_2 r_2') = 1$, $h \frac{\overline{n_2 r_1}}{n_1 r_2} - h' \frac{\overline{n_2 r_1'}}{n_1 r_2'} \equiv k \frac{\overline{n_2 r_1 r_1'}}{n_1 [r_2, r_2']} \pmod 1$ with $k = \frac{h r_1' r_2' - h' r_1 r_2}{(r_2, r_2')}$).
- **Variable separation (`[JM1, Lemma 8.11]` / `Lichtman3 Lemma 4.2`), combinatorial sifting (`[JM1, Lemma 10.2]`), and Fundamental Lemma (`[JM1, Lemma 10.3]` / `Lichtman3 Lemma 3.4`):** Audited for $0 < |a| \le x^2$ in `T1_unconditional_1_plus_1_767.md` §2.4f items 1 & 3 (`Lemma 2.4e` + $w = a$ single-point check).
- **Bombieri–Vinogradov & Pan–Ding `BV-New` (`arXiv:2606.05224v2 Lemma 3.1`):** Uniform in $\sup_{(a, q) = 1}$ up to $q \le x^{1/2}(\log x)^{-B}$.
- **Outer-prime levels & switched semiprime $G_3(\tau)$ (`T1 Lemma 2.2`, `Prop. 2.3`, `§2.4`, `Prop. 3.1`, `Prop. 3.2`, `Cor. 3.3`; `T1-RL Lemmas 1.1–1.2`, `Thm 1.1`):** Used for the complementary terms $S_1, S_2, S_3, S_8, S_9, S_{11}..S_{15}$ and $G_3(\tau)$ in Section 4.

---

## Section 2 — Complete Self-Contained Proof of `Theorem 1.4-Goldbach`

Throughout this section, let $z_0 := x^{1/(\log\log x)^3}$, $y_0 := x^{1/\log\log x}$, let $\psi_0 : \mathbb{R} \to \mathbb{R}$ be a fixed smooth bump supported on $[1/2, 5/2]$ with $\psi_0 \equiv 1$ on $[1, 2]$ and $\|\psi_0^{(j)}\|_\infty \ll (4^j j!)^2$, and let $\Psi : \mathbb{R} \to [0, 1]$ be a fixed smooth bump supported on $[1/2, 5/2]$ with $\Psi \equiv 1$ on $[1, 2]$. Recall the Siegel–Walfisz condition `(SW)` for a sequence $(\alpha_n)$ supported on $n \sim N$: for every $d \ge 1$, $k \ge 1$, $(b, k) = 1$, and $A > 1$,
$$\left|\sum_{\substack{n \sim N \\ n \equiv b \pmod k \\ (n, d) = 1}} \alpha_n - \frac{1}{\varphi(k)} \sum_{\substack{n \sim N \\ (n, d k) = 1}} \alpha_n\right| \ll_A \frac{N \tau(d)^{B_0}}{(\log N)^A}, \tag{SW}$$
and define the Type-II discrepancy
$$\Delta(q; a) := \sum_{m \sim M} \sum_{n \sim N} \alpha_n \beta_m \left(\mathbf{1}_{m n \equiv a \pmod q} - \frac{\mathbf{1}_{(m n, q) = 1}}{\varphi(q)}\right).$$

### Theorem 2.0 (`Theorem 1.4-Goldbach`: Moving-Residue Type-II Estimate Near $x^{1/2}$ via `ABL Theorem 6`)

Let $\vartheta_{\mathrm{KS}} = 2\theta_{\mathrm{ABL}} \le \frac{7}{32}$ be the Kim–Sarnak exponent, and let $\varepsilon \in (0, 10^{-3})$, $A > 0$, $B > 0$, and $B_0 \ge 0$ be fixed. Let $M, N, Q, R \ge 1$ satisfy $M N \asymp x$ and
$$\begin{aligned}
(\text{T1}) &\qquad Q x^{\varepsilon} \le N \le x^{1/2 + \varepsilon/200}, \\
(\text{T2-Gold}) &\qquad N^{1/2} Q^{1/2} R^4 \le x^{1 - \vartheta_{\mathrm{KS}}/2 - \varepsilon} = x^{57/64 - \varepsilon}, \\
(\text{T3-ABL}) &\qquad N Q^{1/2} R^{5/2} \le x^{1 - \varepsilon}.
\end{aligned}$$
Let $\alpha_n, \beta_m, \lambda_q, \nu_r$ be complex sequences with $|\alpha_n|, |\beta_n|, |\lambda_n|, |\nu_n| \le \tau(n)^{B_0}$, such that $\alpha_n$ is supported on integers $n$ with $P^-(n) \ge z_0$ and satisfies the Siegel–Walfisz condition `(SW)`. Then:
1. **(Polylogarithmic-over-$x$ moving residue — Goldbach dyadic range):** Uniformly over all $a \in \mathbb{Z}$ with $0 < |a| \le x(\log x)^B$,
   $$\sum_{q \sim Q} \sum_{\substack{r \sim R \\ (q r, a) = 1}} \lambda_q \nu_r \, \Delta(q r; a) \ll_{\varepsilon, A, B, B_0} \frac{x}{(\log x)^A}.$$
2. **(Power-over-$x$ moving residue):** Uniformly over all $a \in \mathbb{Z}$ with $0 < |a| \le x^{1 + \varepsilon/20}$,
   $$\sum_{q \sim Q} \sum_{\substack{r \sim R \\ (q r, a) = 1}} \lambda_q \nu_r \, \Delta(q r; a) \ll_{\varepsilon, A, B_0} \frac{x}{(\log x)^A}.$$

**Remark 2.0a (Type-II Cap $\frac{53}{96}$ and Non-Necessity of `Lichtman3 Theorem 1.8`):**
- At $N = x^{1/2}$, writing $Q = x^{\theta_1}, R = x^{\theta_2}$, `(T2-Gold)` reads $\theta_1 + 8\theta_2 \le \frac{41}{32} - 2\varepsilon$ and `(T3-ABL)` reads $\theta_1 + 5\theta_2 \le 1 - 2\varepsilon$. Intersecting `(T2-Gold)` with the symmetric-swap boundary $2\theta_1 + \theta_2 \le 1$ gives the exact Type-II cap
  $$\theta_1 + \theta_2 = \frac{43}{96} + \frac{5}{48} = \frac{53}{96} \approx 0.552083,$$
  where `(T3-ABL)` evaluates to $\frac{1}{2} + \frac{43}{192} + \frac{25}{96} = \frac{63}{64} < 1$ (strict slack $\frac{1}{64}$).
- If one replaces `ABL Theorem 6` by `Lichtman3 Theorem 1.8` (which has not yet been published with a written simultaneous-$(q_0, a)$ proof in Section 10), `(T3-ABL)` relaxes to $N^{23/32} Q^{1/2} R^{107/32} \le x^{1-\varepsilon}$. That relaxation is **not needed** anywhere in this paper: `(T3-ABL)` already has strict slack $\frac{1}{64}$ at the Type-II cap $\frac{53}{96}$ and strict slack $\frac{49}{896} = \frac{7}{128}$ at the well-factorable crossover of `Corollary 1.5-Goldbach` (`Lemma 3.2`).

We prove `Theorem 2.0` through four self-contained lemmas (`Lemmas 2.1–2.4`), followed by the final assembly.

---

### Lemma 2.1 (`Proposition 3.1-Goldbach`: Uniform Moving-$a$ Dispersion Reduction with $(e, a) = 1$ and $(n_1 n_2, a) = 1$)

Let $M, N, Q, R, D, E \ge 1$ with $M N \asymp x$, $D \le y_0$, $Q x^{\varepsilon} \le N \le x^{1/2 + \varepsilon/200}$, $Q D E (\log x)^C < N$, $Q D R \le x^{1 - 2\varepsilon}$, and $E \ge x^{\varepsilon/50}$ (in particular $E = x^{\varepsilon/20}$ or $E = x^{\varepsilon/10}$). Let $\alpha_n, \beta_m, \gamma_{q, d}, \lambda_{d, r}$ be **$1$-bounded** complex sequences such that $\alpha_n$ is supported on $P^-(n) \ge z_0$ and satisfies `(SW)`, and $\lambda_{d, r}$ is supported on $P^-(r) \ge z_0$. Put
$$H_1 := \frac{Q D R}{M}(\log x)^5, \qquad H_2 := \frac{Q D R^2}{M}(\log x)^5, \qquad \alpha_n^{(1)} := \alpha_n \mathbf{1}_{(n, a) = 1}.$$
For any $a \in \mathbb{Z}$ with $0 < |a| \le x^2$, define
$$\mathcal{S}(a) := \sum_{\substack{d \sim D \\ (d, a) = 1}} \sum_{\substack{q \sim Q \\ (q, a) = 1}} \sum_{\substack{r \sim R \\ (r, a) = 1}} \lambda_{d, r} \gamma_{q, d} \sum_{m \sim M} \beta_m \sum_{n \sim N} \alpha_n \left(\mathbf{1}_{m n \equiv a \pmod{q r d}} - \frac{\mathbf{1}_{(m n, q r d) = 1}}{\varphi(q r d)}\right).$$
Then for every $A > 0$ and sufficiently large $C = C(A)$, uniformly over all $0 < |a| \le x^2$,
$$|\mathcal{S}(a)| \ll_{A, \varepsilon} \frac{x}{(\log x)^A} + M D^{1/2} Q^{1/2} (\log x)^{O(1)} \Big(|\mathcal{E}_1(a)|^{1/2} + |\mathcal{E}_2(a)|^{1/2}\Big),$$
where $\mathcal{E}_1(a)$ and $\mathcal{E}_2(a)$ are given by
$$\begin{aligned}
\mathcal{E}_1(a) &:= \sum_{\substack{e \sim E \\ (e, a) = 1}} \mu^2(e) \sum_{\substack{q \\ (q, a) = 1}} \psi_0\!\left(\frac{q}{Q}\right) \sum_{\substack{d \sim D \\ (d, a) = 1}} \sum_{\substack{r_1, r_2 \sim R \\ (r_1 r_2, a) = 1}} \frac{\lambda_{d, r_1}\overline{\lambda_{d, r_2}}}{\varphi(q d e r_2)\, q d r_1} \sum_{\substack{n_1, n_2 \sim N \\ (n_1, q d e r_1) = 1 \\ (n_2, q d e r_2) = 1}} \alpha_{n_1}^{(1)}\overline{\alpha_{n_2}^{(1)}} \sum_{1 \le |h| \le H_1} \widehat{\psi}_0\!\left(\frac{h M}{q d r_1}\right) e\!\left(\frac{a h \overline{n_1}}{q d r_1}\right), \\
\mathcal{E}_2(a) &:= \sum_{\substack{e \sim E \\ (e, a) = 1}} \mu^2(e) \sum_{\substack{q \\ (q, a) = 1}} \psi_0\!\left(\frac{q}{Q}\right) \sum_{\substack{d \sim D \\ (d, a) = 1}} \sum_{\substack{r_1, r_2 \sim R \\ (r_1, r_2) = 1 \\ (r_1 r_2, a e) = 1}} \frac{\lambda_{d, r_1}\overline{\lambda_{d, r_2}}}{q d r_1 r_2} \sum_{\substack{n_1, n_2 \sim N \\ n_1 \equiv n_2 \pmod{q d e} \\ (n_1, n_2) = (n_1, r_1) = (n_2, r_2) = 1 \\ |n_1 - n_2| \ge N/(\log x)^C}} \alpha_{n_1}^{(1)}\overline{\alpha_{n_2}^{(1)}} \\
&\qquad \times \sum_{1 \le |h| \le H_2} \widehat{\psi}_0\!\left(\frac{h M}{q d r_1 r_2}\right) e\!\left(a h \frac{n_1 - n_2}{q d}\cdot\frac{\overline{n_2 r_1}}{n_1 r_2}\right) e\!\left(\frac{a h}{q d r_1 r_2 n_1}\right).
\end{aligned}$$
In particular, every nonvanishing term of $\mathcal{E}_1(a)$ and $\mathcal{E}_2(a)$ satisfies **$(e, a) = 1$**, **$(n_1 n_2, a) = 1$**, and (in $\mathcal{E}_2(a)$) **$(n_1 n_2, q d e) = 1$** and **$(r_1 r_2, a e) = 1$**.

#### Proof of Lemma 2.1

**Step 1 (Pre-dispersion coprimality split $\alpha_n = \alpha_n^{(1)} + \alpha_n^{(2)}$).**  
Set $\alpha_n^{(1)} := \alpha_n \mathbf{1}_{(n, a) = 1}$ and $\alpha_n^{(2)} := \alpha_n \mathbf{1}_{(n, a) > 1}$, splitting $\mathcal{S}(a) = \mathcal{S}^{(1)}(a) + \mathcal{S}^{(2)}(a)$. Because $\operatorname{supp}(\alpha) \subseteq \{P^-(n) \ge z_0\}$ and $0 < |a| \le x^2$, the prime set $\mathcal{P}_a := \{p \ge z_0 : p \mid a\}$ has size $|\mathcal{P}_a| \le \frac{\log(x^2)}{\log z_0} = 2(\log\log x)^3$, and at most $2^{2(\log\log x)^3} = x^{o(1)}$ integers $n \in \operatorname{supp}(\alpha^{(2)})$ divide $a$. Repeating Step 1 of `T1 Proposition 2.4d` verbatim (which uses only $Q D R \le x^{1 - 2\varepsilon}$ and `Lemma 2.4e` at modulus $1$, never $N^2 \le x^{1-4\varepsilon}$):
- The $\frac{1}{\varphi(q r d)}$ piece of $\mathcal{S}^{(2)}(a)$ is $\ll (\log x)^3 \cdot |\mathcal{P}_a| \frac{M N}{z_0} \ll_A x(\log x)^{-A}$.
- The zero-shift diagonal $m n = a$ in $\mathcal{S}^{(2)}(a)$ contributes $\ll 2^{2(\log\log x)^3} Q D R \ll x^{1 - 2\varepsilon + o(1)} \ll_A x(\log x)^{-A}$.
- The off-diagonal congruence piece $m n \neq a$ in $\mathcal{S}^{(2)}(a)$ satisfies $\sum_{q d r \mid (m n - a)} 1 \le \tau_3(|m n - a|) \le \tau(|m n - a|)^2$; Cauchy–Schwarz and `Lemma 2.4e` (at modulus $1$) yield
  $$\sum_{p \in \mathcal{P}_a} \sum_{\substack{M N < w \le 4 M N,\, w \neq a \\ p \mid w}} \tau(w) \tau(|w - a|)^2 \ll |\mathcal{P}_a| \frac{x(\log x)^{O(1)}}{z_0^{1/2}} \ll_A \frac{x}{(\log x)^A}.$$
Thus $|\mathcal{S}^{(2)}(a)| \ll_A x(\log x)^{-A}$ uniformly over $0 < |a| \le x^2$, and it suffices to bound $\mathcal{S}^{(1)}(a)$. On $\operatorname{supp}(\alpha^{(1)})$, we have $n > N > 1$ and $(n, a) = 1$, whence **$m n - a \neq 0$ holds identically for all $m \in \mathbb{Z}$**.

**Step 2 (Elementary lower bound on $\mathcal{N}_E(a) := \sum_{e \sim E,\, (e, a) = 1} \mu^2(e)$).**  
Set $w := (\log x)^2$ and $P_a(w) := \prod_{p \le w,\, p \mid a} p$. Since $\mathbf{1}_{(e, a) = 1} \ge \mathbf{1}_{(e, P_a(w)) = 1} - \sum_{p > w,\, p \mid a} \mathbf{1}_{p \mid e}$, we have
$$\mathcal{N}_E(a) \ge \Sigma_{\mathrm{main}} - \Sigma_{\mathrm{large}}, \qquad \Sigma_{\mathrm{main}} := \sum_{\substack{e \sim E \\ (e, P_a(w)) = 1}} \mu^2(e), \qquad \Sigma_{\mathrm{large}} := \sum_{\substack{w < p \le 2 E \\ p \mid a}} \sum_{\substack{e \sim E \\ p \mid e}} 1.$$
1. *Union bound on $\Sigma_{\mathrm{large}}$:* Any prime $p > 2 E$ has no multiple in $(E, 2E]$. For every $p \le 2E$, $\#\{e \in (E, 2E] : p \mid e\} \le \frac{2 E}{p}$. Since $0 < |a| \le x^2$, the number of primes $p > w$ dividing $a$ is at most $\frac{\log(x^2)}{\log w} = \frac{\log x}{\log\log x}$, each with $\frac{1}{p} < \frac{1}{w} = (\log x)^{-2}$. Hence
   $$\Sigma_{\mathrm{large}} \le 2 E \sum_{\substack{w < p \le 2 E \\ p \mid a}} \frac{1}{p} \le \frac{2 E}{(\log x)\log\log x}.$$
2. *Lower bound on $\Sigma_{\mathrm{main}}$ via $\mu^2(e) = \sum_{d^2 \mid e}\mu(d)$ and the Fundamental Lemma at $D_0 = E^{1/3}$:* Split $\mu^2(e) = \sum_{d^2 \mid e,\, d \le E^{1/6}} \mu(d) + \sum_{d^2 \mid e,\, d > E^{1/6}} \mu(d)$. The tail contributes
   $$\left|\sum_{\substack{e \sim E \\ (e, P_a(w)) = 1}} \sum_{\substack{d^2 \mid e \\ d > E^{1/6}}} \mu(d)\right| \le \sum_{E^{1/6} < d \le \sqrt{2E}} \sum_{\substack{e \sim E \\ d^2 \mid e}} 1 \le \sum_{d > E^{1/6}} \frac{2 E}{d^2} \ll E^{5/6}.$$
   In the main range $d \le E^{1/6}$ with $(d, P_a(w)) = 1$, writing $e = d^2 e'$ yields $e' \in (E/d^2, 2 E/d^2]$ (length $E/d^2 \ge E^{2/3}$) with $(e', P_a(w)) = 1$. Applying the Fundamental Lemma of the sieve (`Opera de Cribro`, Theorem 6.9) at sifting limit $w = (\log x)^2$ and sieve level $D_0 := E^{1/3}$ — where $s = \frac{\log D_0}{\log w} = \frac{\log E}{6 \log\log x} \ge \frac{\varepsilon \log x}{300 \log\log x} \to \infty$ — gives
   $$\sum_{\substack{e' \sim E/d^2 \\ (e', P_a(w)) = 1}} 1 = \frac{E}{d^2} \prod_{\substack{p \le w \\ p \mid a}} \left(1 - \frac{1}{p}\right) \big(1 + O(e^{-s})\big) + O(E^{1/3}).$$
   Summing $\mu(d)$ over $d \le E^{1/6}$ with $(d, P_a(w)) = 1$ (noting $\sum_{d > E^{1/6}} d^{-2} \ll E^{-1/6}$ and $\sum_{d \le E^{1/6}} E^{1/3} \le E^{1/2}$):
   $$\Sigma_{\mathrm{main}} = E \prod_{\substack{p \le w \\ p \mid a}} \left(1 - \frac{1}{p}\right) \prod_{p \nmid P_a(w)} \left(1 - \frac{1}{p^2}\right) \big(1 + O(E^{-1/6})\big) + O(E^{5/6}).$$
   Since $\prod_{p \nmid P_a(w)} (1 - \frac{1}{p^2}) \ge \prod_p (1 - \frac{1}{p^2}) = \frac{6}{\pi^2}$ and $\prod_{p \le w,\, p \mid a}(1 - \frac{1}{p}) \ge \prod_{p \le w}(1 - \frac{1}{p}) = \frac{e^{-\gamma} + o(1)}{\log w} = \frac{e^{-\gamma} + o(1)}{2\log\log x}$ by Mertens' theorem, and $E^{5/6} \ll E x^{-\varepsilon/300} = o(\frac{E}{\log\log x})$, we conclude uniformly for all $0 < |a| \le x^2$ and $E \ge x^{\varepsilon/50}$ that
   $$\mathcal{N}_E(a) = \sum_{\substack{e \sim E \\ (e, a) = 1}} \mu^2(e) \ge \left(\frac{3 e^{-\gamma}}{\pi^2} - o(1)\right) \frac{E}{\log\log x} \gg \frac{E}{\log\log x}.$$

**Step 3 (Averaging over $e \sim E$, $(e, a) = 1$, and inserting $(e, n r) = 1$).**  
Write
$$\mathcal{S}^{(1)}(a) = \frac{1}{\mathcal{N}_E(a)} \sum_{\substack{e \sim E \\ (e, a) = 1}} \mu^2(e) \sum_{\substack{d \sim D \\ (d, a) = 1}} \sum_{\substack{q \sim Q \\ (q, a) = 1}} \sum_{\substack{r \sim R \\ (r, a) = 1}} \lambda_{d, r} \gamma_{q, d} \sum_{m \sim M} \beta_m \sum_{n \sim N} \alpha_n^{(1)} \left(\mathbf{1}_{m n \equiv a \pmod{q r d}} - \frac{\mathbf{1}_{(m n, q r d) = 1}}{\varphi(q r d)}\right).$$
For every $(n, r)$ with $n \sim N$, $r \sim R$, and $P^-(n r) \ge z_0$, we have $\omega(n r) \le \frac{\log(4 x^2)}{\log z_0} \le 3(\log\log x)^3$, so
$$\sum_{\substack{e \sim E,\, (e, a) = 1 \\ (e, n r) > 1}} \mu^2(e) \le \sum_{\substack{p \mid n r \\ p \le 2 E}} \frac{2 E}{p} \le \frac{6 E (\log\log x)^3}{z_0} \ll_A \frac{E}{(\log x)^{10 A + 2}}.$$
Dividing by $\mathcal{N}_E(a) \gg \frac{E}{\log\log x}$, the excluded fraction for each $(n, r)$ is $\ll \frac{(\log\log x)^4}{z_0} \ll_A (\log x)^{-10A}$. Since $m n \neq a$ on $\operatorname{supp}(\alpha^{(1)})$, bounding the sum over $(q, d, r, m, n)$ with absolute values via `Lemma 2.4e` (modulus $1$) gives $\ll x(\log x)^{O(1)}$, so inserting $\mathbf{1}_{(e, n r) = 1}$ incurs an error $\ll_A x (\log x)^{-A}$ uniformly over $0 < |a| \le x^2$.

**Step 4 (Cauchy–Schwarz and uniform moving-$a$ evaluation of $\mathcal{S}_1, \mathcal{S}_2, \mathcal{S}_3$).**  
Split the $n$-sum into reduced residue classes $b \pmod{q d e}$ (noting $(n, q d e) = 1$ since $(n, e) = 1$ and $(m n, q d) = 1$), and notice that the congruence $m n \equiv a \pmod{q d r}$ forces $m b \equiv a \pmod{q d}$. For each fixed $(e, d, q, m)$, the condition $m b \equiv a \pmod{q d}$ determines $b \bmod q d$ uniquely, leaving at most $\varphi(e) \le E$ lifts $b \pmod{q d e}$. Applying Cauchy–Schwarz over $(e, d, q, m, b)$ with smooth majorants $\psi_0(q/Q)\psi_0(m/M)$ and using $\frac{E^2 Q D M}{\mathcal{N}_E(a)^2} \ll Q D M (\log\log x)^2$ gives
$$|\mathcal{S}^{(1)}(a)|^2 \ll M Q D (\log\log x)^2 \big(\mathcal{S}_1 - 2\operatorname{Re}\mathcal{S}_2 + \mathcal{S}_3\big) + O_A\!\left(\frac{x^2}{(\log x)^{2A}}\right),$$
where $\mathcal{S}_1, \mathcal{S}_2, \mathcal{S}_3$ match `[JM1, Lemmas 14.1–14.3]` and `2611.29075v1` (`Section 3`, `Proposition 3.1`) with $e \sim E$ restricted to $\mu^2(e)\mathbf{1}_{(e, a) = 1}$ and $\alpha_n$ replaced by $\alpha_n^{(1)}$. We verify moving-$a$ uniformity across all $0 < |a| \le x^2$ up to $N \le x^{1/2 + \varepsilon/200}$:

1. **$\mathcal{S}_1$ and the Barban–Davenport–Halberstam / Siegel–Walfisz step:** Putting $s = q d e \le 8 Q D E < N$ with $(s, a) = 1$ (since $(q d e, a) = 1$), substituting $\alpha_n^{(1)} = \alpha_n - \alpha_n^{(2)}$ into `[JM1, Lemma 13.8]` handles $\alpha_n$ via `(SW)` and $\alpha_n^{(2)}$ via $|\mathcal{P}_a| \le 2(\log\log x)^3$ and $(p, s) = 1$ for every $p \in \mathcal{P}_a$ identically to Step 2 of `T1 Proposition 2.4d`, yielding $\mathcal{S}_1 = \mathcal{S}_{\mathrm{MT}} + O_A(\frac{M N^2}{Q D (\log x)^{2A}})$ uniformly in $0 < |a| \le x^2$.
2. **$\mathcal{S}_2$:** No restriction on $(r_1, r_2)$ or $(n_1, n_2)$ is needed; Poisson summation in $m \equiv a \overline{n_1} \pmod{q d r_1}$ directly extracts $\mathcal{S}_{\mathrm{MT}} + O(M |\mathcal{E}_1(a)|) + O(x^{-90})$ uniformly in $a$.
3. **$\mathcal{S}_3$ (handling $n_1 = n_2$, $|n_1 - n_2| < N/(\log x)^C$, $(n_1, n_2) > 1$, and $(r_1, r_2) > 1$ at $N \le x^{1/2+\varepsilon/200}$):**  
   First note that $Q x^\varepsilon \le N \le x^{1/2 + \varepsilon/200}$, $M N \asymp x$, and $D \le y_0$ imply
   $$\frac{M}{Q D} \gg \frac{x / N}{N x^{-\varepsilon} y_0} = \frac{x^{1+\varepsilon}}{N^2 y_0} \ge x^{\frac{99}{100}\varepsilon - o(1)} \ge x^{\varepsilon/2}.$$
   Since $m n_1 \neq a$ and $m n_2 \neq a$ hold identically on $\operatorname{supp}(\alpha^{(1)})$, we bound each discarded subset of $\mathcal{S}_3$ as follows:
   - *Diagonal $n_1 = n_2$:* Fixing $e \sim E$ and $(m, n_1)$ ($M N \asymp x$ pairs, $m n_1 \neq a$), the divisors $q, d, r_1, r_2$ of $|m n_1 - a|$ contribute at most $\tau(|m n_1 - a|)^6$. By `Lemma 2.4e` (at modulus $1$), this gives $\ll E x(\log x)^{O(1)} = \frac{M N^2}{Q D}\cdot\frac{Q D E(\log x)^{O(1)}}{N} \ll_A \frac{M N^2}{Q D (\log x)^{2A}}$ since $N > Q D E (\log x)^C$.
   - *Close off-diagonal pairs $0 < |n_1 - n_2| < N/(\log x)^C$:* For each fixed $(e, q, d, n_1, n_2)$ with $n_1 \equiv n_2 \pmod{q d e}$ and $n_1 \neq n_2$, we have $q d \le M x^{-\varepsilon/4}$, so `Lemma 2.4e` Part 2 and Cauchy–Schwarz give
     $$\sum_{\substack{m \sim M \\ m n_1 \equiv a \pmod{q d}}} \tau(|m n_1 - a|) \tau(|m n_2 - a|) \ll_\varepsilon \frac{M}{q d}\tau(q d)^2 (\log x)^4.$$
     Summing over $e \sim E$, $q \sim Q$, $d \sim D$, $n_1 \sim N$, and the $\le \frac{2N}{q d e (\log x)^C}$ nonzero choices of $n_2$ gives $\ll \frac{M N^2}{Q D (\log x)^{C - O(1)}} \ll_A \frac{M N^2}{Q D (\log x)^{2A}}$.
   - *Non-coprime pairs $(n_1, n_2) > 1$ with $n_1 \neq n_2$:* Writing $n_1 = p n'_1$, $n_2 = p n'_2$ for a prime $p \ge z_0$ with $(p, q d e) = 1$, there are $\le \frac{2 N^2}{p^2 q d e}$ nonzero pairs $(n'_1, n'_2)$ with $n'_1 \equiv n'_2 \pmod{q d e}$; multiplying by the same `Lemma 2.4e` bound $\frac{M}{q d}\tau(q d)^2 (\log x)^4$ and summing $\sum_{p \ge z_0} p^{-2} \ll z_0^{-1}$ gives $\ll \frac{M N^2 (\log x)^{O(1)}}{Q D z_0} \ll_A \frac{M N^2}{Q D (\log x)^{2A}}$.
   - *Non-coprime moduli $(r_1, r_2) > 1$ with $n_1 \neq n_2$:* Let $p \ge z_0$ divide $(r_1, r_2)$. Since $(r_1 r_2, a e) = 1$, we have $(p, a e) = 1$; since $p \mid (m n_1 - a)$ and $p \mid (m n_2 - a)$ with $(p, a) = 1$, we have $(m, p) = 1$ and hence $p \mid (n_1 - n_2) \neq 0$, as well as $p q d \mid (m n_1 - a)$ (whether $p \mid q d$ or $p \nmid q d$, because $p \mid r_1 \implies p q d \mid q d r_1 \mid (m n_1 - a)$!). Split into two subcases:
     - **Subcase (a) ($p q d \le M x^{-\varepsilon/4}$):** `Lemma 2.4e` Part 2 applies directly modulo $p q d$, bounding the $m$-sum by $\ll \frac{M}{p q d} \tau(p q d)^2 (\log x)^4$. If $p \nmid q d$, then $p q d e \mid (n_1 - n_2) \neq 0$ gives $\le \frac{2 N^2}{p q d e}$ pairs $(n_1, n_2)$; if $p \mid q d$, summing over $p \mid q d$ saves another factor $\frac{1}{p}$ in $(q, d)$. In both cases we gain $\sum_{p \ge z_0} \frac{1}{p^2} \ll \frac{1}{z_0}$, yielding $\ll \frac{M N^2 (\log x)^{O(1)}}{Q D z_0} \ll_A \frac{M N^2}{Q D (\log x)^{2A}}$.
     - **Subcase (b) ($p q d > M x^{-\varepsilon/4}$):** Since $\frac{M}{Q D} \ge x^{99\varepsilon/100 - o(1)}$, this forces $p > \frac{M x^{-\varepsilon/4}}{5 Q D} \gg x^{0.74\varepsilon - o(1)} > x^{\varepsilon/2}$, so divisor bounds $\tau(\cdot) \ll x^{o(1)}$ beat $p^{-1}$ with a full power saving! If $p \nmid q d$: fix $(m, n_1)$ ($M N$ choices, $m n_1 \neq a$), choose divisors $(q, d, r_1, p)$ of $|m n_1 - a|$ ($x^{o(1)}$ choices), fix $e \sim E$, choose $n_2 \equiv n_1 \pmod{p q d e}$ with $n_2 \neq n_1$ ($\le \frac{2 N}{p q d e}$ choices), and choose $r_2 \mid |m n_2 - a|$ ($x^{o(1)}$ choices), giving $\ll x^{o(1)} M N \cdot E \cdot \frac{N}{x^{\varepsilon/2} Q D E} = x^{o(1)} \frac{M N^2}{Q D x^{\varepsilon/2}}$. If $p \mid q d$: then $p^2 \mid q d r_1 \mid (m n_1 - a) \neq 0$; summing over $p > x^{\varepsilon/2}$ gives at most $\sum_{p > x^{\varepsilon/2}} \frac{4 M N}{p^2} x^{o(1)} \ll x^{o(1)} \frac{M N}{x^{\varepsilon/2}}$ triples $(p, m, n_1)$, and then $x^{o(1)}$ choices of $(q, d, r_1) \mid |m n_1 - a|$, $E$ choices of $e$, $\le \frac{2 N}{q d e}$ choices of $n_2 \neq n_1$, and $x^{o(1)}$ choices of $r_2 \mid |m n_2 - a|$, again giving $\ll x^{o(1)} \frac{M N^2}{Q D x^{\varepsilon/2}} \ll_A \frac{M N^2}{Q D (\log x)^{2A}}$.
   - *Completion of $\mathcal{S}_3$:* On the surviving terms we retain $(e, r_1 r_2) = 1$ and do not discard $(q d, r_2) > 1$. Applying `2611.29075v1 Lemma 2.2` with $\ell = q d$, $b = a$, and Poisson summation in $m \equiv \mu \pmod{q d r_1 r_2}$ gives the exact $h \neq 0$ sum $M \mathcal{E}_2(a)$ plus the $h = 0$ main term (in which $a$ does not appear, so the exact identity $\frac{\varphi(q d e)^2 \varphi(q d r_1 r_2)}{\varphi(q d)\varphi(q d e r_1)\varphi(q d e r_2)} = 1$ and restoration of the dropped conditions proceed identically to `2611.29075v1` lines 498–503), completing the proof of `Lemma 2.1`. $\blacksquare$

---

### Lemma 2.2 (Uniform Moving-$a$ Bound on the First Exponential Sum $\mathcal{E}_1(a)$)

Let $\eta > 0$, $1 \le E \le x$, $M N \asymp x$, and $0 < |a| \le x^{1 + 1/32}$. Put $Z_a := (1 + \frac{|a|}{x})(\log x)^5$. Suppose
$$Z_a D R N^{3/2} \le x^{1 - 2\eta} \qquad \text{and} \qquad Q D R \le x^{1 - 2\eta}.$$
Then for all $1$-bounded sequences $(\alpha_n)$ and $(\lambda_{d, r})$, uniformly in $a$,
$$\mathcal{E}_1(a) \ll_\eta \frac{N^2}{Q D x^\eta}.$$

#### Proof of Lemma 2.2

Following `2611.29075v1 Lemma 4.1` (lines 519–555), fix $e, d, r_1, r_2, n_1, n_2, h$ with $(n_1, a d e r_1) = (n_2, a d e r_2) = 1$ and $m_0 := d e r_2$. Applying Bezout reciprocity $e(\frac{a h \overline{n_1}}{q d r_1}) = e(-\frac{a h \overline{q d r_1}}{n_1}) e(\frac{a h}{q d r_1 n_1})$ and Möbius expanding $\frac{1}{\varphi(q m_0)}$ and $\mathbf{1}_{(q, a n_2) = 1}$ writes the $q$-sum as
$$\Sigma = \frac{1}{\varphi(m_0)} \sum_{(g, m_0 n_1) = 1} \frac{\mu^2(g)}{\varphi(g)} \sum_{\substack{t \mid a n_2 \\ (t, n_1) = 1}} \mu(t) \sum_{(q', n_1) = 1} Q^{-2} f\!\left(\frac{[g, t] q'}{Q}\right) e\!\left(\frac{b \overline{q'}}{n_1}\right),$$
where $b := -a h \overline{d r_1 [g, t]} \pmod{n_1}$ and $f(u) := \psi_0(u) u^{-2} \widehat{\psi}_0(\frac{h M}{Q u d r_1}) e(\frac{a h}{Q u d r_1 n_1})$ is supported on $[1/2, 5/2]$.

Now check `2611.29075v1` line 540 at moving $|a|$: for $u \in [1/2, 5/2]$ and $1 \le |h| \le H_1 = \frac{Q D R}{M}(\log x)^5$, we have $|\frac{h M}{Q u d r_1}| \ll (\log x)^5$ and
$$\left|\frac{a h}{Q u d r_1 n_1}\right| \ll \frac{|a| H_1}{Q D R N} = \frac{|a|}{M N}(\log x)^5 \asymp \frac{|a|}{x}(\log x)^5 \le Z_a.$$
Hence $\|f^{(j)}\|_\infty \ll_j Z_a^j$ for every $j \ge 0$. Applying Poisson summation modulo $n_1$ to the smooth incomplete Kloosterman sum over $q'$ (`Y := Q/[g, t]`), the dual Fourier coefficients satisfy $|\widehat{f}(k Y / n_1)| \ll_j (n_1 Z_a / (|k| Y))^j$ for $k \neq 0$, so truncating at $|k| \le K := \frac{n_1 Z_a}{Y} x^{\eta/10}$ gives negligible tail $O(x^{-100})$; the zero frequency $k = 0$ is bounded by $\frac{Y}{n_1} |c_{n_1}(b)| \le \frac{Y}{n_1}(b, n_1)$, and each $1 \le |k| \le K$ is bounded by Weil's Kloosterman bound $|S(b, k; n_1)| \le \tau(n_1) n_1^{1/2} (b, k, n_1)^{1/2}$, yielding
$$\sum_{(q', n_1) = 1} f\!\left(\frac{q'}{Y}\right) e\!\left(\frac{b \overline{q'}}{n_1}\right) \ll x^{\eta/5 + o(1)} \left(Z_a n_1^{1/2} + \frac{Y}{n_1}(b, n_1)\right).$$
Notice that $(n_1, a) = 1$ (from $\alpha_{n_1}^{(1)}$) implies $(b, n_1) = (a h, n_1) = (h, n_1)$, and since $0 < |a| \le x^2$, $\tau(a n_2) \ll x^{o(1)}$ uniformly. Summing over $g \le 3 Q$, $t \mid a n_2$, and all outer variables (using $\sum_{1 \le |h| \le H_1}(h, n_1) \ll H_1 \tau(n_1)$) yields
$$\mathcal{E}_1(a) \ll x^{\eta/5 + o(1)} \frac{N^2 H_1}{D Q^2} \left(Z_a N^{1/2} + \frac{Q}{N}\right) = x^{\eta/5 + o(1)} \frac{N^2}{Q D} \cdot \frac{Z_a D R N^{3/2} + Q D R}{M N} \ll_\eta \frac{N^2}{Q D x^\eta}.$$
*(In `Theorem 2.0`, under `(T1)` and `(T2-Gold)`, $R \le (x^{57/64} N^{-1/2})^{1/4} = x^{57/256} N^{-1/8}$, so $D R N^{3/2} \le x^{57/256 + 11/16 + \varepsilon/100 + o(1)} = x^{233/256 + \varepsilon/100 + o(1)}$, leaving a massive $x^{-23/256}$ saving that easily absorbs $Z_a$ for every $|a| \le x^{1 + 1/32}$.)* $\blacksquare$

---

### Lemma 2.3 (Exact Shifted-Fourier Bezout Separation and Joint Cauchy–Schwarz in $\mathcal{E}_2(a)$)

Let $\mathcal{E}_2(a)$ be as in `Lemma 2.1`, with $M N \asymp x$, $Q D E \le N$, $D \le y_0$, and $a \in \mathbb{Z}\setminus\{0\}$. Write $F := \frac{2 N}{Q D E}$, let $\mathcal{N} = \mathcal{N}_1 \sqcup \dots \sqcup \mathcal{N}_J$ ($J \ll \exp(O((\log\log x)^7))$) be the coprime partition of $\{(r_1, r_2) \in (R, 2R]^2 : (r_1, r_2) = 1,\; P^-(r_1 r_2) \ge z_0\}$ from `[JM1, Lemma 13.2]`, and for $\tau \in \mathbb{R}$, $d \sim D$, squarefree $e \sim E$ with $(e, a) = 1$, and $1 \le j \le J$, set
$$\xi_{\tau, d}(h, r_1, r_2) := \frac{R^2 \lambda_{d, r_1} \overline{\lambda_{d, r_2}}}{r_1 r_2} e\!\left(-\frac{\tau h M}{d r_1 r_2}\right), \qquad I_j(f, n_1, n_2; \tau) := \sum_{\substack{(r_1, r_2) \in \mathcal{N}_j \\ (r_1 r_2, a e) = 1 \\ (r_1, n_1) = (r_2, n_2) = 1}} \sum_{1 \le |h| \le H_2} \xi_{\tau, d}(h, r_1, r_2)\, e\!\left(a h e f \frac{\overline{n_2 r_1}}{n_1 r_2}\right),$$
$$\mathcal{Z}(\tau, d, e, j) := \sum_{1 \le |f| \le F} \sum_{\substack{n_1, n_2 \\ (n_1, n_2) = 1 \\ n_1 \equiv n_2 \pmod e,\; (n_1 n_2, e) = 1}} \Psi\!\left(\frac{n_1}{N}\right) \Psi\!\left(\frac{n_2}{N}\right) \big|I_j(f, n_1, n_2; \tau)\big|^2.$$
Then, with **zero Taylor approximation of the Bezout phase** $e(\frac{a h}{q d r_1 r_2 n_1})$, uniformly for all $a \in \mathbb{Z}\setminus\{0\}$,
$$|\mathcal{E}_2(a)| \ll \frac{J N E^{1/2}}{Q D^{1/2} R^2} \left(1 + \frac{|a|}{x}\right)^{1/2} \sup_{\tau, d, e, j} \mathcal{Z}(\tau, d, e, j)^{1/2},$$
where the supremum runs over $|\tau| \ll (1 + |a|/x)/Q$, $d \sim D$ with $(d, a) = 1$, squarefree $e \sim E$ with $(e, a) = 1$, and $1 \le j \le J$. (Applying Cauchy–Schwarz outside the $\tau$-integral yields the slightly weaker factor $(1 + |a|/x)$ in place of $(1 + |a|/x)^{1/2}$, which already loses only $(\log x)^B$ on $0 < |a| \le x(\log x)^B$.)

#### Proof of Lemma 2.3

In $\mathcal{E}_2(a)$, every term has $n_1 \neq n_2$ and $q d e \mid (n_1 - n_2)$ with $q \in [Q/2, 5Q/2]$. Passing to the complementary divisor $f := \frac{n_1 - n_2}{q d e} \in \mathbb{Z}\setminus\{0\}$ gives $1 \le |f| \le F = \frac{2 N}{Q D E}$, $q = \frac{n_1 - n_2}{d e f}$, $(n_1 - n_2)/(q d) = e f$, $(n_1 n_2, e) = 1$ (from $(n_1, n_2) = 1$ and $e \mid (n_1 - n_2)$), and $(r_1 r_2, a e) = 1$.

Unlike `2611.29075v1` Section 5.1 (line 583), which drops $e(\frac{a h}{q d r_1 r_2 n_1})$ (invalid at $|a| \asymp x$ where $|\frac{a h}{q d r_1 r_2 n_1}| \asymp (\log x)^5 \gg 1$), we **retain the Bezout phase identically** and absorb it into the Fourier transform of $\psi_0$. Put
$$U := \frac{h M}{q d r_1 r_2}, \qquad V := \frac{a}{M n_1}, \qquad \text{so that } U V = \frac{a h}{q d r_1 r_2 n_1}.$$
By definition of $\widehat{\psi}_0(U) = \int_{\mathbb{R}} \psi_0(t) e(-t U)\,dt$ and the affine change of variables $t = q \tau + V$ ($dt = q\, d\tau$):
$$\widehat{\psi}_0(U)\, e(U V) = \int_{\mathbb{R}} \psi_0(t)\, e\big(-(t - V) U\big)\,dt = q \int_{\mathbb{R}} \psi_0(q \tau + V)\, e(-q \tau U)\, d\tau = q \int_{\mathbb{R}} \psi_0\!\left(q \tau + \frac{a}{M n_1}\right) e\!\left(-\frac{\tau h M}{d r_1 r_2}\right) d\tau.$$
Multiplying by $\frac{1}{q}\psi_0(\frac{q}{Q})$ yields the **exact identity**
$$\frac{1}{q}\psi_0\!\left(\frac{q}{Q}\right) \widehat{\psi}_0\!\left(\frac{h M}{q d r_1 r_2}\right) e\!\left(\frac{a h}{q d r_1 r_2 n_1}\right) = \int_{\mathbb{R}} \psi_0\!\left(\frac{q}{Q}\right) \psi_0\!\left(q \tau + \frac{a}{M n_1}\right) e\!\left(-\frac{\tau h M}{d r_1 r_2}\right) d\tau.$$
Observe two decisive properties of this identity:
1. **Exact decoupling:** The factor $\psi_0(\frac{q}{Q})\psi_0(q\tau + \frac{a}{M n_1})$ depends **only on $(\tau, d, e, f, n_1, n_2)$** and is completely independent of $(h, r_1, r_2)$, so it stays outside $I_j(f, n_1, n_2; \tau)$.
2. **Support length in $\tau$:** On $\operatorname{supp}(\psi_0(\frac{q}{Q})) \times \operatorname{supp}(\psi_0(q\tau + V))$, we have $q \in [Q/2, 5Q/2]$, $n_1 \in (N, 2N]$, $|V| = \frac{|a|}{M n_1} \ll \frac{|a|}{x}$, and $q \tau + V \in [1/2, 5/2]$. Hence $|\tau| \le \frac{5/2 + |V|}{q} \le \frac{C_1 (1 + |a|/x)}{Q}$ for an absolute constant $C_1$ (depending only on the implicit constants in $M N \asymp x$).

Inserting the identity into $\mathcal{E}_2(a)$ and moving absolute values inside the $(e, d, j, f, n_1, n_2)$ sums and $\tau$-integral gives
$$|\mathcal{E}_2(a)| \le \frac{1}{R^2} \sum_{\substack{e \sim E \\ (e, a) = 1}} \mu^2(e) \sum_{\substack{d \sim D \\ (d, a) = 1}} \frac{1}{d} \sum_{j \le J} \int_{\mathcal{I}_\tau} \sum_{1 \le |f| \le F} \sum_{n_1, n_2}^{\mathbf{N}} \left|\psi_0\!\left(\frac{q}{Q}\right) \psi_0\!\left(q \tau + \frac{a}{M n_1}\right)\right| \big|I_j(f, n_1, n_2; \tau)\big|\, d\tau,$$
where $\mathcal{I}_\tau := [-\frac{C_1(1 + |a|/x)}{Q}, \frac{C_1(1 + |a|/x)}{Q}]$ and $\sum^{\mathbf{N}}$ runs over $(n_1, n_2)$ satisfying `2611.29075v1` eq. `(10)` (with $(n_1 n_2, a) = 1$ from $\alpha^{(1)}$). Now apply Cauchy–Schwarz **jointly over $(\tau, f, n_1, n_2)$** for each fixed $(e, d, j)$:
- *First factor squared:* Integrating over $\tau \in \mathbb{R}$ **first** for each fixed $(f, n_1, n_2)$ (which fixes $q = \frac{n_1 - n_2}{d e f} \in [Q/2, 5Q/2]$ and $V = \frac{a}{M n_1}$) gives
  $$\int_{\mathbb{R}} \left|\psi_0\!\left(\frac{q}{Q}\right) \psi_0\!\left(q \tau + \frac{a}{M n_1}\right)\right|^2 d\tau = \frac{1}{q}\left|\psi_0\!\left(\frac{q}{Q}\right)\right|^2 \int_{\mathbb{R}} |\psi_0(t)|^2\,dt \ll \frac{1}{Q},$$
  **completely independent of $a$!** Since each triple $(f, n_1, n_2)$ is determined by $(n_1, q, f)$ with $n_1 \sim N$, $q \in [Q/2, 5Q/2]$, $1 \le |f| \le F = \frac{2N}{Q D E}$, the number of such triples is $\ll N \cdot Q \cdot F \ll \frac{N^2}{D E}$. Thus the first factor squared is $\ll \frac{N^2}{Q D E}$.
- *Second factor squared:* Enlarging $\sum^{\mathbf{N}}$ by positivity (keeping $n_1 \equiv n_2 \pmod e$ and $(n_1 n_2, e) = (n_1, n_2) = 1$, and inserting $\Psi(n_1/N)\Psi(n_2/N) \ge 1$) yields
  $$\int_{\mathcal{I}_\tau} \mathcal{Z}(\tau, d, e, j)\, d\tau \ll \frac{1 + |a|/x}{Q} \sup_{\tau \in \mathcal{I}_\tau} \mathcal{Z}(\tau, d, e, j).$$

Multiplying the two square roots and summing over $e \sim E$, $d \sim D$ (weighted by $1/d$), and $j \le J$ gives
$$|\mathcal{E}_2(a)| \ll \frac{1}{R^2} \cdot E \cdot 1 \cdot J \cdot \left(\frac{N^2}{Q D E}\right)^{1/2} \left(\frac{1 + |a|/x}{Q}\right)^{1/2} \sup_{\tau, d, e, j} \mathcal{Z}^{1/2} = \frac{J N E^{1/2}}{Q D^{1/2} R^2} \left(1 + \frac{|a|}{x}\right)^{1/2} \sup_{\tau, d, e, j} \mathcal{Z}^{1/2}. \quad \blacksquare$$

---

### Lemma 2.4 (Divisor-Bundling $1/n''$ Norm Decay and Final Bound on $\mathcal{E}_2(a)$ via `ABL Theorem 6`)

Let $\vartheta_{\mathrm{KS}} = 2\theta_{\mathrm{ABL}} \le \frac{7}{32}$, $\eta > 0$, $C \ge 0$, and $M, N, Q, R, D, E \ge 1$ with $M N \asymp x$, $0 < |a| \le x^2$, and
$$\begin{aligned}
(\text{P0}) &\qquad Q \le M, \qquad D \le y_0, \qquad Q D E \le N, \\
(\text{P1-Gold}) &\qquad \left(1 + \frac{|a|}{x}\right) \frac{N D}{M E} \le x^{-3\eta}, \\
(\text{P2-Gold}) &\qquad \left(1 + \frac{|a|}{x}\right) E^4 |a|^{\vartheta_{\mathrm{KS}}/2} \left(1 + \frac{N}{M} + \frac{|a|}{x}\right)^{1/2} N^{1/2} Q^{1/2} R^4 \le x^{1 - 4\eta}, \\
(\text{P3-ABL}) &\qquad \left(1 + \frac{|a|}{x}\right) E^{7/2} \left(1 + \frac{N}{M}\right)^{1/4} N Q^{1/2} R^{5/2} \le x^{1 - 4\eta}.
\end{aligned}$$
Then for all $1$-bounded sequences $(\alpha_n)$ and $(\lambda_{d, r})$ with $\lambda_{d, r}$ supported on $P^-(r) \ge z_0$, uniformly in $a$,
$$\mathcal{E}_2(a) \ll_\eta \frac{N^2}{Q D x^\eta}.$$

#### Proof of Lemma 2.4

By `Lemma 2.3` and $J = x^{o(1)}$, it suffices to prove uniformly over $\tau \in \mathcal{I}_\tau$, $d \sim D$, squarefree $e \sim E$ with $(e, a) = 1$, and $1 \le j \le J$ that
$$\left(1 + \frac{|a|}{x}\right) \mathcal{Z}(\tau, d, e, j) \ll_\eta \frac{R^4 N^2}{D E x^{5\eta/2 - o(1)}}. \tag{2.1}$$

**Step 1 (Expansion of $\mathcal{Z}$ and diagonal bound $\mathcal{Z}_=$).**  
Expanding $|I_j(f, n_1, n_2; \tau)|^2$ exactly as in `2611.29075v1` §5.3 (lines 653–674) gives $(r_1 r_1', r_2 r_2') = 1$ (since $(r_1, r_2), (r_1', r_2') \in \mathcal{N}_j$) and hence $(n_2 r_1 r_1', n_1 r_2 r_2') = 1$; by `2611.29075v1 Lemma 2.3`,
$$\mathcal{Z} = \sum_{\substack{(h, r_1, r_2) \\ (h', r_1', r_2')}} \xi_{\tau, d}(h, r_1, r_2)\overline{\xi_{\tau, d}(h', r_1', r_2')} \sum_{1 \le |f| \le F} \sum_{\substack{n_1, n_2 \\ (n_1, n_2) = 1,\; n_1 \equiv n_2 \pmod e \\ (n_1 n_2, e) = 1,\; (n_1, \rho) = (n_2, \sigma) = 1}} \Psi\!\left(\frac{n_1}{N}\right)\Psi\!\left(\frac{n_2}{N}\right) e\!\left(a e f k \frac{\overline{n_2 \rho}}{n_1 \sigma}\right),$$
where $\rho := r_1 r_1'$, $\sigma := [r_2, r_2']$, $k := \frac{h r_1' r_2' - h' r_1 r_2}{(r_2, r_2')}$, $1 \le |h|, |h'| \le H_2$, and $(r_1 r_2 r_1' r_2', a e) = 1$. Write $\mathcal{Z} = \mathcal{Z}_= + \mathcal{Z}_{\neq}$ according to $k = 0$ or $k \neq 0$.

For $k = 0$, $h r_1' r_2' = h' r_1 r_2$ leaves at most $x^{o(1)} H_2 R^2$ pairs of triples by the divisor bound, and for each pair the $(f, n_1, n_2)$-sum is $\ll F N(N/E + 1) \ll F N^2 / E$ (as $E \le Q D E \le N$). Using $H_2 F = \frac{2 R^2 N (\log x)^5}{M E}$ and `(P1-Gold)`:
$$\left(1 + \frac{|a|}{x}\right) \mathcal{Z}_= \ll x^{o(1)} \left(1 + \frac{|a|}{x}\right) H_2 R^2 \frac{F N^2}{E} = x^{o(1)} \frac{R^4 N^2}{D E} \cdot \left(1 + \frac{|a|}{x}\right)\frac{N D}{M E} \ll \frac{R^4 N^2}{D E x^{3\eta - o(1)}}.$$

**Step 2 (Setup of $\mathcal{Z}_{\neq}$ with $a$ pulled outside into `ABL Theorem 6`).**  
Split $\mathcal{Z}_{\neq}$ by the sign $\sigma_0 \in \{\pm 1\}$ of $f k$ and into $O(\log x)$ dyadic pairs $(R^*, S^*)$ with $R^2 \le R^* \le 2 R^2$, $R \le S^* < 4 R^2$, $\rho \sim R^*$, and $\sigma \sim S^*$. Since $(r_2, r_2') = r_2 r_2'/\sigma > R^2/(2 S^*)$, we have $|k| \le \frac{8 H_2 R^2}{(r_2, r_2')} < 16 H_2 S^*$, and hence (with **no $|a|$ factor** inside $n$!)
$$1 \le n := e |f k| \le N_0^* := 32 E F H_2 S^* = 64(\log x)^5 \frac{N}{M} R^2 S^*.$$
(If $N_0^* < 1$, then $\mathcal{Z}_{\neq} = 0$ identically; hence assume $N_0^* \ge 1$.) For $1 \le n \le N_0^*$, $\rho \sim R^*$, $\sigma \sim S^*$, define
$$b_{n, \rho, \sigma} := \sum_{\substack{1 \le |f| \le F \\ (h, r_1, r_2),\; (h', r_1', r_2') \\ r_1 r_1' = \rho,\; [r_2, r_2'] = \sigma,\; e f k = \sigma_0 n}} \xi_{\tau, d}(h, r_1, r_2) \overline{\xi_{\tau, d}(h', r_1', r_2')}.$$
On the support of $b_{n, \rho, \sigma}$, we have $(e, \sigma) = (\rho, \sigma) = 1$, so for $(n_1, e) = 1$ the coprimality conditions in $\mathcal{Z}_{\neq}$ collapse to $(e \rho n_2, \sigma n_1) = 1$. Splitting $n_1 \equiv n_2 \pmod e$ into the $\varphi(e) \le 2 E$ reduced residue classes $u \pmod e$ (`(u, e) = 1`), the $(R^*, S^*, \sigma_0)$-subsum of $\mathcal{Z}_{\neq}$ equals
$$\sum_{\substack{u \pmod e \\ (u, e) = 1}} \sum_{1 \le n \le N_0^*} \sum_{\rho \sim R^*} \sum_{\sigma \sim S^*} b_{n, \rho, \sigma} \sum_{\substack{n_1 \equiv u,\; n_2 \equiv u \pmod e \\ (e \rho n_2, \sigma n_1) = 1}} \Psi\!\left(\frac{n_1}{N}\right) \Psi\!\left(\frac{n_2}{N}\right) e\!\left((\sigma_0 a)\, n \frac{\overline{\rho n_2}}{\sigma n_1}\right).$$
Splitting $\Psi = \Psi_1 + \Psi_2 + \Psi_3$ with $\operatorname{supp}(\Psi_i) \subseteq [c_i, 1.9 c_i]$ ($c_1 = 0.45, c_2 = 0.8, c_3 = 1.4$) and multiplying by a smooth indicator $w(n, \rho, \sigma) = 1$ on $[1, N_0^*] \times [R^*, 2 R^*] \times [S^*, 2 S^*]$ puts each $(u, i, i')$-sum into the exact form of `ABL Theorem 6` (with the 2-line conjugation extension of `Remark 1.1` when $\sigma_0 a < 0$) at parameters
$$(\mathsf{C}, \mathsf{D}, \mathsf{N}, \mathsf{R}, \mathsf{S}, \mathsf{q}_0) = \big(0.99 c_i N,\; 0.99 c_{i'} N,\; N_0^*,\; R^*,\; S^*,\; e\big), \qquad a_{\mathrm{ABL}} = |a|.$$

**Step 3 (Proof of exact $1/n''$ decay for $\|\widetilde{\mathbf{b}}(n'')\|_2^2$ with zero $+1$ term).**  
We prove that for **every** integer $n'' \mid |a|^\infty$ with $1 \le n'' \le 2 N_0^*$,
$$\|\widetilde{\mathbf{b}}(n'')\|_2^2 := \sum_{1 \le m \le N_0^*/n''} \sum_{\rho \sim R^*} \sum_{\sigma \sim S^*} |b_{m n'', \rho, \sigma}|^2 \ll x^{o(1)} \frac{F H_2^2 R^4}{n''} \left(1 + \frac{H_2}{R^2}\right). \tag{2.2}$$
*Proof of (2.2):* Write $\mathbf{r} := (r_1, r_1', r_2, r_2')$. Given $(n, \rho, \sigma)$ with $n'' \mid n$, since $f \mid n$, $k = \sigma_0 n / (e f)$, $r_1, r_1' \mid \rho$, and $r_2, r_2' \mid \sigma$, there are at most $2 \tau(n) \tau(\rho) \tau(\sigma)^2 \ll x^{o(1)}$ compatible triples $(f, k, \mathbf{r})$. Letting $\nu_0(k; \mathbf{r})$ denote the number of pairs $(h, h')$ with $1 \le |h|, |h'| \le H_2$ and $h r_1' r_2' - h' r_1 r_2 = k (r_2, r_2')$, the $1$-boundedness of $\xi_{\tau, d}$ and Cauchy–Schwarz give $|b_{n, \rho, \sigma}|^2 \ll x^{o(1)} \sum_{(f, k, \mathbf{r}) \mapsto (n, \rho, \sigma)} \nu_0(k; \mathbf{r})^2$. Summing over all $(n, \rho, \sigma)$ with $n'' \mid n$:
$$\|\widetilde{\mathbf{b}}(n'')\|_2^2 \ll x^{o(1)} \sum_{\substack{\mathbf{r} \sim R \\ (r_1 r_1', r_2 r_2') = 1 \\ (r_1 r_1' r_2 r_2', a e) = 1}} \sum_{\substack{1 \le |f| \le F,\; k \neq 0 \\ n'' \mid e f k}} \nu_0(k; \mathbf{r})^2.$$
Crucially, because **$(e, a) = 1$** (`Lemma 2.1`) and $n'' \mid |a|^\infty$, we have **$(n'', e) = 1$**, so $n'' \mid e f k \iff n'' \mid f k$. Writing $d_f := \gcd(n'', |f|)$ and $d_k := n'' / d_f$ (so $d_f d_k = n''$, $d_f \mid f$, $d_k \mid k$), since $1 \le |f| \le F$ is nonzero, there are zero solutions $f$ if $d_f > F$ and at most $2 \lfloor F / d_f \rfloor \le \frac{2 F}{d_f}$ solutions $f$ if $d_f \le F$ (no $+1$ term!). Meanwhile, as in `2611.29075v1` lines 723–729, the solutions $(h, h')$ of $h r_1' r_2' - h' r_1 r_2 = k (r_2, r_2')$ lie in a coset of the lattice generated by $(\frac{r_1 r_2}{g_1 g_2}, \frac{r_1' r_2'}{g_1 g_2})$ where $g_1 := (r_1, r_1')$ and $g_2 := (r_2, r_2')$ (noting $(r_1 r_2, r_1' r_2') = g_1 g_2$ because $(r_1 r_1', r_2 r_2') = 1$), so
$$\max_{k \neq 0} \nu_0(k; \mathbf{r}) \le 1 + \frac{2 H_2 g_1 g_2}{R^2}.$$
Hence
$$\|\widetilde{\mathbf{b}}(n'')\|_2^2 \ll x^{o(1)} \sum_{\substack{d_f d_k = n'' \\ d_f \le F}} \frac{F}{d_f} \sum_{\substack{\mathbf{r} \sim R \\ (r_1 r_1', r_2 r_2') = 1 \\ (r_1 r_1' r_2 r_2', a e) = 1}} \left(1 + \frac{H_2 g_1 g_2}{R^2}\right) \sum_{\substack{k \neq 0 \\ d_k \mid k}} \nu_0(k; \mathbf{r}).$$
Now write $r_1 = g_1 t_1$, $r_1' = g_1 t_1'$, $r_2 = g_2 s_2$, $r_2' = g_2 s_2'$ ($1 \le g_1, g_2 \le 2 R$, with $t_1, t_1' \in (R/g_1, 2R/g_1]$ and $s_2, s_2' \in (R/g_2, 2R/g_2]$, each interval containing at most $\lfloor 2R/g_i \rfloor \le 2R/g_i$ integers). Dividing $h r_1' r_2' - h' r_1 r_2 = k g_2$ by $g_2$ gives
$$k = g_1 \big(h t_1' s_2' - h' t_1 s_2\big) =: g_1 (u - v), \qquad u := h t_1' s_2', \quad v := h' t_1 s_2.$$
Observe all three structural constraints:
1. Since $d_k \mid n'' \mid |a|^\infty$ and $(r_1 r_1' r_2 r_2', a) = 1$, we have **$(d_k, g_1 t_1 t_1' s_2 s_2') = 1$**; in particular $(d_k, g_1) = 1$, so $d_k \mid k \iff d_k \mid (u - v) \iff v \equiv u \pmod{d_k}$.
2. Since $k \neq 0$, we have **$u \neq v$**, so $v - u$ is a **nonzero** multiple of $d_k$, forcing **$|v - u| \ge d_k$**!
3. Since $1 \le |h|, |h'| \le H_2$ and $t_1, t_1' \le 2 R / g_1$, $s_2, s_2' \le 2 R / g_2$, both $u$ and $v$ are nonzero integers bounded in absolute value by
   $$1 \le |u|, |v| \le X_g := \frac{4 H_2 R^2}{g_1 g_2}.$$
Therefore, for each fixed $(g_1, g_2)$ and each of the $\ll H_2 \frac{R}{g_1}\frac{R}{g_2} = \frac{H_2 R^2}{g_1 g_2}$ triples $(h, t_1', s_2')$ (which determines $u$), any integer $v \in [-X_g, X_g]$ with $v \neq u$ and $v \equiv u \pmod{d_k}$ has the form $v = u + m d_k$ with $m \in \mathbb{Z}\setminus\{0\}$ and $|m| d_k = |v - u| \le 2 X_g$; thus there are **zero** solutions if $d_k > 2 X_g$, and in all cases at most
$$2 \left\lfloor \frac{2 X_g}{d_k} \right\rfloor \le \frac{4 X_g}{d_k} = \frac{16 H_2 R^2}{g_1 g_2 d_k}$$
values of $v$ — with **exact zero $+1$ term**! For each such nonzero $v$, the divisor bound allows at most $2 \tau_3(|v|) \ll x^{o(1)}$ factorizations $v = h' t_1 s_2$. Summing over $1 \le g_1, g_2 \le 2 R$:
$$\sum_{\substack{\mathbf{r} \sim R \\ (r_1 r_1', r_2 r_2') = 1 \\ (r_1 r_1' r_2 r_2', a e) = 1}} \left(1 + \frac{H_2 g_1 g_2}{R^2}\right) \sum_{\substack{k \neq 0 \\ d_k \mid k}} \nu_0(k; \mathbf{r}) \ll x^{o(1)} \sum_{g_1 \le 2R} \sum_{g_2 \le 2R} \left(1 + \frac{H_2 g_1 g_2}{R^2}\right) \frac{H_2 R^2}{g_1 g_2} \cdot \frac{H_2 R^2}{g_1 g_2 d_k}$$
$$= x^{o(1)} \frac{H_2^2 R^4}{d_k} \sum_{g_1 \le 2R} \sum_{g_2 \le 2R} \left(\frac{1}{g_1^2 g_2^2} + \frac{H_2}{R^2 g_1 g_2}\right) \ll x^{o(1)} \frac{H_2^2 R^4}{d_k}\left(1 + \frac{H_2}{R^2}\right),$$
using $\sum_{g \le 2R} g^{-2} \ll 1$ and $\sum_{g \le 2R} g^{-1} \ll \log(2R) \ll x^{o(1)}$. Finally, summing over $d_f d_k = n''$ (`\tau(n'') \ll x^{o(1)}` since $n'' \le 2 N_0^* \ll x^3$) gives (2.2)! Note also that by `(P0)`, $\frac{H_2}{R^2} = \frac{Q D (\log x)^5}{M} \le y_0 (\log x)^5 = x^{o(1)}$, so with $B_0 := F^{1/2} H_2 R^2 = x^{o(1)} \frac{(N Q D)^{1/2} R^4}{M E^{1/2}}$ we have
$$\|\widetilde{\mathbf{b}}(n'')\|_2^2 \ll x^{o(1)} \frac{B_0^2}{n''} \qquad \text{for all } n'' \mid |a|^\infty,\; 1 \le n'' \le 2 N_0^*, \qquad\text{and}\qquad \|\mathbf{b}\|_2^2 \ll x^{o(1)} B_0^2.$$

**Step 4 (Evaluating all three sub-terms of `ABL Theorem 6` with $\mathsf{q}_0 = e \sim E$).**  
Recall $\mathsf{C} \asymp \mathsf{D} \asymp N$, $\mathsf{R} = R^* \asymp R^2$, $\mathsf{S} = S^* < 4 R^2$, $\mathsf{N} = N_0^* = 64(\log x)^5 \frac{N}{M} R^2 S^*$, and $\mathsf{q}_0 = e \sim E$. Thus $\mathsf{R}\mathsf{S} + \frac{\mathsf{N}}{n''} \le \mathsf{R}\mathsf{S} + \mathsf{N} \ll (\log x)^5 (1 + \frac{N}{M}) R^2 S^*$ and $\mathsf{C} + \mathsf{R}\mathsf{D} \ll N R^2$. Computing each of the three terms in $K(|a|, \mathsf{C}, \mathsf{D}, \mathsf{N}, \mathsf{R}, \mathsf{S})^2$ of `ABL Theorem 6` (with $2\theta_{\mathrm{ABL}} = \vartheta_{\mathrm{KS}} \le \frac{7}{32}$):
1. *Regular spectrum (`n''`-sum):*
   - First sub-term: $\mathsf{C}\mathsf{S}(\mathsf{R}\mathsf{S} + \frac{\mathsf{N}}{n''})(\mathsf{C} + \mathsf{R}\mathsf{D}) \ll (\log x)^5 (1 + \frac{N}{M}) N^2 R^4 (S^*)^2 \ll (\log x)^5 (1 + \frac{N}{M}) N^2 R^8$.
   - Second sub-term: $|a|\mathsf{S}\mathsf{N}\mathsf{R} = 64(\log x)^5 |a| \frac{N}{M} R^2 R^* (S^*)^2 \ll (\log x)^5 \frac{|a|}{M N} N^2 R^4 (S^*)^2 \ll (\log x)^5 \frac{|a|}{x} N^2 R^8$.
   - Summing $(n'')^{\vartheta_{\mathrm{KS}}} \|\widetilde{\mathbf{b}}(n'')\|_2^2$ over $n'' \mid |a|^\infty$: since $1 - \vartheta_{\mathrm{KS}} = \frac{25}{32} > 0$ and $0 < |a| \le x^2$ has $\omega(|a|) \ll \frac{\log x}{\log\log x}$,
     $$\sum_{\substack{n'' \mid |a|^\infty \\ n'' \le 2 N_0^*}} (n'')^{\vartheta_{\mathrm{KS}} - 1} \le \prod_{p \mid |a|} \big(1 - p^{-25/32}\big)^{-1} \le \exp\!\left(O\!\left(\sum_{p \le 3\log x} p^{-25/32}\right)\right) = \exp\!\left(O\!\left(\frac{(\log x)^{7/32}}{\log\log x}\right)\right) = x^{o(1)}.$$
   - Including $\mathsf{q}_0^2 \asymp E^2$ and $|a|^{\vartheta_{\mathrm{KS}}}$, the regular term in $K^2$ is $\ll x^{o(1)} |a|^{\vartheta_{\mathrm{KS}}} E^2 (1 + \frac{N}{M} + \frac{|a|}{x}) N^2 R^8 B_0^2$.
2. *Exceptional spectrum (`ABL Theorem 6`, second line):*
   $$\mathsf{q}_0\, \mathsf{C}^2 \mathsf{D}\mathsf{S} \sqrt{\mathsf{R}(\mathsf{R}\mathsf{S} + \mathsf{N})}\, \|\mathbf{b}\|_2^2 \ll E \cdot N^3 S^* \sqrt{R^2 \cdot (\log x)^5 \left(1 + \frac{N}{M}\right) R^2 S^*}\, B_0^2 \ll (\log x)^{5/2} E \left(1 + \frac{N}{M}\right)^{1/2} N^3 R^5 B_0^2.$$
3. *Zero-mode (`m = 0`):*
   $$\mathsf{q}_0\, \mathsf{D}^2 \mathsf{N}\mathsf{R}\, \|\mathbf{b}\|_2^2 \ll (\log x)^5 E \frac{N}{M} N^2 R^6 B_0^2,$$
   which is strictly dominated by the regular spectrum term (since $E^2 |a|^{\vartheta_{\mathrm{KS}}} (1 + \frac{N}{M}) N^2 R^8 \ge E \frac{N}{M} N^2 R^6$).

Taking square roots, multiplying by `ABL Theorem 6`'s outer factor $(|a| e \mathsf{C}\mathsf{D}\mathsf{N}\mathsf{R}\mathsf{S})^{\varepsilon_1 + O(\varepsilon_0)} e^{3/2} \ll x^{\eta/2} E^{3/2}$ (choosing $\varepsilon_1, \varepsilon_0$ small in terms of $\eta$), and summing over the $\varphi(e) \le 2 E$ classes $u \pmod e$, the $9$ pairs $(i, i')$, $\sigma_0 \in \{\pm 1\}$, and $O(\log x)$ pairs $(R^*, S^*)$ yields
$$\begin{aligned}
\mathcal{Z}_{\neq} &\ll_\eta x^{\eta/2 + o(1)} E^{5/2} \left[ |a|^{\vartheta_{\mathrm{KS}}/2} E \left(1 + \frac{N}{M} + \frac{|a|}{x}\right)^{1/2} N R^4 + E^{1/2} \left(1 + \frac{N}{M}\right)^{1/4} N^{3/2} R^{5/2} \right] \frac{(N Q D)^{1/2} R^4}{M E^{1/2}} \\
&= x^{\eta/2 + o(1)} \frac{R^4 N^2}{D E} \cdot \frac{D^{3/2}}{M N} \left[ E^4 |a|^{\vartheta_{\mathrm{KS}}/2} \left(1 + \frac{N}{M} + \frac{|a|}{x}\right)^{1/2} N^{1/2} Q^{1/2} R^4 + E^{7/2} \left(1 + \frac{N}{M}\right)^{1/4} N Q^{1/2} R^{5/2} \right].
\end{aligned}$$
Multiplying by $(1 + \frac{|a|}{x})$ and invoking `(P2-Gold)`, `(P3-ABL)`, $D \le y_0 = x^{o(1)}$, and $M N \asymp x$ gives
$$\left(1 + \frac{|a|}{x}\right) \mathcal{Z}_{\neq} \ll_\eta \frac{R^4 N^2}{D E} \cdot x^{\eta/2 - 4\eta + o(1)} = \frac{R^4 N^2}{D E x^{7\eta/2 - o(1)}}.$$
Combining with $\mathcal{Z}_=$ establishes (2.1) and completes the proof of `Lemma 2.4`. $\blacksquare$

---

### Completion of the Proof of `Theorem 2.0` (`Theorem 1.4-Goldbach`)

Let $\mathcal{S}_0(a)$ denote the sum in `Theorem 2.0`. By `(T1)`, `(T2-Gold)`, and $M N \asymp x$, we have
$$\frac{N}{M} \ll x^{\varepsilon/100}, \qquad Q \le N x^{-\varepsilon} \le M, \qquad R \le x^{57/256} < x^{1/4}, \qquad Q R \le x^{3/4 + \varepsilon/200}.$$
If $R \le x^{\varepsilon/2}$, then every modulus satisfies $q r \le 4 Q R \le 4 N x^{-\varepsilon/2} \le x^{1/2 - 99\varepsilon/200}$, so the Bombieri–Vinogradov theorem (uniform in $\sup_{(a, q) = 1}$) gives the claim immediately. Assume therefore $R > x^{\varepsilon/2}$.

1. **Divisor truncation to $1$-bounded sequences:** Exactly as in `Lichtman3` (`Proof of Proposition 3.1`) and `T1 Lemma 2.4g` Step 1, truncate $\alpha_n, \beta_m, \lambda_q, \nu_r$ at $\tau(\cdot) \le (\log x)^{C_0}$ for $C_0 = C_0(A, B_0)$ sufficiently large (bounding the tail via `Lemma 2.4e` at modulus $1$ and the $m n = a$ diagonal bound $\tau(|a|) Q R \ll x^{3/4 + \varepsilon/200 + o(1)}$), and note by `[JM1, Lemma 13.7]` (`Lichtman3 Lemma 4.3`) that $\alpha_n \mathbf{1}_{\tau(n) \le (\log x)^{C_0}}$ retains `(SW)`. Dividing through by $(\log x)^{4 B_0 C_0}$ and replacing $A$ by $A + 4 B_0 C_0$, all four sequences $\alpha_n, \beta_m, \lambda_q, \nu_r$ are $1$-bounded.
2. **Smooth/rough modulus factorization:** Write each $r \sim R$ uniquely as $r = d r'$ with $d = \operatorname{sm}(r; z_0)$, so $P^+(d) \le z_0 < P^-(r')$. Moduli with $d \ge y_0$ satisfy $\operatorname{sm}(q r; z_0) \ge y_0$, so `JM1 Lemma 13.10` (§1.2, uniform in $\sup_{(a, q r) = 1}$) bounds their total contribution by $O_{A, B_0}(x(\log x)^{-A})$. Splitting $d < y_0$ into $O(\log x)$ dyadic intervals $d \sim D \le y_0$ leaves $r' \sim R' \le R / D$ with $1$-bounded $\gamma_{q, d} := \lambda_q$ and $\lambda_{d, r'} := \nu_{d r'}\mathbf{1}_{P^+(d) \le z_0 < P^-(r')}\mathbf{1}_{r \sim R}$.
3. **Choice of $E$ and exact $\varepsilon$-budget verification in `Lemmas 2.1, 2.2, 2.4`:**
   - **Case 1 ($0 < |a| \le x(\log x)^B$):** Set **$E := x^{\varepsilon/20}$** and **$\eta := \varepsilon / 200$**. Then:
     - `Lemma 2.1` & `(P0)`: $Q D E (\log x)^C \le Q y_0 x^{\varepsilon/20} (\log x)^C < Q x^\varepsilon \le N$; $Q D R' \le Q R \le x^{3/4 + \varepsilon/200} \le x^{1 - 2\varepsilon}$;
     - `Lemma 2.2`: $Z_a D R' N^{3/2} \ll_B (\log x)^{B+5} x^{233/256 + \varepsilon/100 + o(1)} \le x^{1 - 2\eta}$;
     - `(P1-Gold)`: $(1 + \frac{|a|}{x}) \frac{N D}{M E} \ll_B (\log x)^B x^{\varepsilon/100 - \varepsilon/20 + o(1)} = x^{-\frac{1}{25}\varepsilon + o(1)} \le x^{-3\eta}$ (since $3\eta = \frac{3}{200}\varepsilon < \frac{8}{200}\varepsilon = \frac{1}{25}\varepsilon$);
     - `(P2-Gold)`: $(1 + \frac{|a|}{x}) E^4 |a|^{\vartheta_{\mathrm{KS}}/2} (1 + \frac{N}{M} + \frac{|a|}{x})^{1/2} N^{1/2} Q^{1/2} (R')^4 \ll_B (\log x)^{O(B)} x^{\frac{4}{20}\varepsilon + \frac{7}{64} + \frac{1}{200}\varepsilon} \cdot x^{\frac{57}{64} - \varepsilon} = x^{1 - \frac{159}{200}\varepsilon + o(1)} \le x^{1 - 4\eta}$;
     - `(P3-ABL)`: $(1 + \frac{|a|}{x}) E^{7/2} (1 + \frac{N}{M})^{1/4} N Q^{1/2} (R')^{5/2} \ll_B (\log x)^B x^{\frac{7}{40}\varepsilon + \frac{1}{400}\varepsilon} \cdot x^{1 - \varepsilon} = x^{1 - \frac{329}{400}\varepsilon + o(1)} \le x^{1 - 4\eta}$.
     *(Indeed, the same choice $E = x^{\varepsilon/20}$ also covers all $0 < |a| \le x^{1 + \varepsilon/50}$, where the exponents of $\varepsilon$ in `(P1-Gold)`, `(P2-Gold)`, `(P3-ABL)` are $-\frac{1}{50}$, $-\frac{2457}{3200}$, $-\frac{321}{400}$ respectively.)*
   - **Case 2 ($0 < |a| \le x^{1 + \varepsilon/20}$):** Set **$E := x^{\varepsilon/10}$** (matching `2611.29075v1` §6) and **$\eta := \varepsilon / 100$**. Then:
     - `Lemma 2.1` & `(P0)`: $Q D E (\log x)^C \le Q y_0 x^{\varepsilon/10} (\log x)^C < Q x^\varepsilon \le N$;
     - `Lemma 2.2`: $Z_a D R' N^{3/2} \ll x^{\varepsilon/20 + 233/256 + \varepsilon/100 + o(1)} \le x^{1 - 2\eta}$;
     - `(P1-Gold)`: $(1 + \frac{|a|}{x}) \frac{N D}{M E} \ll x^{\frac{1}{20}\varepsilon + \frac{1}{100}\varepsilon - \frac{1}{10}\varepsilon + o(1)} = x^{-\frac{1}{25}\varepsilon + o(1)} \le x^{-3\eta}$ (since $3\eta = \frac{3}{100}\varepsilon < \frac{4}{100}\varepsilon = \frac{1}{25}\varepsilon$);
     - `(P2-Gold)`: $(1 + \frac{|a|}{x}) E^4 |a|^{\frac{7}{64}} (1 + \frac{N}{M} + \frac{|a|}{x})^{1/2} N^{1/2} Q^{1/2} (R')^4 \ll x^{(\frac{1}{20} + \frac{4}{10} + \frac{7}{1280} + \frac{1}{40})\varepsilon + \frac{7}{64}} \cdot x^{\frac{57}{64} - \varepsilon} = x^{1 - \frac{133}{256}\varepsilon} \le x^{1 - 4\eta}$;
     - `(P3-ABL)`: $(1 + \frac{|a|}{x}) E^{7/2} (1 + \frac{N}{M})^{1/4} N Q^{1/2} (R')^{5/2} \ll x^{(\frac{1}{20} + \frac{7}{20} + \frac{1}{400})\varepsilon} \cdot x^{1 - \varepsilon} = x^{1 - \frac{239}{400}\varepsilon} \le x^{1 - 4\eta}$.

In both cases, `Lemmas 2.2 and 2.4` give $\mathcal{E}_1(a), \mathcal{E}_2(a) \ll \frac{N^2}{Q D x^\eta}$, and `Lemma 2.1` yields $\mathcal{S}(a) \ll x(\log x)^{-A - 1} + M N x^{-\eta/2 + o(1)} \ll x(\log x)^{-A - 1}$. Summing over $O(\log x)$ dyadic pairs $(D, R')$ completes the proof of `Theorem 2.0` (`Theorem 1.4-Goldbach`). $\blacksquare$

---

## Section 3 — Proof of `Corollary 1.5-Goldbach` ($\theta_{\mathrm{Gold}} = \frac{249}{448}$) via Simple Harman's Sieve & Well-Factorable Packing

We now deduce the well-factorable Goldbach distribution level $\theta_{\mathrm{Gold}} = \frac{249}{448}$ for primes in progressions weighted by Iwaniec's upper or lower linear sieve weights, using **exclusively `ABL Theorem 6`** (*Adv. Math.* **393**) for **both** the lower and upper Type-II ranges.

### Proposition 3.1 (Uniform Moving-$a$ Simple Harman's Sieve, Adapting `2611.29075v1 Proposition 7.1`)

Let $A > 0$, $B > 0$, $B_0 \ge 0$, $k \ge 2$, $\varepsilon \in (0, 10^{-3})$, and $\delta \in (0, \min(\frac{1}{100}, \frac{\varepsilon}{20}))$. Let $x$ be sufficiently large, $Q_1, \dots, Q_k \ge 1$ with $Q_1 \cdots Q_k \le x^{3/5}$, and let $\lambda_1, \dots, \lambda_k$ be complex sequences with $|\lambda_i(q)| \le \tau(q)^{B_0}$. Fix $a \in \mathbb{Z}$ with $0 < |a| \le x(\log x)^B$, and define
$$S_n(q; a) := \mathbf{1}_{n \equiv a \pmod q} - \frac{\mathbf{1}_{(n, q) = 1}}{\varphi(q)}, \qquad S_d(z; q, a) := \sum_{\substack{n \sim x/d \\ P^-(n) \ge z}} S_{d n}(q; a).$$
Suppose that for every pair $(M_1, N_1)$ with $M_1 N_1 \asymp x$ and $x^{1/3 - \delta} \le N_1 \le x^{1/2 + \varepsilon/300}$, every pair of complex sequences $(\alpha_n, \beta_m)$ with $|\alpha_n|, |\beta_m| \le \tau(\cdot)^{B_1}$ (for $B_1 = B_1(B_0, \delta)$) where $\alpha_n$ is supported on $P^-(n) \ge z_0$ and satisfies `(SW)`, and every $A' > 0$, we have
$$\sum_{\substack{q_1 \sim Q_1,\, \dots,\, q_k \sim Q_k \\ (q_1 \cdots q_k, a) = 1}} \lambda_1(q_1) \cdots \lambda_k(q_k)\, \Delta_{\alpha, \beta}(q_1 \cdots q_k; a) \ll_{A', B, B_1, \varepsilon, \delta} \frac{x}{(\log x)^{A'}}. \tag{3.1}$$
Then uniformly over $0 < |a| \le x(\log x)^B$,
$$\sum_{\substack{q_1 \sim Q_1,\, \dots,\, q_k \sim Q_k \\ (q_1 \cdots q_k, a) = 1}} \lambda_1(q_1) \cdots \lambda_k(q_k) \sum_{p \sim x} S_p(q_1 \cdots q_k; a) \ll_{A, B, B_0, \varepsilon, \delta} \frac{x}{(\log x)^A}.$$

#### Proof of Proposition 3.1

Since every composite integer in $(x, 2x]$ has a prime factor $\le \sqrt{2x} < 2 x^{1/2}$, we have $\sum_{p \sim x} S_p = S_1(2 x^{1/2})$ identically for $x \ge 4$. Iterating Buchstab's identity down to $x^{\delta/4}$ with halting cutoff $2 x^{1/3 - \delta}$ (`2611.29075v1` lines 947–950; purely algebraic, independent of $a$) expresses $S_1(2 x^{1/2})$ as a signed sum of $O_\delta(1)$ terms ($0 \le j \le \lfloor 4/(3\delta)\rfloor$) of two shapes:
$$\Sigma_{\mathrm{A}, j} := \sum_{\substack{x^{\delta/4} \le p_j < \dots < p_1 < 2 x^{1/2} \\ p_1 \cdots p_j < 2 x^{1/3 - \delta}}} S_{p_1 \cdots p_j}(x^{\delta/4}), \qquad \Sigma_{\mathrm{B}, j} := \sum_{\substack{x^{\delta/4} \le p_{j+1} < \dots < p_1 < 2 x^{1/2} \\ p_1 \cdots p_j < 2 x^{1/3 - \delta} \le p_1 \cdots p_{j+1}}} S_{p_1 \cdots p_{j+1}}(p_{j+1}).$$

1. **Handling $\Sigma_{\mathrm{B}, j}$ with explicit symmetric swap $m \leftrightarrow n$ so `(T1)` always holds:**  
   In $\Sigma_{\mathrm{B}, j}$, each term satisfies $2 x^{1/3 - \delta} \le p_1 \cdots p_{j+1} < 4 x^{2/3 - 2\delta}$ (for $j = 0$, $2 x^{1/3 - \delta} \le p_1 < 2 x^{1/2}$; for $j \ge 1$, $p_1 \cdots p_{j+1} < (p_1 \cdots p_j) p_j \le (p_1 \cdots p_j)^2 < 4 x^{2/3 - 2\delta}$). Place $(p_1, \dots, p_{j+1}, d)$ (where $p_1 \cdots p_{j+1} d \sim x$, $P^-(d) \ge p_{j+1}$) into $O((\log x)^{j+2})$ dyadic boxes $p_i \sim P_i$, $d \sim D'$. Applying `[JM1, Lemma 8.11]` / `Lichtman3 Lemma 4.2` (established uniformly for $0 < |a| \le x^2$ in `T1` §2.4f item 3 via `Lemma 2.4e` plus the $w = a$ single-point bound $Q_1 \cdots Q_k \tau(|a|)^{O(1)} \ll x^{3/5 + o(1)}$) partitions each variable into short intervals $\mathcal{I}_i$ of length $\le P_i (\log x)^{-C}$ (replacing $P^-(d) \ge p_{j+1}$ by $P^-(d) \ge \inf \mathcal{I}_{j+1}$ at cost $O(x(\log x)^{-C})$ handled by the same boundary bound). Put $U := P_1 \cdots P_{j+1} \in [x^{1/3 - \delta}, 4 x^{2/3 - 2\delta}]$ and $V := D' \asymp x / U$:
   - *Subcase $U \le x^{1/2 + \varepsilon/300}$:* Set $n := p_1 \cdots p_{j+1} \sim N_1 = U \in [x^{1/3 - \delta}, x^{1/2 + \varepsilon/300}]$ and $m := d \sim M_1 = V$. Then $P^-(n) \ge x^{\delta/4} > z_0$, and $\alpha_n = \sum_{p_1 \cdots p_{j+1} = n,\, p_i \in \mathcal{I}_i} 1$ satisfies `(SW)` by the Siegel–Walfisz theorem on each short prime interval $\mathcal{I}_i$.
   - *Subcase $U > x^{1/2 + \varepsilon/300}$ (symmetric swap $m \leftrightarrow n$):* Then $V \asymp x / U \in [\frac{1}{4} x^{1/3 + 2\delta}, x^{1/2 - \varepsilon/300}] \subset [x^{1/3 - \delta}, x^{1/2 + \varepsilon/300}]$. Swap roles: set $n := d \sim N_1 = V$ and $m := p_1 \cdots p_{j+1} \sim M_1 = U$. Because $P^-(d) \ge x^{\delta/4}$ and $d \le 2 V \le 2 x^{1/2}$, every $d$ has $\Omega(d) \le \lfloor 2/\delta \rfloor = O_\delta(1)$ prime factors; splitting $d$ into $O_\delta(1)$ prime-factorization types $d = q_1 \cdots q_\ell$ (discarding non-squarefree $d$ at cost $O(x^{1 - \delta/4})$) and separating the ordering by `[JM1, Lemma 8.11]` expresses $\alpha_n = \mathbf{1}_{n \in \mathcal{I}_d,\, P^-(n) \ge \inf \mathcal{I}_{j+1}}$ as a sum of prime-interval convolutions satisfying `(SW)` with $P^-(n) \ge x^{\delta/4} > z_0$.  
   In both subcases, `(3.1)` bounds the sum by $O_{A'}(x(\log x)^{-A'})$, ensuring `(T1)` $N_1 \le x^{1/2 + \varepsilon/200}$ is never violated.

2. **Handling $\Sigma_{\mathrm{A}, j}$ via `[JM1, Lemma 10.2]` and `[JM1, Lemma 10.3]`:**  
   Apply the purely combinatorial identity `[JM1, Lemma 10.2]` (`z_1 = x^{\delta/4}`, `z_2 = z_0`, `y = 2 x^{1/3 - \delta}`) to rewrite $\Sigma_{\mathrm{A}, j}$ into two sums (`2611.29075v1` lines 963–968):
   - *Term A2:* $\sum_{p_1 \cdots p_j < 2 x^{1/3 - \delta}} \sum_{z_0 \le p < x^{\delta/4}} \sum_{d < 2 x^{1/3 - \delta} \le d p,\, P^-(d) > p} \beta_d \sum_{p_1 \cdots p_j p d m \sim x,\, P^-(m) \ge p} S_{p_1 \cdots p_j p d m}$, with $|\beta_d| \le 1$. Here $2 x^{1/3 - \delta} \le d p < 2 x^{1/3 - 3\delta/4} < x^{1/2}$. Separating cross-conditions via `[JM1, Lemma 8.11]` and setting $n := d p \sim N_1 \in [x^{1/3 - \delta}, x^{1/2}]$: since $p \in [z_0, x^{\delta/4})$ is a prime with $\log p \ge \frac{\log x}{(\log\log x)^3}$, for any modulus $k \le (\log x)^{A''}$ we have $k \le (\log p)^{2 A''}$, so the classical Siegel–Walfisz theorem on $p$ (holding $d$ fixed) proves `(SW)` for $\alpha_n$ (while for $k > (\log x)^{A''}$ the trivial bound $\frac{N_1}{k} + 1 \ll N_1 (\log x)^{-A''}$ holds since $N_1 \ge x^{1/3 - \delta}$). Applying `(3.1)` bounds Term A2 by $O(x(\log x)^{-A})$.
   - *Term A1:* $\sum_{p_1 \cdots p_j < 2 x^{1/3 - \delta}} \sum_{d < 2 x^{1/3 - \delta}} \alpha_d \sum_{p_1 \cdots p_j d m \sim x,\, P^-(m) \ge z_0} S_{p_1 \cdots p_j d m}$, with $|\alpha_d| \le 1$, $P^-(d) \ge z_0$. Split according to $p_1 \cdots p_j d \gtrless 2 x^{1/3 - \delta}$:
     - When $2 x^{1/3 - \delta} \le p_1 \cdots p_j d < 4 x^{2/3 - 2\delta}$: separate cross-conditions via `[JM1, Lemma 8.11]`. If $p_1 \cdots p_j d \le x^{1/2 + \varepsilon/300}$, set $n := p_1 \cdots p_j d$ (necessarily $j \ge 1$ since $d < 2 x^{1/3 - \delta}$, so $p_1 \ge x^{\delta/4}$ provides `(SW)`); if $p_1 \cdots p_j d > x^{1/2 + \varepsilon/300}$, swap to $n := m \sim N_1 \in [\frac{1}{4} x^{1/3 + 2\delta}, x^{1/2 - \varepsilon/300}]$, where $\mathbf{1}_{m \in \mathcal{I}_m,\, P^-(m) \ge z_0}$ satisfies `(SW)` by the Fundamental Lemma of the sieve (`Opera de Cribro Theorem 6.12`, since $\frac{\log(N_1 / (k (\log x)^C))}{\log z_0} \gg (\log\log x)^3$ for $k \le (\log x)^{A''}$). In both cases `(3.1)` applies.
     - When $\ell := p_1 \cdots p_j d < 2 x^{1/3 - \delta}$: writing $c_\ell := \sum_{\ell = p_1 \cdots p_j d} \alpha_d$ (`|c_\ell| \le \tau(\ell)^{O_\delta(1)}`), terms with $(\ell, q) > 1$ vanish identically since $(q, a) = 1$, and for $(\ell, q) = 1$ the congruence $\ell m \equiv a \pmod q \iff m \equiv a \overline{\ell} \pmod q$ depends only on $a \overline{\ell} \bmod q$. Applying `[JM1, Lemma 10.3]` / `Lichtman3 Lemma 3.4` uniformly in $(a \overline{\ell}, q) = 1$ and summing over $q = q_1 \cdots q_k \le x^{3/5}$ and $\ell < 2 x^{1/3 - \delta}$ yields
       $$\ll x (\log x)^{O(1) - \log\log x} + x^{3/5 + 1/3 - \delta} y_0 (\log x)^{O(1)} \ll_A \frac{x}{(\log x)^A},$$
       since $\frac{3}{5} + \frac{1}{3} = \frac{14}{15} < 1$. This completes the proof of `Proposition 3.1`. $\blacksquare$

---

### Lemma 3.2 (Self-Contained `ABL (S = 1)` + `Theorem 1.4-Goldbach` Bilinear Covering Across $[\frac{1}{3} - \delta, \frac{1}{2} + \frac{\varepsilon}{300}]$)

Let $\vartheta_{\mathrm{KS}} = 2\theta_{\mathrm{ABL}} \le \frac{7}{32}$, $\theta_{\mathrm{Gold}} := \frac{4 - \vartheta_{\mathrm{KS}}/2}{7} = \frac{249}{448}$, and $\nu_* := 1 - \theta_{\mathrm{Gold}} = \frac{199}{448}$. Let $\varepsilon \in (0, 10^{-4})$, $\delta \in (0, \frac{\varepsilon}{20})$, $A > 0$, $B > 0$, $B_0 \ge 0$, and $0 < |a| \le x(\log x)^B$.

1. **(`ABL S = 1` Bilinear Dispersion Estimate — Peer-Reviewed Basis):** Let $M, N, Q, R \ge 1$ satisfy $M N \asymp x$ and
   $$Q x^{\varepsilon} \le N, \qquad N^2 R \le x^{1 - 8\varepsilon}, \qquad |a|^{\vartheta_{\mathrm{KS}}} \left(1 + \frac{|a|}{x}\right) N Q R^5 \le x^{2 - 15\varepsilon}, \qquad N^2 Q R^4 \le x^{2 - 15\varepsilon}. \tag{3.2}$$
   Let $\alpha_n, \beta_m, \lambda_q, \nu_r$ be divisor-bounded as in `Theorem 2.0`, with $\alpha_n$ supported on $P^-(n) \ge z_0$ and satisfying `(SW)`. Then uniformly over $0 < |a| \le x(\log x)^B$ (and $0 < |a| \le x^{1 + \varepsilon/20}$),
   $$\sum_{q \sim Q} \sum_{\substack{r \sim R \\ (q r, a) = 1}} \lambda_q \nu_r \, \Delta(q r; a) \ll_{\varepsilon, A, B, B_0} \frac{x}{(\log x)^A}.$$
2. **(Exact `Fraction` Bilinear Covering up to $\theta_{\mathrm{Gold}} = \frac{249}{448}$):** Suppose $N_1 = x^\nu$ with $\nu \in [\frac{1}{3} - \delta, \frac{1}{2} + \frac{\varepsilon}{300}]$, and suppose $Q_1 \le x^{\nu - 2\varepsilon}$ and $Q_2 \le x^{\theta_{\mathrm{Gold}} - \nu - 9\varepsilon}$ (`Q_1 Q_2 \le x^{\frac{249}{448} - 11\varepsilon}`). Then:
   - For $\nu \in [\frac{1}{3} - \delta, \frac{199}{448} + 2\varepsilon]$, Part 1 (`ABL S = 1`, internal parameter $\varepsilon_{\mathrm{L}} = \frac{\varepsilon}{2}$) holds with exact `Fraction` caps and slacks:
     - diagonal: $2\nu + (\theta_{\mathrm{Gold}} - \nu - 9\varepsilon) \le \frac{199}{448} + \frac{249}{448} - 7\varepsilon = 1 - 7\varepsilon < 1 - 8\varepsilon_{\mathrm{L}}$;
     - regular spectrum (`L`-cap $\frac{89}{160} > \frac{249}{448}$, excess $\frac{89}{160} - \frac{249}{448} = \frac{1}{2240}$): at worst $\nu = \frac{1}{3} - \delta$,
       $$\frac{7}{32} + \nu + (\nu - 2\varepsilon) + 5(\theta_{\mathrm{Gold}} - \nu - 9\varepsilon) = \frac{7}{32} + 5\cdot\frac{249}{448} - 3\nu - 47\varepsilon \le 2 - \frac{1}{448} + 3\delta - 47\varepsilon < 2 - 15\varepsilon_{\mathrm{L}};$$
     - `ABL` exceptional spectrum (cap $\frac{7}{12} > \frac{249}{448}$, strict slack $\frac{37}{336} > 0$): at worst $\nu = \frac{1}{3} - \delta$,
       $$2\nu + (\nu - 2\varepsilon) + 4(\theta_{\mathrm{Gold}} - \nu - 9\varepsilon) = 4\cdot\frac{249}{448} - \nu - 38\varepsilon \le 2 - \frac{37}{336} + \delta - 38\varepsilon < 2 - 15\varepsilon_{\mathrm{L}}.$$
   - For $\nu \in [\frac{199}{448} + 2\varepsilon, \frac{1}{2} + \frac{\varepsilon}{300}]$, `Theorem 2.0` (`Theorem 1.4-Goldbach`, internal parameter $\varepsilon' = \varepsilon$) holds with exact `Fraction` slacks:
     - `(T1)`: $Q_1 x^\varepsilon \le x^{\nu - \varepsilon} < N_1 \le x^{1/2 + \varepsilon/300} < x^{1/2 + \varepsilon/200}$;
     - `(T2-Gold)` (exact at $\nu = \frac{199}{448}$, $\theta_{\mathrm{Gold}} = \frac{249}{448}$):
       $$\frac{1}{2}\nu + \frac{1}{2}(\nu - 2\varepsilon) + 4(\theta_{\mathrm{Gold}} - \nu - 9\varepsilon) = 4\cdot\frac{249}{448} - 3\nu - 37\varepsilon \le 4\cdot\frac{249}{448} - 3\left(\frac{199}{448} + 2\varepsilon\right) - 37\varepsilon = \frac{57}{64} - 43\varepsilon < \frac{57}{64} - \varepsilon;$$
     - `(T3-ABL)` (strict slack $\frac{49}{896} = \frac{7}{128} > 0$):
       $$\nu + \frac{1}{2}(\nu - 2\varepsilon) + \frac{5}{2}(\theta_{\mathrm{Gold}} - \nu - 9\varepsilon) = \frac{5}{2}\cdot\frac{249}{448} - \nu - \frac{47}{2}\varepsilon \le \frac{1245}{896} - \frac{199}{448} - \frac{51}{2}\varepsilon = 1 - \frac{49}{896} - \frac{51}{2}\varepsilon < 1 - \varepsilon.$$

#### Proof of Lemma 3.2

Part 2 is a direct exact-rational verification from the displays above (using $\delta < \frac{\varepsilon}{20} < 10^{-5}$). We give the self-contained proof of Part 1 using `T1` §2.4 + **`ABL Theorem 6`** (`q_0 = 1`), completely bypassing `Lichtman3` Sections 9–10.

1. Follow `T1 Proposition 2.4c` (`Proposition 5.2` of `arXiv:2309.08522v1` specialized to $Q_1 = Q$, $Q_2 = R$, **$Q_3 = 1$**): truncate sequences to $1$-bounded, discard $\operatorname{sm}(r; z_0) \ge y_0$ via `JM1 Lemma 13.10`, and apply `T1 Proposition 2.4d` (note $N^2 \le N^2 R \le x^{1 - 8\varepsilon}$ and $Q R \le x^{5/8}$ since $(Q^2 R)^3 (Q^2 R^5) = (Q R)^8 < x^{5 - 46\varepsilon}$), `Lichtman3 Lemma 4.7` ($\mathcal{E}_1$), and `T1 Lemma 2.4a` (5-variable Hardy–Krause Bezout removal). This reduces Part 1 to bounding the sum $\mathcal{W}_\sigma(a)$ of `T1 Lemma 2.4b` (`Lichtman3 Lemma 5.1`, `primesAPGold2.tex` lines 936–1053) with `Lemma 5.1`'s parameters set to **$(Q_{51}, R_{51}, S_{51}) = (Q, 1, R')$** (`R' \le R`; recall that `Proposition 5.2`'s $(Q_1, Q_2, Q_3)$ maps to `Lemma 5.1`'s $(Q, S, R)$, so $Q_3 = 1 \iff R_{51} = 1$ and $S_{51} = R'$!).
2. Repeating `T1 Lemma 2.4b` (`Lichtman3 Lemma 5.1` lines 960–1052) verbatim reduces $\mathcal{W}_\sigma(a) \ll N^2/(Q x^{\varepsilon_{\mathrm{L}}})$ to showing $\mathcal{W}_{k = 0} + \mathcal{W}_{k \neq 0} \ll N^2 (R')^3 x^{-6\varepsilon_{\mathrm{L}}}$. The diagonal $\mathcal{W}_{k = 0} \ll x^{o(1)} N^4 (R')^4 / x$ is admissible by $N^2 R' < x^{1 - 7\varepsilon_{\mathrm{L}}}$.
3. For $\mathcal{W}_{k \neq 0}$, the exponential sum in `primesAPGold2.tex` line 1047 has the exact shape of `ABL Theorem 6` with **$\mathsf{q}_0 = 1$** and
   $$(\mathsf{C}, \mathsf{D}, \mathsf{N}, \mathsf{R}, \mathsf{S}) = \big(C, B, Y, Z, 1\big) := \left(N R',\; N,\; \frac{N (R')^3}{M},\; (R')^2,\; 1\right), \qquad a_{\mathrm{ABL}} = |a|.$$
   By $N^2 R' < x^{1 - 7\varepsilon_{\mathrm{L}}}$, we have $M > N R' x^{7\varepsilon_{\mathrm{L}}}$, hence $Z = (R')^2 > \frac{N (R')^3}{M} = Y$, $B Z = N (R')^2 \ge N R' = C$, and $B^2 = N^2 < x$ (so $B^2 Y < x Y$). Moreover, the elementary divisor-counting proof in `primesAPGold2.tex` lines 1078–1130 (using only $H \ll x^{o(1)} Q (R')^2/M < R'$) proves $\|\widetilde{\mathbf{b}}(n'')\|_2^2 \ll x^{o(1)} (H R')^2 \frac{F}{n''}$ for all $n'' \mid |a|^\infty$ ($F \ll N/Q$).
4. Plugging $(C, B, Y, Z, 1)$ and $\mathsf{q}_0 = 1$ directly into **`ABL Theorem 6`** (`Section 1.1`, with $2\theta_{\mathrm{ABL}} = \vartheta_{\mathrm{KS}} \le \frac{7}{32}$):
   $$K(|a|, C, B, Y, Z, 1)^2 = |a|^{\vartheta_{\mathrm{KS}}} \sum_{\substack{n'' \mid |a|^\infty \\ n'' \le 2 Y}} (n'')^{\vartheta_{\mathrm{KS}}} \left(C\left(Z + \frac{Y}{n''}\right)(C + Z B) + |a| Y Z\right)\|\widetilde{\mathbf{b}}(n'')\|_2^2 + \left(C^2 B \sqrt{Z(Z + Y)} + B^2 Y Z\right)\|\mathbf{b}\|_2^2.$$
   Using $Z > Y$, $B Z \ge C$, $C B Z = (N R')(N)((R')^2) = N^2 (R')^3 \asymp x Y$, $B^2 Y < x Y$, $C^2 B \sqrt{Z(Z + Y)} \ll C^2 B Z = (C^2 B) \cdot Z$ with $C^2 B = N^3 (R')^2$, and $\sum_{n'' \mid |a|^\infty} (n'')^{\vartheta_{\mathrm{KS}} - 1} = x^{o(1)}$ gives
   $$K^2 \ll x^{o(1)} \left[ |a|^{\vartheta_{\mathrm{KS}}}\left(1 + \frac{|a|}{x}\right) x Y + C^2 B \right] Z (H R')^2 F.$$
5. Comparing against the squared target $\big(\frac{N^2 (R')^3}{x^{7\varepsilon_{\mathrm{L}}} H R'}\big)^2 / (Z F) \asymp \frac{N x^{2 - 14\varepsilon_{\mathrm{L}}}}{Q (R')^2}$ (where $Z = (R')^2$, $F = N/Q$, $H = x^{o(1)} Q (R')^2 / M$) requires exactly
   $$|a|^{\vartheta_{\mathrm{KS}}}\left(1 + \frac{|a|}{x}\right) N^2 (R')^3 < \frac{N x^{2 - 14\varepsilon_{\mathrm{L}}}}{Q (R')^2} \iff |a|^{\vartheta_{\mathrm{KS}}}\left(1 + \frac{|a|}{x}\right) N Q (R')^5 < x^{2 - 14\varepsilon_{\mathrm{L}}},$$
   $$N^3 (R')^2 < \frac{N x^{2 - 14\varepsilon_{\mathrm{L}}}}{Q (R')^2} \iff N^2 Q (R')^4 < x^{2 - 14\varepsilon_{\mathrm{L}}},$$
   which are precisely the last two inequalities of `(3.2)`! This proves Part 1 solely from `ABL Theorem 6`. $\blacksquare$

---

### Theorem 3.3 (`Corollary 1.5-Goldbach`: Unconditional Well-Factorable Level $\frac{249}{448}$ on $q = p c$ and $q = p_1 p_2 c$)

Let $\theta_{\mathrm{Gold}} := \frac{249}{448}$, let $\varepsilon \in (0, 10^{-4})$, $\eta_0 \in (4\varepsilon, \frac{1}{100})$, $A > 0$, $B > 0$, and let $N$ be a sufficiently large integer and $a \in \mathbb{Z}$ satisfy $0 < |a| \le N (\log N)^B$ (in particular $a = N$ for Goldbach). Let $\widetilde{\lambda}^\pm_{\widetilde{D}, N^\kappa}(c)$ denote Iwaniec's upper or lower linear sieve weights from `T1 Lemma 2.1b` (with $\delta_0 := \varepsilon$, $\eta_1 := \delta_0^2$, $\tau_0 := \eta_1^9 = \delta_0^{18}$).

1. **(Single outer prime $q = p_1 c$, $t_1 < \frac{1}{3}$):** Let $0 < \kappa < t_1 \le \frac{1}{3} - \eta_0$, let $\mathcal{I}_1 = (R_1, R_1^{1+\tau_0}]$ be a geometric prime slab with $R_1^* := R_1^{1+\tau_0} \in (N^{\kappa(1+\tau_0)}, N^{1/3 - \eta_0}]$, and set $\widetilde{D} := N^{\theta_{\mathrm{Gold}} - 12\varepsilon} / R_1^*$. Then uniformly over $0 < |a| \le N (\log N)^B$,
   $$\sum_{\substack{p_1 \in \mathcal{I}_1 \cap \mathbb{P} \\ (p_1, a) = 1}} \sum_{\substack{c \mid P(N^\kappa) \\ (c, a) = 1}} \widetilde{\lambda}^\pm_{\widetilde{D}, N^\kappa}(c) \left(\pi(N; p_1 c, a) - \frac{\pi(N)}{\varphi(p_1 c)}\right) \ll_{A, B, \varepsilon, \eta_0} \frac{N}{(\log N)^A}.$$
2. **(Two outer primes $q = p_1 p_2 c$, $t_1 < \frac{1}{3}$ and $t_1 + 2 t_2 < \frac{249}{448}$):** Let $0 < \kappa < t_2 \le t_1 \le \frac{1}{3} - \eta_0$ satisfy $t_1 + 2 t_2 \le \frac{249}{448} - 20\varepsilon$, let $\mathcal{I}_1 = (R_1, R_1^{1+\tau_0}]$, $\mathcal{I}_2 = (R_2, R_2^{1+\tau_0}]$ be geometric prime slabs with $R_2^* \le R_1^* \le N^{1/3 - \eta_0}$, $R_2^* > N^{\kappa(1+\tau_0)}$, and $R_1^* (R_2^*)^2 \le N^{\frac{249}{448} - 18\varepsilon}$, and set $\widetilde{D} := N^{\theta_{\mathrm{Gold}} - 12\varepsilon} / (R_1^* R_2^*)$. Then uniformly over $0 < |a| \le N (\log N)^B$,
   $$\sum_{\substack{p_1 \in \mathcal{I}_1 \cap \mathbb{P},\; p_2 \in \mathcal{I}_2 \cap \mathbb{P} \\ p_2 < p_1,\; (p_1 p_2, a) = 1}} \sum_{\substack{c \mid P(N^\kappa) \\ (c, a) = 1}} \widetilde{\lambda}^\pm_{\widetilde{D}, N^\kappa}(c) \left(\pi(N; p_1 p_2 c, a) - \frac{\pi(N)}{\varphi(p_1 p_2 c)}\right) \ll_{A, B, \varepsilon, \eta_0} \frac{N}{(\log N)^A}.$$

*(Moreover, integrating over $p_1$ or $(p_1, p_2)$ across continuous ranges $[N^{\kappa}, N^{1/3 - \eta_0}]$ at exact sifting limit $z = N^\kappa$ uses the exact collar handling of `T1 Proposition 2.3` Step 1 — dropping the $O(\tau_0)$-wide collar $[N^\kappa, N^{\kappa(1+\tau_0)}]$ in lower-bound sums and bounding it via $S(\mathcal{A}_p; \mathcal{P}(N), N^{\kappa/2})$ at Bombieri–Vinogradov level $\frac{1}{2}$ in upper-bound sums — perturbing main-term integrals by $O(\tau_0 + \varepsilon)$.)*

#### Proof of Theorem 3.3

**Step 1 (Dyadic restriction of $p \le N$ so $0 < |a| \le x(\log x)^{B'}$).**  
Split $p \le N$ into $p \le N(\log N)^{-2A - 10}$ plus $O(\log\log N)$ dyadic intervals $p \sim x$ with $x \in [N(\log N)^{-2A - 10}, N]$. On the bottom tail $p \le N(\log N)^{-2A - 10}$, taking absolute values (using $|\widetilde{\lambda}^\pm(c)| \le \exp(\eta_1^{-3}) = O_\varepsilon(1)$ and $\sum_{q \le N^{5/8}} \mathbf{1}_{q \mid (p - a)} \le \tau(|p - a|)$ for $p \neq a$, plus $\ll N^{5/8}$ at $p = a$) gives $\ll N(\log N)^{-A}$ via `Lemma 2.4e`. On each surviving dyadic interval $p \sim x$, we have $0 < |a| \le N(\log N)^B \le x (\log x)^{B + 2A + 12}$ and $x \le N \le x^{1 + \varepsilon^3}$ for large $N$.

**Step 2 (Box decomposition of $\widetilde{\lambda}^\pm_{\widetilde{D}, N^\kappa}(c)$ via `T1 Lemma 2.1b`).**  
By `T1 Lemma 2.1b`, $\widetilde{\lambda}^\pm_{\widetilde{D}, N^\kappa}(c) = \sum_{0 \le r \le \eta_1^{-2}} \sum_{\mathbf{D} \in \mathbf{D}_r^\pm(\widetilde{D})} \frac{(-1)^r}{\gamma(\mathbf{D})} (\lambda_{\mathbf{D}} * \lambda^{(r)})(c)$, where $\sum_r |\mathbf{D}_r^\pm(\widetilde{D})| \le \exp(\eta_1^{-3}) = O_\varepsilon(1)$, every $\mathbf{D} = (D_1, \dots, D_r)$ satisfies $\mathbf{D} \in \mathbf{D}_r^{\mathrm{well}}(\widetilde{D})$, and $\lambda^{(r)}$ is supported on $b_0 \mid P(u_0)$ with $b_0 \le \widetilde{D}^{\eta_1} < x^{\varepsilon^2}$. Because $R_1^* > N^{\kappa(1+\tau_0)} > N^\kappa$ (and $R_2^* > N^{\kappa(1+\tau_0)}$ in Part 2), every outer prime is strictly larger than every prime dividing $c \mid P(N^\kappa)$, so $\gcd(p_1, c) = 1$ (resp. $\gcd(p_1 p_2, c) = 1$) holds identically! On diagonal slabs $R_1 = R_2$ in Part 2, discard $p_1 = p_2 > N^\kappa$ (`O(N^{1-\kappa})`) and write $\sum_{p_2 < p_1} = \frac{1}{2}\sum_{p_1 \neq p_2}$. Non-squarefree moduli in $\psi_{D_1}^{(N^\kappa)} * \dots * \psi_{D_r}^{(N^\kappa)} * \lambda^{(r)}$ are divisible by $p^2$ with $p > u_0 = \widetilde{D}^{\eta_1^2}$ and contribute $O_{A, \varepsilon}(x(\log x)^{-A})$ identically to `T1 Proposition 2.3` Step 2.

Fix one box $\mathbf{D} = (D_1, \dots, D_r) \in \mathbf{D}_r^{\mathrm{well}}(\widetilde{D})$ with deterministic upper endpoints $F_i^* := \min(D_i^{1+\tau_0}, N^\kappa)$ ($F_1^* \ge \dots \ge F_r^*$, satisfying $F_1^* \cdots F_{m-1}^* (F_m^*)^2 < \widetilde{D}^{1+\tau_0}$ for all $1 \le m \le r$). By `Proposition 3.1` (with $\delta := \min(\frac{\eta_0}{4}, \frac{\varepsilon}{20})$ and $k = r + 2$ or $r + 3$, noting total modulus $\le N^{\frac{249}{448} - 10\varepsilon} < x^{3/5}$), it suffices to verify `(3.1)` for **every** Type-II scale $N_1 = x^\nu$ with $\nu \in [\frac{1}{3} - \delta, \frac{1}{2} + \frac{\varepsilon}{300}]$.

**Step 3 (Deterministic 2-way well-factorable greedy split for every $\nu \in [\frac{1}{3} - \delta, \frac{1}{2} + \frac{\varepsilon}{300}]$).**  
Fix $\nu \in [\frac{1}{3} - \delta, \frac{1}{2} + \frac{\varepsilon}{300}]$ and put $\widetilde{D}_0 := \widetilde{D}^{1 + \tau_0}$ (so $\widetilde{D}_0 \le x^{\theta_{\mathrm{Gold}} - 11.5\varepsilon}/R_1^*$ in Part 1 and $\le x^{\theta_{\mathrm{Gold}} - 11.5\varepsilon}/(R_1^* R_2^*)$ in Part 2).

- **In Part 1 (single outer prime $p_1 \in \mathcal{I}_1$):** Set capacities
  $$B_1 := \frac{x^{\nu - 2\varepsilon}}{R_1^*}, \qquad B_2 := \frac{\widetilde{D}_0}{B_1} \le x^{\theta_{\mathrm{Gold}} - \nu - 9.5\varepsilon}.$$
  Since $t_1 \le \frac{1}{3} - \eta_0$ and $\delta \le \frac{\eta_0}{4}$, $\nu - 2\varepsilon - t_1(1+\tau_0)(1+\varepsilon^3) > \frac{\eta_0}{2} > 0$, so $B_1 > 1$; and since $\theta_{\mathrm{Gold}} - \nu - 11.5\varepsilon \ge \frac{25}{448} - 12\varepsilon > 0$, we have $B_2 > 1$ (if $\widetilde{D}_0 \le B_1$, simply set $I_1 = \{1, \dots, r\}, I_2 = \emptyset$). Because $F_1^* \cdots F_{m-1}^* (F_m^*)^2 < \widetilde{D}_0 = B_1 B_2$ for all $1 \le m \le r$, deterministic 2-way greedy induction (`Opera de Cribro Lemma 12.16`: if at step $m$ both $c_1 F_m^* > B_1$ and $c_2 F_m^* > B_2$, then $c_1 c_2 (F_m^*)^2 > B_1 B_2 = \widetilde{D}_0$, contradiction!) yields a deterministic partition $\{1, \dots, r\} = I_1 \sqcup I_2$ with $C_1^* := \prod_{i \in I_1} F_i^* \le B_1$ and $C_2^* := \prod_{i \in I_2} F_i^* \le B_2$. Grouping $q_1$ from $p_1$ and $I_1$, and $q_2$ from $I_2$ and $b_0 \le \widetilde{D}^{\eta_1} < x^{\varepsilon^2}$, gives $1$-bounded sequences $\gamma_1(q_1), \gamma_2(q_2)$ supported on
  $$q_1 \le R_1^* C_1^* \le x^{\nu - 2\varepsilon}, \qquad q_2 \le C_2^* \widetilde{D}^{\eta_1} \le x^{\theta_{\mathrm{Gold}} - \nu - 9.5\varepsilon + \varepsilon^2} \le x^{\theta_{\mathrm{Gold}} - \nu - 9\varepsilon}.$$
- **In Part 2 (two outer primes $p_2 \in \mathcal{I}_2$, $p_1 \in \mathcal{I}_1$):**
  - *Subcase 2A ($R_1^* R_2^* \le x^{\nu - 2\varepsilon}$):* Place **both** $p_1$ and $p_2$ into $q_1$, and set $B_1 := \frac{x^{\nu - 2\varepsilon}}{R_1^* R_2^*} \ge 1$, $B_2 := \frac{\widetilde{D}_0}{B_1} \le x^{\theta_{\mathrm{Gold}} - \nu - 9.5\varepsilon}$. Deterministic 2-way greedy induction on $(F_1^*, \dots, F_r^*)$ gives $q_1 \le R_1^* R_2^* C_1^* \le x^{\nu - 2\varepsilon}$ and $q_2 \le C_2^* \widetilde{D}^{\eta_1} \le x^{\theta_{\mathrm{Gold}} - \nu - 9\varepsilon}$.
  - *Subcase 2B ($R_1^* R_2^* > x^{\nu - 2\varepsilon}$):* Place **$p_1$ into $q_1$** and **$p_2$ into $q_2$**, and set
    $$B_1 := \frac{x^{\nu - 2\varepsilon}}{R_1^*}, \qquad B_2 := \frac{\widetilde{D}_0}{B_1} \le \frac{x^{\theta_{\mathrm{Gold}} - \nu - 9.5\varepsilon}}{R_2^*}.$$
    Again $B_1 > x^{\eta_0/2} > 1$ because $R_1^* \le N^{1/3 - \eta_0}$. Moreover, since $R_1^* R_2^* > x^{\nu - 2\varepsilon}$ and $R_1^* (R_2^*)^2 \le N^{\frac{249}{448} - 18\varepsilon} \le x^{\theta_{\mathrm{Gold}} - 17\varepsilon}$, we have
    $$x^{\nu - 2\varepsilon} R_2^* < R_1^* (R_2^*)^2 \le x^{\theta_{\mathrm{Gold}} - 17\varepsilon} \implies \frac{x^{\theta_{\mathrm{Gold}} - \nu - 9.5\varepsilon}}{R_2^*} > x^{5.5\varepsilon} > 1.$$
    (If $\widetilde{D}_0 \le B_1$, set $I_1 = \{1, \dots, r\}, I_2 = \emptyset$.) Deterministic 2-way greedy induction splits $(F_1^*, \dots, F_r^*)$ into $C_1^* \le B_1$, $C_2^* \le B_2$, giving $q_1 \le R_1^* C_1^* \le x^{\nu - 2\varepsilon}$ and $q_2 \le R_2^* C_2^* \widetilde{D}^{\eta_1} \le x^{\theta_{\mathrm{Gold}} - \nu - 9\varepsilon}$.

**Step 4 (Dyadic bilinear application of `Lemma 3.2`).**  
Splitting $q_1 \le x^{\nu - 2\varepsilon}$ and $q_2 \le x^{\theta_{\mathrm{Gold}} - \nu - 9\varepsilon}$ into $O(\log^2 x)$ dyadic boxes $q_1 \sim \widetilde{Q}_1$, $q_2 \sim \widetilde{Q}_2$, `Lemma 3.2` Part 2 covers **every** $\nu \in [\frac{1}{3} - \delta, \frac{1}{2} + \frac{\varepsilon}{300}]$ — using `ABL (S = 1)` on $[\frac{1}{3} - \delta, \frac{199}{448} + 2\varepsilon]$ and `Theorem 1.4-Goldbach` on $[\frac{199}{448} + 2\varepsilon, \frac{1}{2} + \frac{\varepsilon}{300}]$. By `Proposition 3.1`, this yields $O(x(\log x)^{-A})$ on each dyadic interval $p \sim x$, and summing over $O(\log\log N)$ dyadic intervals completes the proof of `Theorem 3.3` (`Corollary 1.5-Goldbach`). $\blacksquare$

---

## Section 4 — Repaired $D_{1,2}(N)$ and $D_{1,a}(N)$ Bounds (Pair A & Pair B) + Rule 6 Failure Audit

### 4.1 Complete 15-Term Wu (2008, `Lemma 2.2`) Setup for Pair A and Pair B

Let $\kappa_1, \kappa_2$ satisfy the hypotheses of `Wu (2008) Lemma 2.2` (§1.4): $\frac{1}{18} \le \kappa_1 < \kappa_2$, $3\kappa_1 + \kappa_2 < \frac{1}{2}$, and $3\kappa_1 - \kappa_2 < \frac{1}{6}$, and set $\sigma_0 := \frac{1}{2} - 3\kappa_1$. We consider two explicit exact-rational parameter pairs:

| Parameter Pair | $(\kappa_1, \kappa_2)$ | $3\kappa_1 + \kappa_2 < \frac{1}{2}$ | $3\kappa_1 - \kappa_2 < \frac{1}{6}$ | $\sigma_0 = \frac{1}{2} - 3\kappa_1$ | Max Buchstab arg $u_{\max}$ on $S_{11}$ | Structural Feature |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Pair A** (Runbo Li) | $(\frac{100}{1149}, \frac{50}{309})$ | $\frac{50050}{118347} \approx 0.4229$ | $\frac{11750}{118347} \approx 0.0993$ | $\frac{183}{766} \approx 0.238903$ | $\frac{400}{183} \approx 2.1858 > 2$ | Direct side-by-side repair of `2405.05727v4` |
| **Pair B** (Clean) | $(\frac{2}{25}, \frac{5}{32})$ | $\frac{317}{800} = 0.39625$ | $\frac{67}{800} = 0.08375$ | $\frac{13}{50} = 0.260000$ | $\frac{24}{13} \approx 1.8462 < 2$ | **$S_{11}, S_{12}, S_{13}$ ALL exact closed form** ($\omega(u) = 1/u$ identically!) |

Following `Wu (2008) Lemma 2.2` and `arXiv:2405.05727v4 Lemma 3.1`, splitting $\Upsilon_3 + \Upsilon_4$ at $N^{25/128}$ (and $\Upsilon_3$ further at $N^{1/4}, N^{57/224}$) and splitting $\Upsilon_6$ at $N^{25/128}$ writes unconditionally for any valid $(\kappa_1, \kappa_2)$ with $\kappa_2 < \frac{25}{128} < \sigma_0 < \frac{1}{3}$:
$$4 D_{1,2}(N) \ge 3 S_1 + S_2 - 2 S_3 - S_4 - S_5 - S_6 - S_7 + S_8 + S_9 + S_{10} - 2 S_{11} - S_{12} - S_{13} - S_{14} - S_{15} + O(N^{1 - \kappa_1}). \tag{4.1}$$

### 4.2 Clean Integral Formulas for All 15 Terms $S_1 \dots S_{15}$ (Defects `5A`, `5B`, `5C` Repaired)

Throughout, let $\varepsilon_0 := \frac{1}{500}$, $\mu_1 := \frac{25}{128}$, and $\theta_{\mathrm{Gold}} := \frac{249}{448}$. All Wu double-sieve terms are omitted (**$H \equiv 0$, $h \equiv 0$**, repairing Defect `5C`). Let $G_{\mathrm{sw}} \in \{G_1 - \Delta_{\mathrm{ex}},\; G_1\}$ denote the switched upper-sieve multiplier (`G_1` certified upper bound `6.066950`, `T1` reference `<= 6.066950`; $\Delta_{\mathrm{ex}} = \int_{25/128}^{19/96} f(\frac{57/64 - 5t/2}{t})\frac{dt}{t^2}$ certified lower bound `0.00346077`, `T1-RL` reference `>= 0.00346077`), so $\mathcal{K}_{\mathrm{sw}} := \frac{2}{e^\gamma} G_{\mathrm{sw}} \in \{\mathcal{K}_1,\; \mathcal{K}_{\mathrm{raw}}\}$ (`6.808808`, `6.812694`). Notice that on all $S_{11}..S_{15}$ and on the $S_2$ corner, the switched sets involve products of $k \ge 3$ primes (at least one prime in $[N^{\kappa_1}, N^{1/3}]$), so `T1 Proposition 3.1` and `Corollary 3.3` justify **both** $\mathcal{K}_{\mathrm{raw}} = \frac{2}{e^\gamma} G_1$ and the sharper $\mathcal{K}_1 = \frac{2}{e^\gamma}(G_1 - \Delta_{\mathrm{ex}})$ cleanly!

Recall from `T1 Lemma 2.2` and `T1 Corollary 3.3` the strictly proved uniform levels:
- At $u = \varepsilon_0 = \frac{1}{500}$ (`T1 Corollary 3.3`): $\vartheta_{(0)}(\varepsilon_0) = \frac{19101}{32000}$, $\vartheta_{(1)}(t; \varepsilon_0) = \max(\frac{19101}{32000}, \frac{1+t}{2})$, $\vartheta_{(2)}(t, u; \varepsilon_0) = \max(\frac{1+t}{2}, \boldsymbol{\vartheta}_1(t + u), w(t, u, \varepsilon_0), w(t, \varepsilon_0, u))$, and $\boldsymbol{\vartheta}_1(t, u, v)$ (`Lichtman3 Prop. 6.6` for $r = 3 \ge 3$, $t \le \mu_1$).
- For 1 outer prime $p \sim N^t$ (`t \in [\kappa_1, \frac{1}{3})`) with $c \mid P(N^{\kappa_1})$ (`T1 Lemma 2.2` + `Theorem 3.3(1)`):
  $$\vartheta_{\mathrm{1p}}(t; \kappa_1) := \max\!\big(\vartheta_{\mathrm{dir}}(t; \kappa_1),\; \theta_{\mathrm{Gold}}\big) = \begin{cases}
  \dfrac{153}{256} - \dfrac{3}{8}\kappa_1, & \kappa_1 \le t \le \dfrac{25}{128} - \dfrac{3}{4}\kappa_1, \\[5pt]
  \dfrac{1 + t}{2}, & \dfrac{25}{128} - \dfrac{3}{4}\kappa_1 < t \le \dfrac{25}{128}, \\[5pt]
  \dfrac{57}{64} - \dfrac{3}{2}t, & \dfrac{25}{128} < t \le \dfrac{25}{112}, \\[5pt]
  \dfrac{249}{448}, & \dfrac{25}{112} < t < \dfrac{1}{3},
  \end{cases} \tag{4.2}$$
  where the exact rational crossover $\frac{57}{64} - \frac{3}{2} t = \frac{249}{448}$ occurs at **$t = \frac{25}{112} \approx 0.223214$** (so `Corollary 1.5-Goldbach` strictly beats `T1 Lemma 2.2` across the entire interval $(\frac{25}{112}, \frac{1}{3})$, eliminating the level-$\frac{1}{2}$ cliff at $t = \frac{57}{224}$!).
- For 2 outer primes $p_2 \sim N^{t_2} < p_1 \sim N^{t_1}$ with $c \mid P(N^{\kappa_1})$ (`T1 Lemma 2.2` + `Theorem 3.3(2)`):
  $$\vartheta_{\mathrm{2p}}(t_2, t_1; \kappa_1) := \max\!\left(\frac{1}{2},\; \vartheta_{\mathrm{dir}}(t_1 + t_2; \kappa_1),\; \mathbf{1}_{t_1 \le \frac{107}{480},\; t_1 + 2 t_2 \le \vartheta_{\mathrm{dir}}(t_1; \kappa_1)}\, \vartheta_{\mathrm{dir}}(t_1; \kappa_1),\; \mathbf{1}_{t_1 < \frac{1}{3},\; t_1 + 2 t_2 \le \frac{249}{448}}\, \frac{249}{448}\right). \tag{4.3}$$

We now list the exact, completely clean asymptotic constant $s_i$ in $S_i \ge (s_i - o(1))\Theta(N)$ (for positive terms $S_1, S_2, S_8, S_9, S_{10}$) or $S_i \le (s_i + o(1))\Theta(N)$ (for subtracted terms $S_3..S_7, S_{11}..S_{15}$):

1. **$S_1 = S(\mathcal{A}; \mathcal{P}(N), N^{\kappa_1})$ (`+3`, lower bound):** Using 3-step Buchstab down to $\varepsilon_0 = \frac{1}{500}$ with exact constant-$1$ cancellation (`T1 Corollary 3.3`) and strictly proved levels $\vartheta_{(0)}, \vartheta_{(1)}, \vartheta_{(2)}, \boldsymbol{\vartheta}_1(t, u, v)$ (noting $t + u + 2 v \le 4\kappa_1 < 0.35 < \boldsymbol{\vartheta}_1(t, u, v)$ everywhere on $S_1$, so $\mathbf{D}_3^{\mathrm{well}}$ holds identically):
   $$s_1 := \frac{2}{e^\gamma}\!\left(\frac{1}{\kappa_1} - \frac{1 - f(s_0)}{\varepsilon_0} - \frac{1}{\varepsilon_0}\int_{\varepsilon_0}^{\kappa_1} \frac{F(s_1(t)) - 1}{t}\,dt - \frac{1}{\varepsilon_0}\int_{\varepsilon_0}^{\kappa_1}\int_{\varepsilon_0}^{t} \frac{1 - f(s_2(t, u))}{t u}\,du\,dt - \int_{\varepsilon_0}^{\kappa_1}\int_{\varepsilon_0}^{t}\int_{\varepsilon_0}^{u} \frac{F(s_3(t, u, v)) - 1}{t u v^2}\,dv\,du\,dt\right),$$
   with $s_0 = 500\vartheta_{(0)}$, $s_1(t) = 500(\vartheta_{(1)}(t; \varepsilon_0) - t)$, $s_2(t, u) = 500(\vartheta_{(2)}(t, u; \varepsilon_0) - t - u)$, $s_3(t, u, v) = \frac{\boldsymbol{\vartheta}_1(t, u, v) - t - u - v}{v}$.  
   Certified: Pair A `12.902094` (`G_eff` & `G_raw`)`, Pair B `14.036356` (`G_eff` & `G_raw`)`.

2. **$S_2 = S(\mathcal{A}; \mathcal{P}(N), N^{\kappa_2})$ (`+1`, lower bound — Defect `5A` repaired):** Same exact constant-$1$ decomposition up to $\kappa_2$, with the 3D integrand $F(s_3(t, u, v)) - 1$ replaced by $M_2(t, u, v) - 1$, where
   $$M_2(t, u, v) := \begin{cases}
   \min\!\Big(F(s_3(t, u, v)),\; G_{\mathrm{sw}}\,\omega\!\big(\frac{1 - t - u - v}{v}\big)\Big), & \text{if } t + u + 2 v < \boldsymbol{\vartheta}_1(t, u, v) \text{ (valid } \mathbf{D}_3^{\mathrm{well}}\text{)}, \\
   G_{\mathrm{sw}}\,\omega\!\big(\frac{1 - t - u - v}{v}\big), & \text{if } t + u + 2 v \ge \boldsymbol{\vartheta}_1(t, u, v) \text{ (repaired corner via Chen switching)}.
   \end{cases}$$
   *(Equivalently, using $F(s_3)$ on the valid region and switching only on the invalid corner $t + u + 2 v \ge \boldsymbol{\vartheta}_1(t, u, v)$ already repairs `5A`; taking $\min$ on the valid region is strictly sharper and equally valid by pointwise upper-bounding each $S(\mathcal{A}_{p_1 p_2 p_3}; \mathcal{P}(N), p_3)$ on each slab triple.)*  
   Certified: Pair A `6.534874` (`G_eff`; `6.534859` `G_raw`)`, Pair B `6.876221` (`G_eff`; `6.876215` `G_raw`)`.

3. **$S_3$ (`-2`, upper bound on $t_1 \in [\kappa_1, \frac{25}{128}]$ — Defects `5B` & `5C` repaired):** With $H = h = 0$, for each outer prime panel in $[\kappa_1, \frac{25}{128}]$ `certify_x34_thm14_goldbach_d12.py` (`certify_S3_hi`) takes the pointwise minimum of two strictly proved upper bounds:
   - **Branch 1 (direct single-step linear upper sieve):** using `T1 Lemma 2.2`'s $\vartheta_{\mathrm{dir}}(t_1; \kappa_1)$, integrand $\frac{1}{\kappa_1 t_1} F\!\big(\frac{\vartheta_{\mathrm{dir}}(t_1; \kappa_1) - t_1}{\kappa_1}\big)$;
   - **Branch 2 (exact 1-step Buchstab identity down to $\varepsilon_0 = \frac{1}{500}$):** writing $\frac{1}{\kappa_1} = \frac{1}{\varepsilon_0} - \int_{\varepsilon_0}^{\kappa_1} \frac{dt_2}{t_2^2}$, bounding the $\varepsilon_0$-term (where $s_{\varepsilon_0} > 180 > 20$) and the tail $t_2 \in [\frac{1}{500}, \frac{1}{80}]$ (where $s \ge (\frac{249}{448} - \frac{25}{128})/\frac{1}{80} - 1 = \frac{15585}{560} > 27.83 > 20$), and upper-bounding $1 - f\!\big(\frac{\vartheta_{\mathrm{2p}}(t_2, t_1; t_2) - t_1 - t_2}{t_2}\big)$ over $t_2 \in [\frac{1}{80}, \kappa_1]$ via strictly proved `T1 Lemma 2.2` + `Theorem 3.3(2)` (`249/448` on $t_1 + 2t_2 \le \frac{249}{448}$) levels.
   - **Certified upper bounds:** Pair A `10.447598`, Pair B `12.534832`.

4. **$S_4, S_5, S_6, S_7$ (`-1` each, upper bounds on $t \in [\frac{25}{128}, \frac{1}{3})$ and $t \in [\frac{25}{128}, \sigma_0)$ — Defect `5C` repaired, `Corollary 1.5-Goldbach` applied):**  
   Using the unified proved level $\vartheta_{\mathrm{1p}}(t; \kappa_1) = \max(\frac{57}{64} - \frac{3}{2}t,\; \frac{249}{448})$ of `(4.2)` (crossover at $t = \frac{25}{112}$) with $H = 0$ (noting that 1-step Buchstab telescopes identically since $\vartheta_{\mathrm{1p}}(t; \kappa_1)$ is independent of $p_2$!):
   $$\begin{aligned}
   s_4 &:= \frac{2}{e^\gamma}\cdot\frac{1}{\kappa_1}\int_{\frac{25}{128}}^{\frac{1}{4}} \frac{F\!\big(\frac{\vartheta_{\mathrm{1p}}(t; \kappa_1) - t}{\kappa_1}\big)}{t}\,dt, &
   s_5 &:= \frac{2}{e^\gamma}\cdot\frac{1}{\kappa_1}\int_{\frac{1}{4}}^{\frac{57}{224}} \frac{F\!\big(\frac{249/448 - t}{\kappa_1}\big)}{t}\,dt, \\
   s_6 &:= \frac{2}{e^\gamma}\cdot\frac{1}{\kappa_1}\int_{\frac{57}{224}}^{\frac{1}{3}} \frac{F\!\big(\frac{249/448 - t}{\kappa_1}\big)}{t}\,dt, &
   s_7 &:= \frac{2}{e^\gamma}\cdot\frac{1}{\kappa_1}\int_{\frac{25}{128}}^{\sigma_0} \frac{F\!\big(\frac{\vartheta_{\mathrm{1p}}(t; \kappa_1) - t}{\kappa_1}\big)}{t}\,dt.
   \end{aligned}$$
   *(Note that $s_4 + s_5 + s_6 = \frac{2}{e^\gamma \kappa_1}\int_{25/128}^{1/3} F(\frac{\vartheta_{\mathrm{1p}}(t; \kappa_1) - t}{\kappa_1})\frac{dt}{t}$ collapses into a single integral over $[\frac{25}{128}, \frac{1}{3}]$ with a single breakpoint at $t = \frac{25}{112}$; we keep the $S_4, S_5, S_6$ labels for direct term-by-term comparison with `arXiv:2405.05727v4`. In Pair B, $\sigma_0 = \frac{13}{50} > \frac{25}{112}$ also benefits from $\frac{249}{448}$ on $[\frac{25}{112}, \frac{13}{50}]$ inside $S_7$!)*  
   Certified: Pair A `3.277126`, `0.243645`, `4.157100`, `2.658924`; Pair B `3.512080`, `0.256984`, `4.239501`, `4.083076`.

5. **$S_8, S_9, S_{10}$ (`+1` each, lower bounds on 2-prime sums — Defects `5B` & `5C` repaired, `Corollary 1.5-Goldbach` applied on $S_{10}$):**  
   Using the strictly proved 2-prime level $\vartheta_{\mathrm{2p}}(t_2, t_1; \kappa_1)$ of `(4.3)` (`T1 Lemma 2.2` + `Theorem 3.3(2)`) and $h = 0$:
   $$\begin{aligned}
   s_8 &:= \frac{2}{e^\gamma}\cdot\frac{1}{\kappa_1}\int_{\kappa_1}^{\kappa_2} \int_{\kappa_1}^{t_1} \frac{f\!\big(\frac{\vartheta_{\mathrm{2p}}(t_2, t_1; \kappa_1) - t_1 - t_2}{\kappa_1}\big)}{t_1 t_2}\,dt_2\,dt_1, \\
   s_9 &:= \frac{2}{e^\gamma}\cdot\frac{1}{\kappa_1}\int_{\kappa_2}^{\frac{25}{128}} \int_{\kappa_1}^{\kappa_2} \frac{f\!\big(\frac{\vartheta_{\mathrm{2p}}(t_2, t_1; \kappa_1) - t_1 - t_2}{\kappa_1}\big)}{t_1 t_2}\,dt_2\,dt_1, \\
   s_{10} &:= \frac{2}{e^\gamma}\cdot\frac{1}{\kappa_1}\int_{\frac{25}{128}}^{\sigma_0} \int_{\kappa_1}^{\kappa_2} \frac{f\!\big(\frac{\vartheta_{\mathrm{2p}}(t_2, t_1; \kappa_1) - t_1 - t_2}{\kappa_1}\big)}{t_1 t_2}\,dt_2\,dt_1.
   \end{aligned}$$
   *(Note that on $S_8$ and $S_9$, $t_1 \le \frac{25}{128} < \frac{107}{480}$, so `T1 Lemma 2.2`'s $\vartheta_{G_6, G_7}$ already exceeds $\frac{249}{448}$; on $S_{10}$, $t_1 \in [\frac{25}{128}, \sigma_0]$ exceeds $\frac{107}{480} \approx 0.2229$ up to $\sigma_0$, where `Theorem 3.3(2)` extends level $\frac{249}{448}$ across all $(t_1, t_2)$ satisfying $t_1 + 2 t_2 \le \frac{249}{448}$, while falling back to $\max(\frac{1}{2}, \vartheta_{\mathrm{dir}}(t_1 + t_2; \kappa_1))$ on the small corner $t_1 + 2 t_2 > \frac{249}{448}$ — note $f(s) = 0$ for $s \le 2$.)*  
   Certified: Pair A `2.372474`, `1.348486`, `0.998964`; Pair B `3.096721`, `1.995623`, `1.820534`.

6. **$S_{11}, S_{12}, S_{13}$ (`-2, -1, -1`, switched upper bounds — exact closed form on ALL THREE in Pair B!):**  
   Applying Chen's switching principle and `T1 Proposition 3.1` / `Corollary 3.3` with switched factor $\mathcal{K}_{\mathrm{sw}} = \frac{2}{e^\gamma} G_{\mathrm{sw}}$:
   $$\begin{aligned}
   s_{11} &:= \mathcal{K}_{\mathrm{sw}} \int_{\sigma_0}^{\frac{1}{3}} \int_{t_1}^{\frac{1 - t_1}{2}} \frac{\omega\!\big(\frac{1 - t_1 - t_2}{t_2}\big)}{t_1 t_2^2}\,dt_2\,dt_1, \\
   s_{12} &:= \mathcal{K}_{\mathrm{sw}} \int_{\kappa_1}^{\frac{1}{3}} \int_{\frac{1}{3}}^{\frac{1 - t_1}{2}} \frac{1}{t_1 t_2 (1 - t_1 - t_2)}\,dt_2\,dt_1, \\
   s_{13} &:= \mathcal{K}_{\mathrm{sw}} \int_{\kappa_2}^{\sigma_0} \int_{\sigma_0}^{\frac{1 - t_1}{2}} \frac{1}{t_1 t_2 (1 - t_1 - t_2)}\,dt_2\,dt_1.
   \end{aligned}$$
   **Exact Closed-Form Reduction of $S_{11}, S_{12}, S_{13}$ in Pair B:**
   - In $S_{12}$ (both Pair A and Pair B), $t_1 \ge \kappa_1 > 0$ and $t_2 \ge \frac{1}{3}$ imply $\frac{1 - t_1 - t_2}{t_2} < \frac{2/3}{1/3} = 2$, so $\omega(\frac{1 - t_1 - t_2}{t_2}) = \frac{t_2}{1 - t_1 - t_2}$ identically; in $S_{13}$ (both Pair A and Pair B), the sifting limit $(\frac{N}{p_1 p_2})^{1/2}$ directly forces the cofactor to be prime, giving $\frac{1}{t_1 t_2 (1 - t_1 - t_2)}$ identically.
   - In **Pair B** ($\kappa_1 = \frac{2}{25}$, $\sigma_0 = \frac{13}{50} = 0.26 > \frac{1}{4}$), every $(t_1, t_2)$ in $S_{11}$ satisfies $t_2 \ge t_1 \ge \frac{13}{50}$, whence
     $$1 \le \frac{1 - t_1 - t_2}{t_2} \le \frac{1 - 2\cdot\frac{13}{50}}{\frac{13}{50}} = \frac{24}{13} < 2!$$
     Therefore $\omega(\frac{1 - t_1 - t_2}{t_2}) = \frac{t_2}{1 - t_1 - t_2}$ holds **identically** on $S_{11}$ in Pair B as well, giving the elementary closed-form inner integrals
     $$\int_a^b \frac{dt_2}{t_2(1 - t_1 - t_2)} = \frac{1}{1 - t_1}\log\!\left(\frac{b(1 - t_1 - a)}{a(1 - t_1 - b)}\right)$$
     across **all three** sums $S_{11}, S_{12}, S_{13}$ with zero Buchstab-$\omega$ ODE dependence!  
   Certified: Pair A `1.305318` (`G_eff`; `1.306063` `G_raw`)`, `3.908678` (`G_eff`; `3.910909` `G_raw`)`, `2.832363` (`G_eff`; `2.833980` `G_raw`)`; Pair B `0.768225` (`G_eff`; `0.768664` `G_raw`)`, `4.258788` (`G_eff`; `4.261219` `G_raw`)`, `3.140670` (`G_eff`; `3.142462` `G_raw`)`.

7. **$S_{14}, S_{15}$ (`-1` each, 4-prime upper bounds — $S_{15}$ $t_4 \le \frac{25}{128}$ boundary repaired):**  
   Using $S(\mathcal{A}_{p_1 p_2 p_3 p_4}; \mathcal{P}(N), p_3) \le S(\mathcal{A}_{p_1 p_2 p_3 p_4}; \mathcal{P}(N), p_4)$ in $S_{14}$ (`p_4 < p_3 < p_2 < p_1 < N^{\kappa_2} < N^{25/128}`, so `Lichtman3 Proposition 6.6` applies at $r = 4 \ge 3$ on $\mathbf{D}_4^{\mathrm{well}}(D)$) and $S(\mathcal{A}_{p_1 p_2 p_3 p_4}; \mathcal{P}(N), p_2) \le S(\mathcal{A}_{p_1 p_2 p_3 p_4}; \mathcal{P}(N), p_1)$ in $S_{15}$ (restricting the 3-variable level $\boldsymbol{\vartheta}_1(t_4, t_3, t_2)$ strictly to $\{t_4 \le \frac{25}{128}\} \cap \mathbf{D}_4^{\mathrm{well}}(D)$ and using switched $\mathcal{K}_{\mathrm{sw}}$ — or $\boldsymbol{\vartheta}_1(t_4)$ when valid — for $t_4 > \frac{25}{128}$):
   $$\begin{aligned}
   s_{14} &:= \int_{\kappa_1}^{\kappa_2} \int_{\kappa_1}^{t_1} \int_{\kappa_1}^{t_2} \int_{\kappa_1}^{t_3} M_{14}(t_1, t_2, t_3, t_4)\, dt_4\,dt_3\,dt_2\,dt_1, \\
   s_{15} &:= \int_{\kappa_1}^{\kappa_2} \int_{t_1}^{\kappa_2} \int_{t_2}^{\kappa_2} \int_{\kappa_2}^{\frac{1}{2} - 2\kappa_1 - t_3} M_{15}(t_1, t_2, t_3, t_4)\, dt_4\,dt_3\,dt_2\,dt_1,
   \end{aligned}$$
   where, setting $\mathcal{W}_4(a, b, c, d; \vartheta) := \mathbf{1}_{2a < \vartheta,\, a + 2b < \vartheta,\, a + b + 2c < \vartheta,\, a + b + c + 2d < \vartheta}$,
   $$\begin{aligned}
   M_{14} &:= \begin{cases}
   \min\!\Big(\frac{2}{e^\gamma}\frac{F((\boldsymbol{\vartheta}_1(t_1, t_2, t_3) - t_1 - t_2 - t_3 - t_4)/t_4)}{t_1 t_2 t_3 t_4^2},\; \mathcal{K}_{\mathrm{sw}}\frac{\omega((1 - t_1 - t_2 - t_3 - t_4)/t_3)}{t_1 t_2 t_3^2 t_4}\Big), & \text{if } \mathcal{W}_4(t_1, t_2, t_3, t_4; \boldsymbol{\vartheta}_1(t_1, t_2, t_3)) = 1, \\
   \mathcal{K}_{\mathrm{sw}}\frac{\omega((1 - t_1 - t_2 - t_3 - t_4)/t_3)}{t_1 t_2 t_3^2 t_4}, & \text{otherwise},
   \end{cases} \\
   M_{15} &:= \begin{cases}
   \min\!\Big(\frac{2}{e^\gamma}\frac{F((\boldsymbol{\vartheta}_1(t_4, t_3, t_2) - t_1 - t_2 - t_3 - t_4)/t_1)}{t_1^2 t_2 t_3 t_4},\; \mathcal{K}_{\mathrm{sw}}\frac{\omega((1 - t_1 - t_2 - t_3 - t_4)/t_2)}{t_1 t_2^2 t_3 t_4}\Big), & \text{if } t_4 \le \frac{25}{128} \text{ and } \mathcal{W}_4(t_4, t_3, t_2, t_1; \boldsymbol{\vartheta}_1(t_4, t_3, t_2)) = 1, \\
   \mathcal{K}_{\mathrm{sw}}\frac{\omega((1 - t_1 - t_2 - t_3 - t_4)/t_2)}{t_1 t_2^2 t_3 t_4}, & \text{otherwise}.
   \end{cases}
   \end{aligned}$$
   Certified: Pair A `0.197722` (`G_eff`; `0.197806` `G_raw`; pure sw `<= 0.213525`)`, `0.186838` (`G_eff`; `0.186937` `G_raw`; pure sw `<= 0.188722`)`; Pair B `0.255301` (`G_eff`; `0.255381` `G_raw`; pure sw `<= 0.309678`)`, `0.479530` (`G_eff`; `0.479769` `G_raw`; pure sw `<= 0.493878`)`.

---

### 4.3 Unconditional Main Theorem (`Theorem 4.1`) and Effective Corollary (`Corollary 4.1b`)

Define the combined clean sieve constant
$$4\, c_{1,2}(\kappa_1, \kappa_2) := 3 s_1 + s_2 - 2 s_3 - s_4 - s_5 - s_6 - s_7 + s_8 + s_9 + s_{10} - 2 s_{11} - s_{12} - s_{13} - s_{14} - s_{15}. \tag{4.4}$$
Recall from `T1-RL Theorem 1.1` (`T1_RL_runboli_1_plus_1_749_and_structured_73_121.md`, `Lemmas 1.1–1.2`) that for every fixed $a \in (1.5, 2)$ and $\varepsilon \in (0, \min(\frac{1}{10}, \frac{a-1}{3a}))$, with $\tau := \frac{a - 1}{a} - \varepsilon > \frac{1}{3} + 10\varepsilon$, unconditionally for all sufficiently large even integers $N$,
$$D_{1, a}(N) \ge D_{1,2}(N) - G_3(\tau) - 9\varepsilon\log\!\left(\frac{1 - \tau}{\tau}\right)\Theta(N), \tag{4.5}$$
where $G_3(\tau) \le (1 + o_\tau(1))\,\mathcal{K} \log(\frac{1 - \tau}{\tau})\,\Theta(N)$ under each of the three $G_3(\tau)$ regimes:
- **Regime (i) (With $\Delta_{\mathrm{ex}}$ on $[\frac{25}{128}, \frac{19}{96}]$, via `T1 Proposition 3.2` & `Corollary 3.3`):** $\mathcal{K} = \mathcal{K}_1 := \frac{2}{e^\gamma}(G_1 - \Delta_{\mathrm{ex}}) \le$ `6.808808` (`T1` reference `<= 6.808809`).
- **Regime (ii) (Raw $G_1$ without $\Delta_{\mathrm{ex}}$, via `T1 Proposition 3.2` & `Corollary 3.3`):** $\mathcal{K} = \mathcal{K}_{\mathrm{raw}} := \frac{2}{e^\gamma} G_1 \le$ `6.812694` (`T1` reference `<= 6.812695`).
- **Regime (iii) (Classical Pan–Ding `BV-New` fallback on $G_3(\tau)$, no `T1 Proposition 3.2` on $G_3$):** $\mathcal{K} = \mathcal{K}_{\mathrm{class}} := 8$.

Setting $a_*(\mathcal{K}) := 1 + \exp\!\left(-\frac{c_{1,2}}{\mathcal{K}}\right)$, we have $c_{1,2} - \mathcal{K} \log(\frac{1}{a - 1}) > 0$ for every fixed $a > a_*(\mathcal{K})$.

#### Certified Pure-Integer Term Breakdown (`SCALE = 10^{18}`, `certify_x34_thm14_goldbach_d12_output.txt`)

| Term (Sign) | Pair A (`100/1149, 50/309`) `G_eff` | Pair A `G_raw` | Pair B (`2/25, 5/32`) `G_eff` | Pair B `G_raw` |
| :--- | :--- | :--- | :--- | :--- |
| $S_1$ (`+3`, lower) | `12.902094` | `12.902094` | `14.036356` | `14.036356` |
| $S_2$ (`+1`, lower) | `6.534874` | `6.534859` | `6.876221` | `6.876215` |
| $S_3$ (`-2`, upper) | `10.447598` | `10.447598` | `12.534832` | `12.534832` |
| $S_4$ (`-1`, upper) | `3.277126` | `3.277126` | `3.512080` | `3.512080` |
| $S_5$ (`-1`, upper) | `0.243645` | `0.243645` | `0.256984` | `0.256984` |
| $S_6$ (`-1`, upper) | `4.157100` | `4.157100` | `4.239501` | `4.239501` |
| $S_7$ (`-1`, upper) | `2.658924` | `2.658924` | `4.083076` | `4.083076` |
| $S_8$ (`+1`, lower) | `2.372474` | `2.372474` | `3.096721` | `3.096721` |
| $S_9$ (`+1`, lower) | `1.348486` | `1.348486` | `1.995623` | `1.995623` |
| $S_{10}$ (`+1`, lower) | `0.998964` | `0.998964` | `1.820534` | `1.820534` |
| $S_{11}$ (`-2`, upper) | `1.305318` | `1.306063` | `0.768225` | `0.768664` |
| $S_{12}$ (`-1`, upper) | `3.908678` | `3.910909` | `4.258788` | `4.261219` |
| $S_{13}$ (`-1`, upper) | `2.832363` | `2.833980` | `3.140670` | `3.142462` |
| $S_{14}$ (`-1`, upper) | `0.197722` | `0.197806` | `0.255301` | `0.255381` |
| $S_{15}$ (`-1`, upper) | `0.186838` | `0.186937` | `0.479530` | `0.479769` |
| **$4\,D_{1,2}$ (lower)** | **`8.992862`** | **`8.987327`** | **`9.066129`** | **`9.060705`** |
| **$D_{1,2}$ (lower)** | **`2.248215`** | **`2.246831`** | **`2.266532`** | **`2.265176`** |
| **$a_*(\mathcal{K}_1)$ (`K_1 <= 6.808808`)** | **`<= 1.718786`** (`1.719` `+0.001721`) | — | **`<= 1.716855`** (`1.717` `+0.001072`) | — |
| **$a_*(\mathcal{K}_{\mathrm{raw}})$ (`K_raw <= 6.812694`)** | — | **`<= 1.719067`** (`1.720` `+0.008524`) | — | **`<= 1.717134`** (`1.718` `+0.007918`) |
| **$a_*(8)$ (Classical `BV-New`)** | **`<= 1.755008`** (`1.756` `+0.010152`) | **`<= 1.755139`** (`1.756` `+0.008769`) | **`<= 1.753282`** (`1.754` `+0.007277`) | **`<= 1.753409`** (`1.754` `+0.005921`) |

#### Theorem 4.1 (Unconditional Repaired $D_{1,2}(N)$ and $D_{1,a}(N)$ Lower Bounds — Pair A & Pair B)

Subject to `Theorem 2.0` (`Theorem 1.4-Goldbach`), `Theorem 3.3` (`Corollary 1.5-Goldbach`), `T1 Lemmas 2.1b, 2.2`, `Propositions 2.3, 2.4, 3.1, 3.2`, `Corollary 3.3`, `T1-RL Theorem 1.1`, and the pure-integer interval arithmetic enclosures produced by `certify_x34_thm14_goldbach_d12.py` (`SCALE = 10^{18}`, `GUARD = 10^{24}`, pure integer), the following unconditional asymptotic lower bounds hold for all sufficiently large even integers $N$:

1. **Pair A (`(\kappa_1, \kappa_2) = (\frac{100}{1149}, \frac{50}{309})`, $H = h = 0$, Defects `5A`, `5B`, `5C` repaired):**
   - With $G_{\mathrm{eff}} \le 6.063490$: $4\, D_{1,2}(N) \ge 8.992862\,\Theta(N)$ and $D_{1,2}(N) \ge 2.248215\,\frac{C(N)N}{\log^2 N}$ (with raw $G_1 \le 6.066950$: $4\,D_{1,2}(N) \ge 8.987327\,\Theta(N)$ and $D_{1,2}(N) \ge 2.246831\,\frac{C(N)N}{\log^2 N}$).
   - For $D_{1,a}(N)$ via `(4.5)`, $D_{1,a}(N) \gg_a \frac{C(N)N}{\log^2 N}$ holds for every fixed $a$ exceeding:
     - **Regime (i) ($\mathcal{K}_1$):** $a > 1 + \exp\!\left(-\frac{\text{`2.248215`}}{\text{`6.808808`}}\right) \le$ `1.718786` (certified margin `+0.001721` (`\varepsilon = 10^{-5}`; asymp `+0.002031`)` at `a = 1.719` (`+0.011185` at `1.720`)`);
     - **Regime (ii) ($\mathcal{K}_{\mathrm{raw}}$):** $a > 1 + \exp\!\left(-\frac{2.246831}{6.812694}\right) \le 1.719067$ (certified margin `+0.008524` at `a = 1.720`, asymp `+0.008834`);
     - **Regime (iii) (Classical $\mathcal{K} = 8$ `BV-New`):** with $G_{\mathrm{eff}}$: $a_* \le 1.755008$ (margin `+0.010152` at `a = 1.756`, asymp `+0.010504`); with $G_{\mathrm{raw}}$: $a_* \le 1.755139$ (margin `+0.008769` at `a = 1.756`, asymp `+0.009120`).

2. **Pair B (`(\kappa_1, \kappa_2) = (\frac{2}{25}, \frac{5}{32})`, $H = h = 0$, exact closed-form $S_{11}, S_{12}, S_{13}$, Defects `5A`, `5B`, `5C` repaired):**
   - With $G_{\mathrm{eff}} \le 6.063490$: $4\, D_{1,2}(N) \ge 9.066129\,\Theta(N)$ and $D_{1,2}(N) \ge 2.266532\,\frac{C(N)N}{\log^2 N}$ (with raw $G_1 \le 6.066950$: $4\,D_{1,2}(N) \ge 9.060705\,\Theta(N)$ and $D_{1,2}(N) \ge 2.265176\,\frac{C(N)N}{\log^2 N}$).
   - For $D_{1,a}(N)$ via `(4.5)`, $D_{1,a}(N) \gg_a \frac{C(N)N}{\log^2 N}$ holds for every fixed $a$ exceeding:
     - **Regime (i) ($\mathcal{K}_1$):** $a > 1 + \exp\!\left(-\frac{\text{`2.266532`}}{\text{`6.808808`}}\right) \le$ `1.716855` (certified margin `+0.001072` (`\varepsilon = 10^{-5}`; asymp `+0.001382`)` at `a = 1.717` (`+0.010562` at `1.718`)`);
     - **Regime (ii) ($\mathcal{K}_{\mathrm{raw}}$):** $a > 1 + \exp\!\left(-\frac{2.265176}{6.812694}\right) \le 1.717134$ (certified margin `+0.007918` at `a = 1.718`, asymp `+0.008228`);
     - **Regime (iii) (Classical $\mathcal{K} = 8$ `BV-New`):** with $G_{\mathrm{eff}}$: $a_* \le 1.753282$ (margin `+0.007277` at `a = 1.754`, asymp `+0.007629`); with $G_{\mathrm{raw}}$: $a_* \le 1.753409$ (margin `+0.005921` at `a = 1.754`, asymp `+0.006273`).

*Proof of Theorem 4.1.* Substitute the 15 clean asymptotic bounds of Section 4.2 into `(4.1)` (`Wu 2008, Lemma 2.2`). Every direct term $S_1..S_{10}$ is justified unconditionally by `T1 Lemma 2.1b`, `T1 Lemma 2.2`, `T1 Propositions 2.3–2.4`, and `Theorem 3.3` (`Corollary 1.5-Goldbach`); every switched term $S_{11}..S_{15}$ (and the repaired $S_2$ corner) is justified unconditionally by `T1 Proposition 3.1` and `Corollary 3.3` (since every switched cofactor has $k \ge 3$ prime factors with at least one prime in $[N^{\kappa_1}, N^{1/3}]$). Subtracting $G_3(\tau)$ via `T1-RL Theorem 1.1` (`(4.5)`) and choosing $\varepsilon > 0$ sufficiently small that $9\varepsilon \log(\frac{1 - \tau}{\tau}) + \mathcal{K}(\log(\frac{1-\tau}{\tau}) - \log(\frac{1}{a-1}))$ is strictly smaller than half the certified margin $c_{1,2} - \mathcal{K}\log(\frac{1}{a-1}) > 0$ yields the stated lower bounds for all sufficiently large even integers $N$. $\blacksquare$

#### Corollary 4.1b (Effectivity of Thresholds $N \ge N_0$ Under the Research Group's RH/GRH Premise)

Under the research group's formalized Generalized Riemann Hypothesis premise (`docs/COLLABORATION.md`, Rule 0.5, under which GRH for all Dirichlet $L$-functions is used directly as a theorem), every non-trivial zero of every Dirichlet $L$-function $L(s, \chi)$ lies on $\Re(s) = \frac{1}{2}$ with no Siegel exceptional zero. Consequently, every Siegel–Walfisz input `(SW)` in `Theorem 2.0`, `Proposition 3.1`, `Lemma 3.2`, `Theorem 3.3`, and `T1` §§2.3–3, together with Pan–Ding's `BV-New` (`Lemma 3.1` of `arXiv:2606.05224v2`), holds with effective implied constants, rendering the threshold $N_0$ in `Theorem 4.1` effective.

---

### 4.4 Rule 6 Four-Part Failure Audit (`docs/COLLABORATION.md`, Rule 6)

Per `Rule 6`, every direction examined and refuted during `X34` is archived permanently with exact counterexamples and four-part entries below.

#### Failure Entry 1 — Runbo Li (`arXiv:2405.05727v4`) `Lemma 2.1(ii)–(iii)` (`Finding 5B`)

- **Tried:** Use `arXiv:2405.05727v4` `Lemma 2.1(ii)` (claimed level $\boldsymbol{\vartheta}_1(t_1, t_2, u) - \varepsilon$ for $r = 2, c \mid P(N^u)$) and `Lemma 2.1(iii)` (claimed level $\boldsymbol{\vartheta}_1(t_1, u, u) - \varepsilon$ for $r = 1, c \mid P(N^u)$) on $S_3, S_8, S_9$ (with $u = \kappa_1 = \frac{100}{1149}$) to replicate Runbo Li's published $D_{1,2}(N) \ge 1.9728\,\Theta(N)$ and promote `T1-RL` (`1 + 1.749`).
- **Why it failed:** `Lemma 2.1(ii)–(iii)` assumes implicitly that $\boldsymbol{\vartheta}_1(t_1, t_2, t_3)$ is monotone increasing in $(t_2, t_3)$, which is **false** (the branches $\boldsymbol{\vartheta}_1(t_1 + t_2)$, $\boldsymbol{\vartheta}_1(t_1 + t_2 + t_3)$, $\psi(\boldsymbol{\vartheta}_1(t_1 + t_3), t_1 + 2t_2 + t_3)$, and $\psi(\boldsymbol{\vartheta}_1(t_2 + t_3), 2t_1 + t_2 + t_3)$ peak and drop non-monotonically). This is refuted by an **explicit finite 7-prime counterexample** in exact `Fraction` arithmetic:
  - Set $t_1 := \frac{21}{200} = 0.105 \le \frac{25}{128}$ and $t_2 = t_3 = t_4 = t_5 = t_6 = t_7 := \frac{69}{1000} = 0.069 < u = \frac{100}{1149} \approx 0.087032$.
  - `Lemma 2.1(iii)` claims level $\vartheta_{\mathrm{claim}} = \boldsymbol{\vartheta}_1\!\left(\frac{21}{200}, \frac{100}{1149}, \frac{100}{1149}\right) = \frac{273929}{459600} \approx 0.596016$.
  - Total sum: $\sum_{i=1}^7 t_i = \frac{519}{1000} = 0.519 < \vartheta_{\mathrm{claim}}$. Every $\mathbf{D}_7^{\mathrm{well}}(\vartheta_{\mathrm{claim}})$ and $\mathbf{D}^-(\vartheta_{\mathrm{claim}})$ inequality holds strictly:
    - $m = 1$: $2 t_1 = \frac{21}{100} = 0.2100 < \vartheta_{\mathrm{claim}}$;
    - $m = 2$: $t_1 + 2 t_2 = \frac{243}{1000} = 0.2430 < \vartheta_{\mathrm{claim}}$, $t_1 + 3 t_2 = \frac{39}{125} = 0.3120 < \vartheta_{\mathrm{claim}}$;
    - $m = 3$: $t_1 + t_2 + 2 t_3 = \frac{39}{125} = 0.3120 < \vartheta_{\mathrm{claim}}$;
    - $m = 4$: $t_1 + 2 t_2 + 2 t_4 = \frac{381}{1000} = 0.3810 < \vartheta_{\mathrm{claim}}$, $t_1 + 2 t_2 + 3 t_4 = \frac{9}{20} = 0.4500 < \vartheta_{\mathrm{claim}}$;
    - $m = 5$: $t_1 + 3 t_2 + 2 t_5 = \frac{9}{20} = 0.4500 < \vartheta_{\mathrm{claim}}$;
    - $m = 6$: $t_1 + 4 t_2 + 2 t_6 = \frac{519}{1000} = 0.5190 < \vartheta_{\mathrm{claim}}$, $t_1 + 4 t_2 + 3 t_6 = \frac{147}{250} = 0.5880 < \vartheta_{\mathrm{claim}}$;
    - $m = 7$: $t_1 + 5 t_2 + 2 t_7 = \frac{147}{250} = 0.5880 < \vartheta_{\mathrm{claim}}$.
  - Yet the critical interval of `Lichtman3 Lemma 6.3` at $\vartheta_{\mathrm{claim}} = \frac{273929}{459600}$ is
    $$[v, u] = \left[2\vartheta_{\mathrm{claim}} - 1,\; \frac{57 - 64\vartheta_{\mathrm{claim}}}{96}\right] = \left[\frac{44129}{229800},\; \frac{541609}{2757600}\right] \approx [0.192032,\; 0.196406]$$
    (width $\frac{12061}{2757600} \approx 0.004374$, $15.78\times$ narrower than $t_3 = \frac{69}{1000}$), and **all $2^7 = 128$ subset sums** $\{0, \frac{69}{1000}, \frac{21}{200}, \frac{69}{500}, \frac{87}{500}, \frac{207}{1000}, \dots, \frac{519}{1000}\}$ miss $[v, u]$ with $0$ hits! The maximum level achievable by `Lichtman3 Lemma 6.3` over all $128$ subset sums is $\boldsymbol{\vartheta}_1(\frac{87}{500}) = \frac{587}{1000} = 0.587000 < \frac{273929}{459600}$, and `Lichtman3 Lemma 6.4` fails because $t_3 = \frac{69}{1000} > u - v = \frac{12061}{2757600}$.
  - Similarly, `Lemma 2.1(ii)` fails on interior points of $S_8$ and $S_9$ (e.g. $(0.125, 0.115)$: $\boldsymbol{\vartheta}_1(t_1, t_2, u) \approx 0.587577$ vs. $\boldsymbol{\vartheta}_1(t_1, t_2, 0.04021) \approx 0.582604$; $(0.175, 0.100)$: $\approx 0.593516$ vs. $0.587500$). Replacing `Lemma 2.1(ii)–(iii)` with valid $\inf$ or `T1 Lemma 2.2` lowers $D_{1,2}$ by $0.0046$–$0.035$ in `arXiv:2405.05727v4` (before adding `Corollary 1.5-Goldbach`).
- **Limits of view:** The counterexample refutes `Lichtman3`'s `Lemmas 6.3–6.4` factorization at the claimed level $\boldsymbol{\vartheta}_1(t_1, u, u)$ for a single-step sieve without further Buchstab decomposition; it does not rule out gaining back part of the gap by expanding $S_3, S_8, S_9$ to $r \ge 3$ explicit primes via 1–2 extra Buchstab steps down to $N^{1/k}$ (where $r = 3$ restores `Lichtman3 Prop. 6.6` legitimately).
- **Reopen if:** One implements explicit multi-step Buchstab expansions on $S_3, S_8, S_9$ down to a smaller cutoff $N^{1/k}$ (`k > 1/\kappa_1`) with strictly proved uniform levels $\vartheta_{(r)}$ on the $r \le 2$ remainders (and $\boldsymbol{\vartheta}_1(t_1, t_2, t_3)$ only on $r \ge 3$ terms), or proves a true 4-variable well-factorable dispersion theorem.

#### Failure Entry 2 — Elevated-Level Wu Double Sieve ($H, h$ Mismatch in `arXiv:2405.05727v4`, `Finding 5C`)

- **Tried:** Retain Wu's (2008) double-sieve corrections $-H(s)$ and $+h(s)$ inside $S_3, S_4, S_7, S_8, S_9, S_{10}$ alongside Lichtman's elevated levels $\boldsymbol{\vartheta}_1 > \frac{1}{2}$ (as written in `arXiv:2405.05727v4`, eqs. `(16), (19), (21), (22)–(24)`).
- **Why it failed:**
  1. In `Wu (2008) Lemma 3.1` (`eqs. (3.4)–(3.7)`), $\Phi(N, \sigma, s) \le \{A(s) - H(s)\}\Theta(N, \sigma)$ uses **one single** reduced modulus $\underline{d} = Q/d$, which determines **both** the sifting ratio $s = \frac{\log \underline{d}}{\log z}$ **and** the denominator $\log \underline{d}$ inside $\Theta(N, \sigma)$. Raising $Q$ from $N^{1/2}$ to $N^{\boldsymbol{\vartheta}_1}$ replaces $\frac{1}{2} - t_1$ by $\boldsymbol{\vartheta}_1 - t_1$ in **both** $A(s)$ and $H(s)/(\boldsymbol{\vartheta}_1 - t_1)$. Evaluating $F$ at $\boldsymbol{\vartheta}_1 - t_1$ while keeping $\frac{1}{2} - t_1$ inside $H$ and $h$ is invalid and inflates the double-sieve gain because $H(s)/s$ and $h(s)/s$ are strictly decreasing in $s$ (`subagent2` measured `-0.0214` on $D_{1,2}$ just from correcting the argument, and `-0.0298` upon setting $H = h = 0$).
  2. Furthermore, the monotonicity assertion $H_{\boldsymbol{\vartheta}}(s) \ge H_{1/2}(s)$ and $h_{\boldsymbol{\vartheta}}(s) \ge h_{1/2}(s)$ printed without proof in `arXiv:2405.05727v4` line 407 is unproved: Wu's `2004/2008` proof of `H_{1/2}(s), h_{1/2}(s)` relies on level-$1/2$ Bombieri–Vinogradov (`WEH(1/2)`) for arbitrary bilinear/trilinear moduli $\sigma \in \mathcal{U}_k(N)$ inside the switching steps of the double-sieve iteration, whereas Lichtman's $\boldsymbol{\vartheta}_1 > \frac{1}{2}$ holds only for well-factorable linear sieve weights and cannot be plugged into Wu's iterative switching system without re-proving the entire 2004/2008 iteration with well-factorable remainders.
  3. Pointwise comparison of the valid level-$\frac{1}{2}$ Wu double sieve (`Props. 4.1–4.3`) against the clean elevated-level linear sieve (`H = h = 0`) shows Wu wins at `0/401` points on $S_3, S_4, S_7$ and `0/6561` points on $S_8, S_9$ (`subagent2_runboli_s1_s15.md` §3).
- **Limits of view:** Applies to off-the-shelf insertion of Wu's 2004/2008 tables into $\boldsymbol{\vartheta} > \frac{1}{2}$ linear-sieve bounds. Does not rule out a genuinely re-derived double sieve built directly on top of `Theorem 3.3` (`Corollary 1.5-Goldbach`, level $\frac{249}{448}$) or `Lichtman3` levels.
- **Reopen if:** One re-derives Wu (2004) Lemmas 4.1–4.2 and Section 6–7 integral equations explicitly using well-factorable remainders at level $\frac{249}{448}$ (controlling every switched bilinear remainder in the iteration at level $\frac{249}{448}$ or $\boldsymbol{\vartheta}_1$).

#### Failure Entry 3 — Fixed-$a$ Bilinear / Multilinear Bounds in `arXiv:2602.20917v6` and `arXiv:2611.29075v1` (`Section 6` & Printed Tuples)

- **Tried:** Apply `arXiv:2602.20917v6` (`9/17` bilinear, `17/32` trilinear, `9/17` smooth) and `arXiv:2611.29075v1` (`8/15` bilinear Theorem 1.1; printed `k = 3, 4, 5` multilinear tuples `145/266`, `457/814`, `3614/6353`) directly to Goldbach ($a = N \asymp x$).
- **Why it failed:** Both papers fix $a \in \mathbb{Z}\setminus\{0\}$ (`|a| = O(1)`). `2602.20917v6` and `2611.29075v1` Section 6 depend essentially on fixed-$a$-only external lemmas (`JM1 Prop. 8.2/8.3/Lemma 20.7`, `Lichtman2 Prop. 8.3/12.2`, `FouvryA1`, `FouvryA2 Théorème (C.4)`, `IwaniecPomykala`, `Polymath8a`, `Stadlmann525`). Meanwhile, `2611.29075v1` Section 7's printed multilinear tuples omit the $|a|^{\vartheta_{\mathrm{KS}}} = x^{7/32}$ penalty and collapse into empty intervals when $|a| \asymp x$ (`subagent4_new_levels.md` §§3.1, 3.3). Only the lifted `Theorem 1.4-Goldbach` + `Corollary 1.5-Goldbach` (`249/448`) path developed in Sections 2–3 survives at $|a| \asymp x$.
- **Limits of view:** Does not rule out future moving-$a$ lifts of `FouvryA1`/`IwaniecPomykala`/`JM1 Chapter 20` ($\tau_3$ in progressions) if `ABL`-style $a$-factorization is proved for ternary divisor sums.
- **Reopen if:** A moving-residue ($|a| \asymp x$) version of `JM1 Chapter 20` (Type-$\mathrm{I}_3$) or `JM1 Prop. 8.2` (`Q_1^7 Q_2^{12} < x^4`) is proved.

---

## Self-Contained Verification Packet Summary (`docs/COLLABORATION.md`, Rule 2)

### What the Verifier Is Asked to Decide

1. **Section 1 (`ABL Theorem 6` adaptation):** Verify verbatim fidelity of `Assing–Blomer–Li (2021) Theorem 6` (`\label{thm-dr}`), the 2-line complex-conjugation extension to $a \in \mathbb{Z}\setminus\{0\}$, and the notation conversion $2\theta_{\mathrm{ABL}} = \vartheta_{\mathrm{KS}} \le \frac{7}{32}$.
2. **Section 2 (`Theorem 1.4-Goldbach`):** Verify line by line:
   - `Lemma 2.1`: pre-dispersion $\alpha_n = \alpha_n^{(1)} + \alpha_n^{(2)}$ split, elementary lower bound $\mathcal{N}_E(a) \gg \frac{E}{\log\log x}$, $(e, n r) = 1$ insertion error, and the complete moving-$a$ disposal of $n_1 = n_2$, $|n_1 - n_2| < N/(\log x)^C$, $(n_1, n_2) > 1$, and $(r_1, r_2) > 1$ (split at $p q d \lessgtr M x^{-\varepsilon/4}$) up to $N \le x^{1/2 + \varepsilon/200}$;
   - `Lemma 2.2`: oscillation parameter $Z_a = (1 + \frac{|a|}{x})(\log x)^5$ in $\mathcal{E}_1(a)$ and the $x^{-23/256}$ power-saving margin;
   - `Lemma 2.3`: exact shifted-Fourier Bezout separation ($t = q\tau + \frac{a}{M n_1}$) and joint $(\tau, f, n_1, n_2)$ Cauchy–Schwarz giving $(1 + \frac{|a|}{x})^{1/2}$;
   - `Lemma 2.4` & final assembly: zero-$+1$ proof of $\|\widetilde{\mathbf{b}}(n'')\|_2^2 \ll x^{o(1)} \frac{F H_2^2 R^4}{n''}(1 + \frac{H_2}{R^2})$ via $(e, a) = 1$, $(d_k, g_1) = 1$, and $u \neq v \implies |v - u| \ge d_k$, explicit evaluation of all three sub-terms in `ABL Theorem 6` (`E^4` regular, `E^{7/2}` exceptional), and the exact $\varepsilon$-budgets at $E = x^{\varepsilon/20}$ ($0 < |a| \le x(\log x)^B$) and $E = x^{\varepsilon/10}$ ($0 < |a| \le x^{1 + \varepsilon/20}$).
3. **Section 3 (`Corollary 1.5-Goldbach`, $\theta_{\mathrm{Gold}} = \frac{249}{448}$):** Verify `Proposition 3.1` (including the symmetric swap $m \leftrightarrow n$ and `(SW)` verification in every branch), `Lemma 3.2` (both the self-contained `ABL S = 1` dispersion derivation at $q_0 = 1$, $R_{51} = 1$, $S_{51} = R'$ and every exact `Fraction` inequality with caps $\frac{89}{160}$, $\frac{249}{448}$ and slacks $\frac{37}{336}$, $\frac{49}{896} = \frac{7}{128}$), and `Theorem 3.3` (1-outer-prime and 2-outer-prime deterministic 2-way well-factorable greedy splits).
4. **Section 4 (`Theorem 4.1`, `Corollary 4.1b`, and Failure Audit):** Verify all 15 clean integral definitions $s_1..s_{15}$ (`H = h = 0`, `S_2` corner switch, `S_3, S_8, S_9` strictly proved `T1 Lemma 2.2` levels, $t = \frac{25}{112}$ crossover on $S_4..S_7$, $t_1 + 2 t_2 \le \frac{249}{448}$ domain on $S_{10}$, exact closed-form $\frac{1}{t_1 t_2(1 - t_1 - t_2)}$ on $S_{11}, S_{12}, S_{13}$ in Pair B since $u_{\max} = \frac{24}{13} < 2$, and strict $t_4 \le \frac{25}{128}$ restriction in $S_{15}$), the exact 7-prime counterexample refuting `arXiv:2405.05727v4 Lemma 2.1(iii)`, and independent reproduction of `certify_x34_thm14_goldbach_d12.py` (`data/certify_x34_thm14_goldbach_d12_output.txt`).

### Known Unchecked Items

1. **Pure-integer numerical enclosures (`certify_x34_thm14_goldbach_d12.py`):** All numerical enclosures in Section 4 are generated (`SCALE = 10^{18}`, `GUARD = 10^{24}`, AST zero-float pass, runtime `23.675s`), but remain `self-checked (one side)` and await independent reproduction by a second verifier.
2. **Independent second-reader proof review:** Per `docs/COLLABORATION.md` Rule 2, `Theorem 1.4-Goldbach`, `Corollary 1.5-Goldbach`, and `Theorem 4.1` remain at claim level `conjecture` (`unchecked`) until line-by-line review by an independent verifier.
3. **Upstream `T1` & `Lichtman3` dependencies:** While `Theorem 1.4-Goldbach` and `Corollary 1.5-Goldbach` ($\frac{249}{448}$) rely exclusively on peer-reviewed `Assing–Blomer–Li (2021) Theorem 6`, the complementary terms $S_1, S_2, S_3, S_8, S_9, S_{11}..S_{15}$ (and $G_3(\tau)$ in Regimes (i)–(ii)) continue to depend on `T1_unconditional_1_plus_1_767.md` (§§2.1–2.4, `Prop. 3.2`) and on `arXiv:2309.08522v1` (`Lichtman3` Sections 9–10 at $q_0 = 1$), which remain unrefereed / `derived` pending final batched sign-off.
