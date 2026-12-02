import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# Core Goldbach / Chen Set-Counting & Main-Scale Definitions
-/

namespace OnePlusA

open scoped ArithmeticFunction.Omega

/-- Shifted prime representations `N = p + m` with `2 ≤ p < N`, `p` prime, and `Ω(N - p) ≤ 2`. -/
def chenRepSet (N : ℕ) : Finset ℕ :=
  (Finset.Ico 2 N).filter (fun p => p.Prime ∧ Ω (N - p) ≤ 2)

/-- Chen's count `D_{1,2}(N)` (for `N - p = 1`, `Ω(1) = 0 ≤ 2`; asymptotic offset is `≤ 1`). -/
def D12Count (N : ℕ) : ℕ := (chenRepSet N).card

/-- Li–Liu (`arXiv:2606.05224v2`, eq. (1.5)) unbalanced `P_2` predicate:
`m = r * q` with `q` prime, `r = 1 ∨ r.Prime`, and `(r : ℝ) ≤ (q : ℝ) ^ (a - 1)`. -/
def IsUnbalancedSemiprime (a : ℝ) (m : ℕ) : Prop :=
  ∃ r q : ℕ, q.Prime ∧ (r = 1 ∨ r.Prime) ∧ (r : ℝ) ≤ (q : ℝ) ^ (a - 1) ∧ m = r * q

/-- Prime count `D_{1,a}(N)` (`2 ≤ p < N`). -/
noncomputable def d1aRepSet (a : ℝ) (N : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun p => p.Prime ∧ IsUnbalancedSemiprime a (N - p))
    (Classical.decPred _) (Finset.Ico 2 N)

noncomputable def D1aCount (a : ℝ) (N : ℕ) : ℕ := (d1aRepSet a N).card

/-- Switched semiprime subset `G_3°(N; τ, ε)` (`T1-RL Lemma 1.1(5)`). -/
noncomputable def g3CoreSet (N : ℕ) (τ ε : ℝ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun p => p.Prime ∧ (p : ℝ) < (1 - ε) * (N : ℝ) ∧
      ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧
        (N : ℝ) ^ τ ≤ (r : ℝ) ∧ Nat.Coprime (r * q) N ∧ N - p = r * q)
    (Classical.decPred _) (Finset.Ico 2 N)

noncomputable def G3CoreCount (N : ℕ) (τ ε : ℝ) : ℕ := (g3CoreSet N τ ε).card

/-- Endpoint switched semiprime subset `E_end(N; τ, ε)` (`T1-RL Lemma 1.1(6)`). -/
noncomputable def eEndSet (N : ℕ) (τ ε : ℝ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun p => p.Prime ∧ (1 - ε) * (N : ℝ) ≤ (p : ℝ) ∧
      ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧
        (N : ℝ) ^ τ ≤ (r : ℝ) ∧ Nat.Coprime (r * q) N ∧ N - p = r * q)
    (Classical.decPred _) (Finset.Ico 2 N)

noncomputable def EEndCount (N : ℕ) (τ ε : ℝ) : ℕ := (eEndSet N τ ε).card

/-- Goldbach singular series `C(N) = C₂ ∏_{p ∣ N, p > 2} (p - 1)/(p - 2)`. -/
noncomputable def goldbachSingularC (C2_twin : ℝ) (N : ℕ) : ℝ :=
  C2_twin * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))

/-- Standard Chen main scale `Θ(N) = C(N) N / (log N)^2`. -/
noncomputable def chenMainScale (C2_twin : ℝ) (N : ℕ) : ℝ :=
  goldbachSingularC C2_twin N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2

end OnePlusA
