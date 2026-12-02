import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# Core Goldbach / Chen Set-Counting, Wu Weighted Sieve & Main-Scale Definitions
-/

namespace OnePlusA

open scoped ArithmeticFunction.Omega

/-- Exact signed coefficient pattern of the 15-term Wu weighted sieve:
`[+3, +1, -2, -1, -1, -1, -1, +1, +1, +1, -2, -1, -1, -1, -1]`. -/
def wuSign : Fin 15 → ℤ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -2
  | ⟨3, _⟩ => -1
  | ⟨4, _⟩ => -1
  | ⟨5, _⟩ => -1
  | ⟨6, _⟩ => -1
  | ⟨7, _⟩ => 1
  | ⟨8, _⟩ => 1
  | ⟨9, _⟩ => 1
  | ⟨10, _⟩ => -2
  | ⟨11, _⟩ => -1
  | ⟨12, _⟩ => -1
  | ⟨13, _⟩ => -1
  | ⟨14, _⟩ => -1

/-- Admissibility conditions for the generalized 3-parameter repaired Wu 15-term weighted sieve.
Satisfied by Triple C `(1/12, 11/80, 27/100)`, Pair B `(2/25, 5/32, 13/50)`,
and Pair A `(100/1149, 50/309, 183/766)`. -/
def Wu3Admissible (k1 k2 σ : ℚ) : Prop :=
  1 / 18 ≤ k1 ∧ k1 ≤ 1 / 6 ∧ k1 < k2 ∧ k2 < 25 / 128 ∧
  25 / 128 < σ ∧ σ < 1 / 3 ∧ 1 / 3 ≤ k2 + σ

/-- `siftGe z q` holds iff every prime factor of `q` is at least `z` (i.e. `(q, ∏_{p < z} p) = 1`). -/
def siftGe (z : ℝ) (q : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ q → z ≤ (p : ℝ)

/-- `siftGtNat p0 q` holds iff every prime factor of `q` is strictly greater than `p0`. -/
def siftGtNat (p0 q : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ q → p0 < p

/-- Shifted prime set `{p < N | p.Prime ∧ Nat.Coprime (N - p) N}`. -/
def coprimeShiftedPrimes (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => p.Prime ∧ Nat.Coprime (N - p) N)

/-- Concrete sifted prime-divisor count `wuTerm3 k1 k2 σ N i m` for each of the 15 terms
of the repaired Wu weighted sieve on `m` (`0 ≤ i < 15`, with term `14` repaired to `p₄ < N^σ`). -/
noncomputable def wuTerm3 (k1 k2 σ : ℚ) (N : ℕ) : Fin 15 → ℕ → ℕ
  | ⟨0, _⟩, m =>
      @ite ℕ (siftGe ((N : ℝ) ^ (k1 : ℝ)) m) (Classical.propDecidable _) 1 0
  | ⟨1, _⟩, m =>
      @ite ℕ (siftGe ((N : ℝ) ^ (k2 : ℝ)) m) (Classical.propDecidable _) 1 0
  | ⟨2, _⟩, m =>
      (@Finset.filter ℕ
        (fun p => ((N : ℝ) ^ (k1 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ ((25 : ℝ) / 128) ∧
          siftGe ((N : ℝ) ^ (k1 : ℝ)) (m / p))
        (Classical.decPred _) m.primeFactors).card
  | ⟨3, _⟩, m =>
      (@Finset.filter ℕ
        (fun p => ((N : ℝ) ^ ((25 : ℝ) / 128)) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4) ∧
          siftGe ((N : ℝ) ^ (k1 : ℝ)) (m / p))
        (Classical.decPred _) m.primeFactors).card
  | ⟨4, _⟩, m =>
      (@Finset.filter ℕ
        (fun p => ((N : ℝ) ^ ((1 : ℝ) / 4)) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ ((57 : ℝ) / 224) ∧
          siftGe ((N : ℝ) ^ (k1 : ℝ)) (m / p))
        (Classical.decPred _) m.primeFactors).card
  | ⟨5, _⟩, m =>
      (@Finset.filter ℕ
        (fun p => ((N : ℝ) ^ ((57 : ℝ) / 224)) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧
          siftGe ((N : ℝ) ^ (k1 : ℝ)) (m / p))
        (Classical.decPred _) m.primeFactors).card
  | ⟨6, _⟩, m =>
      (@Finset.filter ℕ
        (fun p => ((N : ℝ) ^ ((25 : ℝ) / 128)) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (σ : ℝ) ∧
          siftGe ((N : ℝ) ^ (k1 : ℝ)) (m / p))
        (Classical.decPred _) m.primeFactors).card
  | ⟨7, _⟩, m =>
      (@Finset.filter (ℕ × ℕ)
        (fun pq => ((N : ℝ) ^ (k1 : ℝ)) ≤ (pq.1 : ℝ) ∧ pq.1 < pq.2 ∧
          (pq.2 : ℝ) < (N : ℝ) ^ (k2 : ℝ) ∧ siftGe ((N : ℝ) ^ (k1 : ℝ)) (m / (pq.1 * pq.2)))
        (Classical.decPred _) (m.primeFactors ×ˢ m.primeFactors)).card
  | ⟨8, _⟩, m =>
      (@Finset.filter (ℕ × ℕ)
        (fun pq => ((N : ℝ) ^ (k1 : ℝ)) ≤ (pq.1 : ℝ) ∧ (pq.1 : ℝ) < (N : ℝ) ^ (k2 : ℝ) ∧
          ((N : ℝ) ^ (k2 : ℝ)) ≤ (pq.2 : ℝ) ∧ (pq.2 : ℝ) < (N : ℝ) ^ ((25 : ℝ) / 128) ∧
          siftGe ((N : ℝ) ^ (k1 : ℝ)) (m / (pq.1 * pq.2)))
        (Classical.decPred _) (m.primeFactors ×ˢ m.primeFactors)).card
  | ⟨9, _⟩, m =>
      (@Finset.filter (ℕ × ℕ)
        (fun pq => ((N : ℝ) ^ (k1 : ℝ)) ≤ (pq.1 : ℝ) ∧ (pq.1 : ℝ) < (N : ℝ) ^ (k2 : ℝ) ∧
          ((N : ℝ) ^ ((25 : ℝ) / 128)) ≤ (pq.2 : ℝ) ∧ (pq.2 : ℝ) < (N : ℝ) ^ (σ : ℝ) ∧
          siftGe ((N : ℝ) ^ (k1 : ℝ)) (m / (pq.1 * pq.2)))
        (Classical.decPred _) (m.primeFactors ×ˢ m.primeFactors)).card
  | ⟨10, _⟩, m =>
      (@Finset.filter (ℕ × ℕ)
        (fun pq => ((N : ℝ) ^ (σ : ℝ)) ≤ (pq.1 : ℝ) ∧ pq.1 < pq.2 ∧
          pq.1 * pq.2 ^ 2 < N ∧ siftGtNat pq.2 (m / (pq.1 * pq.2)))
        (Classical.decPred _) (m.primeFactors ×ˢ m.primeFactors)).card
  | ⟨11, _⟩, m =>
      (@Finset.filter (ℕ × ℕ)
        (fun pq => ((N : ℝ) ^ (k1 : ℝ)) ≤ (pq.1 : ℝ) ∧ (pq.1 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧
          ((N : ℝ) ^ ((1 : ℝ) / 3)) ≤ (pq.2 : ℝ) ∧ pq.1 * pq.2 ^ 2 < N ∧
          siftGtNat pq.2 (m / (pq.1 * pq.2)))
        (Classical.decPred _) (m.primeFactors ×ˢ m.primeFactors)).card
  | ⟨12, _⟩, m =>
      (@Finset.filter (ℕ × ℕ)
        (fun pq => ((N : ℝ) ^ (k2 : ℝ)) ≤ (pq.1 : ℝ) ∧ (pq.1 : ℝ) < (N : ℝ) ^ (σ : ℝ) ∧
          ((N : ℝ) ^ (σ : ℝ)) ≤ (pq.2 : ℝ) ∧ pq.1 * pq.2 ^ 2 < N ∧
          siftGe (Real.sqrt ((N : ℝ) / ((pq.1 : ℝ) * (pq.2 : ℝ)))) (m / (pq.1 * pq.2)))
        (Classical.decPred _) (m.primeFactors ×ˢ m.primeFactors)).card
  | ⟨13, _⟩, m =>
      (@Finset.filter ((ℕ × ℕ) × (ℕ × ℕ))
        (fun q => ((N : ℝ) ^ (k1 : ℝ)) ≤ (q.1.1 : ℝ) ∧ q.1.1 < q.1.2 ∧
          q.1.2 < q.2.1 ∧ q.2.1 < q.2.2 ∧ (q.2.2 : ℝ) < (N : ℝ) ^ (k2 : ℝ) ∧
          siftGtNat q.1.2 (m / (q.1.1 * q.1.2 * q.2.1 * q.2.2)))
        (Classical.decPred _) ((m.primeFactors ×ˢ m.primeFactors) ×ˢ (m.primeFactors ×ˢ m.primeFactors))).card
  | ⟨14, _⟩, m =>
      (@Finset.filter ((ℕ × ℕ) × (ℕ × ℕ))
        (fun q => ((N : ℝ) ^ (k1 : ℝ)) ≤ (q.1.1 : ℝ) ∧ q.1.1 < q.1.2 ∧
          q.1.2 < q.2.1 ∧ q.2.1 < (N : ℝ) ^ (k2 : ℝ) ∧ ((N : ℝ) ^ (k2 : ℝ)) ≤ (q.2.2 : ℝ) ∧
          (q.2.2 : ℝ) < (N : ℝ) ^ (σ : ℝ) ∧
          siftGtNat q.1.2 (m / (q.1.1 * q.1.2 * q.2.1 * q.2.2)))
        (Classical.decPred _) ((m.primeFactors ×ˢ m.primeFactors) ×ˢ (m.primeFactors ×ˢ m.primeFactors))).card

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
