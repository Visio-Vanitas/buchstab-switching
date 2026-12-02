import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Type-II Dispersion Gluing (`249/448`) & Well-Factorable Predicates
-/

namespace OnePlusA

/-- `Assing–Blomer–Li (2021) Theorem 6` (`S = 1`, `q₀ = 1`) Type-II conditions with `ϑ_KS = 7/32`
at `Q₁ = x^ν`, `Q₂ = x^{θ - ν}` (`R = 1`): `(A1) 2ν + (θ - ν) ≤ 1`, `(A2) 7/32 + 2ν + 5(θ - ν) ≤ 2`,
`(A3) 3ν + 4(θ - ν) ≤ 2`. -/
def ABLS1Valid (θ ν : ℚ) : Prop :=
  2 * ν + (θ - ν) ≤ 1 ∧
  7 / 32 + 2 * ν + 5 * (θ - ν) ≤ 2 ∧
  3 * ν + 4 * (θ - ν) ≤ 2

/-- `Theorem 1.4-Goldbach` moving-residue Type-II conditions `(T2-Gold)` and `(T3-ABL)` at
`N = x^{1/2}`, `Q = x^ν`, `R = x^{θ - ν}`. -/
def Thm14GoldValid (θ ν : ℚ) : Prop :=
  ν / 2 + ν / 2 + 4 * (θ - ν) ≤ 57 / 64 ∧
  ν + ν / 2 + (5 / 2) * (θ - ν) ≤ 1

/-- Complete well-factorable coverage on `[1/3, 1/2]` via `ABL (S = 1)` + `Theorem 1.4-Goldbach`. -/
def GluedTypeIIValid (θ : ℚ) : Prop :=
  ∀ ν : ℚ, 1 / 3 ≤ ν → ν ≤ 1 / 2 →
    (ν ≤ 199 / 448 ∧ ABLS1Valid θ ν) ∨ (199 / 448 ≤ ν ∧ Thm14GoldValid θ ν)

/-- Inductively specified well-factorable sieve weights `c₁, ..., c_k` satisfying
`acc + c₁ + ... + c_{j-1} + 2 * c_j ≤ cap` at every step `j`. -/
def WellFactorableSteps (cap acc : ℚ) : List ℚ → Prop
  | [] => acc ≤ cap
  | c :: cs => 0 ≤ c ∧ acc + 2 * c ≤ cap ∧ WellFactorableSteps cap (acc + c) cs

end OnePlusA
