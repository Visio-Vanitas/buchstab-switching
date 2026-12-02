import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Counterexample Definitions for `arXiv:2405.05727v4 Lemma 2.1(iii)`
-/

namespace OnePlusA

/-- Claimed level formula in `arXiv:2405.05727v4 Lemma 2.1(iii)` on `[u_0, 25/128]`. -/
def runboLiClaimedLevel (t₁ u : ℚ) : ℚ :=
  (1 + t₁ + u) / 2

/-- Lower endpoint `2θ - 1` of the `Lichtman3 Lemma 6.3` critical interval. -/
def criticalIntervalLo (θ : ℚ) : ℚ := 2 * θ - 1

/-- Upper endpoint `(57 - 64θ)/96` of the `Lichtman3 Lemma 6.3` critical interval. -/
def criticalIntervalHi (θ : ℚ) : ℚ := (57 - 64 * θ) / 96

/-- Exact `2^n` subset-sum enumeration of a rational list. -/
def subsetSums : List ℚ → List ℚ
  | [] => [0]
  | x :: xs =>
    let tail := subsetSums xs
    tail ++ tail.map (x + ·)

/-- All `D_k^well(θ)` inequalities `t_1 + ... + t_{j-1} + 2 * t_j < θ`. -/
def dWellStrictList (θ acc : ℚ) : List ℚ → Prop
  | [] => True
  | t :: ts => acc + 2 * t < θ ∧ dWellStrictList θ (acc + t) ts

/-- Explicit 7-prime tuple `(21/200, (69/1000)^6)` from `X34` §4.4 Failure Entry 1. -/
def cexTuple : List ℚ :=
  [21 / 200, 69 / 1000, 69 / 1000, 69 / 1000, 69 / 1000, 69 / 1000, 69 / 1000]

end OnePlusA
