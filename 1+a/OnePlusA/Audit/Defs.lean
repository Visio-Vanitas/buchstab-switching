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

/-- Strictly increasing rational list predicate. -/
def StrictlyIncreasingRat : List ℚ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && StrictlyIncreasingRat (b :: rest)

/-- All elements in `xs` except `{a}` are `≥ z`. -/
def allOtherGe (xs : List ℚ) (excl : List ℚ) (z : ℚ) : Bool :=
  xs.all (fun y => decide (y ∈ excl) || decide (z ≤ y))

/-- All elements in `xs` except `excl` are `> p0`. -/
def allOtherGt (xs : List ℚ) (excl : List ℚ) (p0 : ℚ) : Bool :=
  xs.all (fun y => decide (y ∈ excl) || decide (p0 < y))

/-- Ordered pairs `(x1, x2)` with `x1 < x2` from `xs`. -/
def orderedPairs (xs : List ℚ) : List (ℚ × ℚ) :=
  xs.flatMap (fun x1 => (xs.filter (fun x2 => decide (x1 < x2))).map (fun x2 => (x1, x2)))

/-- Ordered 4-tuples `(x1, x2, x3, x4)` with `x1 < x2 < x3 < x4` from `xs`. -/
def orderedQuads (xs : List ℚ) : List (ℚ × ℚ × ℚ × ℚ) :=
  xs.flatMap fun x1 =>
    (xs.filter (fun x2 => decide (x1 < x2))).flatMap fun x2 =>
      (xs.filter (fun x3 => decide (x2 < x3))).flatMap fun x3 =>
        (xs.filter (fun x4 => decide (x3 < x4))).map fun x4 => (x1, x2, x3, x4)

/-- Verbatim evaluation of Wu (2008) `Lemma 2.2` (`eq. (2.2)`) right-hand side
on a prime-exponent list `xs` (`1 = ∑ x`), with Wu's buggy `ϒ₁₁` bound `x₄ < 1/2 - 2κ₁ - x₃`. -/
def wu2008WeightRHS (k1 k2 : ℚ) (xs : List ℚ) : ℤ :=
  let sig := 1 / 2 - 3 * k1
  let u1 : ℤ := if xs.all (fun x => decide (k1 ≤ x)) then 1 else 0
  let u2 : ℤ := if xs.all (fun x => decide (k2 ≤ x)) then 1 else 0
  let u3 : ℤ := (xs.filter (fun x => decide (k1 ≤ x) && decide (x < 1 / 3) && allOtherGe xs [x] k1)).length
  let u4 : ℤ := (xs.filter (fun x => decide (k1 ≤ x) && decide (x < sig) && allOtherGe xs [x] k1)).length
  let ps := orderedPairs xs
  let u5 : ℤ := (ps.filter (fun p => decide (k1 ≤ p.1) && decide (p.2 < k2) && allOtherGe xs [p.1, p.2] k1)).length
  let u6 : ℤ := (ps.filter (fun p => decide (k1 ≤ p.1) && decide (p.1 < k2) && decide (k2 ≤ p.2) && decide (p.2 < sig) && allOtherGe xs [p.1, p.2] k1)).length
  let u7 : ℤ := (ps.filter (fun p => decide (sig ≤ p.1) && decide (p.1 + 2 * p.2 < 1) && allOtherGt xs [p.1, p.2] p.2)).length
  let u8 : ℤ := (ps.filter (fun p => decide (k1 ≤ p.1) && decide (p.1 < 1 / 3) && decide (1 / 3 ≤ p.2) && decide (p.1 + 2 * p.2 < 1) && allOtherGt xs [p.1, p.2] p.2)).length
  let u9 : ℤ := (ps.filter (fun p => decide (k2 ≤ p.1) && decide (p.1 < sig) && decide (sig ≤ p.2) && decide (p.1 + 2 * p.2 < 1) && allOtherGe xs [p.1, p.2] ((1 - p.1 - p.2) / 2))).length
  let qs := orderedQuads xs
  let u10 : ℤ := (qs.filter (fun q => decide (k1 ≤ q.1) && decide (q.2.2.2 < k2) && allOtherGt xs [q.1, q.2.1, q.2.2.1, q.2.2.2] q.2.1)).length
  let u11 : ℤ := (qs.filter (fun q => decide (k1 ≤ q.1) && decide (q.2.2.1 < k2) && decide (k2 ≤ q.2.2.2) && decide (q.2.2.2 < 1 / 2 - 2 * k1 - q.2.2.1) && allOtherGt xs [q.1, q.2.1, q.2.2.1, q.2.2.2] q.2.1)).length
  3 * u1 + u2 - u3 - u4 + u5 + u6 - 2 * u7 - u8 - u9 - u10 - u11

/-- Repaired evaluation with `ϒ₁₁` bound `x₄ < σ` (`σ` general, e.g. `1/2 - 3κ₁` or `27/100`). -/
def wuRepairedWeightRHS (k1 k2 σ : ℚ) (xs : List ℚ) : ℤ :=
  let u1 : ℤ := if xs.all (fun x => decide (k1 ≤ x)) then 1 else 0
  let u2 : ℤ := if xs.all (fun x => decide (k2 ≤ x)) then 1 else 0
  let u3 : ℤ := (xs.filter (fun x => decide (k1 ≤ x) && decide (x < 1 / 3) && allOtherGe xs [x] k1)).length
  let u4 : ℤ := (xs.filter (fun x => decide (k1 ≤ x) && decide (x < σ) && allOtherGe xs [x] k1)).length
  let ps := orderedPairs xs
  let u5 : ℤ := (ps.filter (fun p => decide (k1 ≤ p.1) && decide (p.2 < k2) && allOtherGe xs [p.1, p.2] k1)).length
  let u6 : ℤ := (ps.filter (fun p => decide (k1 ≤ p.1) && decide (p.1 < k2) && decide (k2 ≤ p.2) && decide (p.2 < σ) && allOtherGe xs [p.1, p.2] k1)).length
  let u7 : ℤ := (ps.filter (fun p => decide (σ ≤ p.1) && decide (p.1 + 2 * p.2 < 1) && allOtherGt xs [p.1, p.2] p.2)).length
  let u8 : ℤ := (ps.filter (fun p => decide (k1 ≤ p.1) && decide (p.1 < 1 / 3) && decide (1 / 3 ≤ p.2) && decide (p.1 + 2 * p.2 < 1) && allOtherGt xs [p.1, p.2] p.2)).length
  let u9 : ℤ := (ps.filter (fun p => decide (k2 ≤ p.1) && decide (p.1 < σ) && decide (σ ≤ p.2) && decide (p.1 + 2 * p.2 < 1) && allOtherGe xs [p.1, p.2] ((1 - p.1 - p.2) / 2))).length
  let qs := orderedQuads xs
  let u10 : ℤ := (qs.filter (fun q => decide (k1 ≤ q.1) && decide (q.2.2.2 < k2) && allOtherGt xs [q.1, q.2.1, q.2.2.1, q.2.2.2] q.2.1)).length
  let u11 : ℤ := (qs.filter (fun q => decide (k1 ≤ q.1) && decide (q.2.2.1 < k2) && decide (k2 ≤ q.2.2.2) && decide (q.2.2.2 < σ) && allOtherGt xs [q.1, q.2.1, q.2.2.1, q.2.2.2] q.2.1)).length
  3 * u1 + u2 - u3 - u4 + u5 + u6 - 2 * u7 - u8 - u9 - u10 - u11

def wuCexPairB : List ℚ := [17 / 200, 19 / 200, 7 / 50, 51 / 200, 17 / 40]
def wuCexPairA : List ℚ := [9 / 100, 1 / 10, 7 / 50, 23 / 100, 11 / 25]

end OnePlusA
