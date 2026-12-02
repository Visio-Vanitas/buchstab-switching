import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Pure-Integer / Exact-Rational Certificate Record Types for `X34`

Defines `WuPairCert`, `D1aTargetCert`, `expPoly12`, `wuSign`, and `WuPairCert.valid`.
-/

namespace OnePlusA

/-- Exact degree-12 Taylor polynomial lower bound for `exp(x)` when `x ≥ 0`. -/
def expPoly12 (x : ℚ) : ℚ :=
  ∑ k ∈ Finset.range 13, x ^ k / ((k.factorial : ℕ) : ℚ)

/-- Exact signed coefficient pattern of `Wu (2008) Lemma 2.2`:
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

/-- Exact certified 15-term `Wu` sieve parameter & outward-rounded `10^9`-scaled bounds. -/
structure WuPairCert where
  k1_num : ℕ
  k1_den : ℕ
  k2_num : ℕ
  k2_den : ℕ
  terms_num : Fin 15 → ℕ
  four_d12_num : ℕ
  d12_num : ℕ
  den : ℕ
  deriving Repr

def WuPairCert.k1 (c : WuPairCert) : ℚ := (c.k1_num : ℚ) / (c.k1_den : ℚ)
def WuPairCert.k2 (c : WuPairCert) : ℚ := (c.k2_num : ℚ) / (c.k2_den : ℚ)
def WuPairCert.term (c : WuPairCert) (i : Fin 15) : ℚ := (c.terms_num i : ℚ) / (c.den : ℚ)
def WuPairCert.four_d12_lb (c : WuPairCert) : ℚ := (c.four_d12_num : ℚ) / (c.den : ℚ)
def WuPairCert.d12_lb (c : WuPairCert) : ℚ := (c.d12_num : ℚ) / (c.den : ℚ)

/-- Pure-`ℕ` decidable check of Wu admissibility + `∑ wuSign(i)*terms_num(i) ≥ four_d12_num ≥ 4*d12_num`. -/
def WuPairCert.valid (c : WuPairCert) : Bool :=
  decide (0 < c.k1_den) &&
  decide (0 < c.k2_den) &&
  decide (0 < c.den) &&
  decide (c.k1_den ≤ 18 * c.k1_num) &&
  decide (c.k1_num * c.k2_den < c.k2_num * c.k1_den) &&
  decide (6 * c.k1_num * c.k2_den + 2 * c.k2_num * c.k1_den < c.k1_den * c.k2_den) &&
  decide (18 * c.k1_num * c.k2_den < c.k1_den * c.k2_den + 6 * c.k2_num * c.k1_den) &&
  decide (128 * c.k2_num < 25 * c.k2_den) &&
  decide (25 * c.k1_den + 384 * c.k1_num < 64 * c.k1_den) &&
  decide (c.k1_den < 18 * c.k1_num) &&
  decide (4 * c.d12_num ≤ c.four_d12_num) &&
  decide ((c.four_d12_num : ℤ) ≤ ∑ i : Fin 15, wuSign i * (c.terms_num i : ℤ))

/-- Certified `D_{1,a}` reduction inequality via `expPoly12`. -/
structure D1aTargetCert where
  d12 : ℚ
  k_hi : ℚ
  a : ℚ
  eps : ℚ
  log_hi : ℚ
  margin : ℚ
  astar_hi : ℚ

def D1aTargetCert.tau (t : D1aTargetCert) : ℚ := (t.a - 1) / t.a - t.eps

/-- Rational validity conditions for `D1aTargetCert`. -/
def D1aTargetCert.valid (t : D1aTargetCert) : Prop :=
  0 < t.k_hi ∧
  (3 / 2 : ℚ) < t.a ∧ t.a < 2 ∧
  0 < t.eps ∧ t.eps < 1 / 10 ∧ t.eps < (t.a - 1) / (3 * t.a) ∧
  (1 / 3 : ℚ) < t.tau ∧ t.tau < 1 / 2 ∧
  0 ≤ t.log_hi ∧
  (1 - t.tau) / t.tau ≤ expPoly12 t.log_hi ∧
  0 < t.margin ∧
  t.margin + (t.k_hi + 9 * t.eps) * t.log_hi < t.d12 ∧
  0 ≤ t.d12 / t.k_hi ∧ 1 < t.astar_hi ∧
  1 / (t.astar_hi - 1) ≤ expPoly12 (t.d12 / t.k_hi)

end OnePlusA
