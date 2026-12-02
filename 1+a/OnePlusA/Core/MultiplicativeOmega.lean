import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic

/-!
# Prime Multiplicity `Ω(m)`

Ported from `k3/BuchstabSwitching/Core/MultiplicativeOmega.lean` into `OnePlusA`.
-/

namespace OnePlusA

/-- Number of prime factors of `m` counted with multiplicity (`Ω(m)`). -/
def omegaMult (m : ℕ) : ℕ :=
  m.primeFactorsList.length

@[simp]
theorem omegaMult_zero : omegaMult 0 = 0 := by
  simp [omegaMult]

@[simp]
theorem omegaMult_one : omegaMult 1 = 0 := by
  simp [omegaMult]

theorem omegaMult_prime {p : ℕ} (hp : p.Prime) : omegaMult p = 1 := by
  simp [omegaMult, Nat.primeFactorsList_prime hp]

theorem omegaMult_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    omegaMult (a * b) = omegaMult a + omegaMult b := by
  simp only [omegaMult]
  have hperm := Nat.perm_primeFactorsList_mul ha hb
  simpa using hperm.length_eq

theorem pow_omegaMult_le_of_prime_ge {m y : ℕ} (hm : 0 < m)
    (hy : ∀ p : ℕ, p.Prime → p ∣ m → y ≤ p) :
    y ^ omegaMult m ≤ m := by
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm.ne'
  have hlen : m.primeFactorsList.length = omegaMult m := rfl
  have hle : ∀ p ∈ m.primeFactorsList, y ≤ p := fun p hp =>
    hy p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
  have hlist : ∀ L : List ℕ, (∀ p ∈ L, y ≤ p) →
      (List.replicate L.length y).prod ≤ L.prod := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a l ih =>
      intro hL
      simp only [List.length_cons, List.replicate_succ, List.prod_cons]
      exact Nat.mul_le_mul (hL a List.mem_cons_self)
        (ih fun p hp => hL p (List.mem_cons_of_mem a hp))
  have hpow := hlist m.primeFactorsList hle
  rw [List.prod_replicate, hlen, hprod] at hpow
  exact hpow

end OnePlusA
