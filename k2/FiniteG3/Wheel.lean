import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Group.Nat.Even

/-!
# Unit base of the wheel modulus `30030` (`FiniteWheelUnitBase`)

For every even residue `a` modulo `30030` one of twelve fixed residues `r` coprime to `30030`
makes `a - r` coprime to `30030` as well.

Source: verified module `Conjectures.Goldbach.FiniteWheelUnitBase` of the crowd-sourced Goldbach
project `CGandGameEngineLearner/goldbach-proofs` (Apache License 2.0), task
`finite-wheel-unit-base`, contributed there by `HymnOfLight`
(https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/2657);
adapted to the FiniteG3 namespace. The finite-table framework is from RFC1
and the finite-range tasks of that project, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

namespace FiniteG3

private def residues : List ℕ := [17,19,23,181,29,37,41,43,31,47,53,67]

private def good (k : ℕ) : Bool :=
  residues.any (fun r => Nat.gcd r 30030 == 1 && Nat.gcd ((2*k+30030-r)%30030) 30030 == 1)

/-- Check the consecutive block of half-residues beginning at `start`. -/
private def block : ℕ → ℕ → Bool
  | 0, start => good start
  | d+1, start => block d start && block d (start + 2^d)

private theorem block_sound (d start : ℕ) (ok : block d start = true) :
    ∀ j < 2^d, good (start+j) = true := by
  induction d generalizing start with
  | zero =>
    intro j hj
    have : j = 0 := by simpa using hj
    simpa [this, block] using ok
  | succ d ih =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp ok
    intro j hj
    by_cases hjl : j < 2^d
    · exact ih start hl j hjl
    · have hlen : j - 2^d < 2^d := by rw [pow_succ] at hj; omega
      have hsum : start + 2^d + (j - 2^d) = start+j := by omega
      simpa [hsum] using ih (start + 2^d) hr (j - 2^d) hlen

private theorem checked : block 14 0 = true := by decide +kernel





/- From Conjectures.Goldbach.FiniteWheelUnitBase. -/
theorem finiteWheelUnitBase :
    ∀ a : ℕ, a < 30030 → Even a → ∃ r ∈ ({17,19,23,181,29,37,41,43,31,47,53,67} : Finset ℕ), Nat.Coprime r 30030 ∧ Nat.Coprime ((a+30030-r)%30030) 30030 := by
  intro a ha he
  obtain ⟨k, hk⟩ := he
  have hbound : k < 2^14 := by change k < 16384; omega
  have hc := block_sound 14 0 checked k hbound
  simp only [Nat.zero_add] at hc
  unfold good at hc
  obtain ⟨r, hr, hp⟩ := List.any_eq_true.mp hc
  obtain ⟨hp₁, hp₂⟩ := Bool.and_eq_true_iff.mp hp
  refine ⟨r, ?_, eq_of_beq hp₁, ?_⟩
  · simpa [residues, List.mem_cons, Finset.mem_insert] using hr
  · have hh : a = 2*k := by omega
    simpa [hh, Nat.Coprime] using eq_of_beq hp₂

theorem small_prime_dvd {q : ℕ} (hq : q.Prime) (h : q < 17) : q ∣ 30030 := by
  have checked : ∀ q : Fin 17, q.val.Prime → q.val ∣ 30030 := by decide
  exact checked ⟨q, h⟩ hq

theorem wheel_coprime {q : ℕ} (hq : q.Prime) (h : 17 ≤ q) : q.Coprime 30030 := by
  apply hq.coprime_iff_not_dvd.mpr
  intro hd
  have he : (30030 : ℕ) = 2*3*5*7*11*13 := by decide
  rw [he] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with (((((h2 | h3) | h5) | h7) | h11) | h13)
  all_goals first
    | have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
    | have := Nat.le_of_dvd (by decide : 0 < 3) h3; omega
    | have := Nat.le_of_dvd (by decide : 0 < 5) h5; omega
    | have := Nat.le_of_dvd (by decide : 0 < 7) h7; omega
    | have := Nat.le_of_dvd (by decide : 0 < 11) h11; omega
    | have := Nat.le_of_dvd (by decide : 0 < 13) h13; omega

def candidate (b k : ℕ) : ℕ := b + 30030 * k

theorem residue_coprime {n p b m : ℕ} (hp : p ≤ n) (hb : b < m)
    (hmod : Nat.mod p m = b) (hcop : (Nat.mod (Nat.mod n m + m - b) m).Coprime m) :
    (n - p).Coprime m := by
  have ha : n ≡ Nat.mod n m + m [MOD m] := by
    have h₁ : n ≡ Nat.mod n m [MOD m] := (Nat.mod_mod n m).symm
    have h₂ : 0 ≡ m [MOD m] := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl m)).symm
    simpa using h₁.add h₂
  have hpb : p ≡ b [MOD m] := hmod.trans (Nat.mod_eq_of_lt hb).symm
  have h := ha.sub hp (by omega : b ≤ Nat.mod n m + m) hpb
  change Nat.mod (n - p) m = Nat.mod (Nat.mod n m + m - b) m at h
  change Nat.gcd (n - p) m = 1
  rw [Nat.gcd_comm, Nat.gcd_rec m (n - p)]
  change Nat.gcd (Nat.mod (n - p) m) m = 1
  rw [h]
  exact hcop

theorem rough_of_coprime {s m z : ℕ} (hs : s.Coprime m)
    (check : ∀ q : Fin z, q.val.Prime → q.val ∣ m) :
    ∀ q, q.Prime → q ∣ s → z ≤ q := by
  intro q hqp hqd
  by_contra! h
  exact hqp.ne_one (Nat.eq_one_of_dvd_coprimes hs hqd (check ⟨q, h⟩ hqp))

theorem candidate_rough {n b k : ℕ} (hb : b < 30030) (hp : candidate b k ≤ n)
    (hcop : (Nat.mod (Nat.mod n 30030 + 30030 - b) 30030).Coprime 30030) :
    ∀ q, q.Prime → q ∣ n - candidate b k → 17 ≤ q := by
  have hmod : Nat.mod (candidate b k) 30030 = b := by
    have hm : 30030 * k ≡ 0 [MOD 30030] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 30030 k)
    have h : candidate b k ≡ b [MOD 30030] := by
      have h' := hm.add_left b
      rwa [Nat.add_zero, ← candidate] at h'
    change Nat.mod (candidate b k) 30030 = Nat.mod b 30030 at h
    exact h.trans (Nat.mod_eq_of_lt hb)
  exact rough_of_coprime (residue_coprime hp hb hmod hcop)
    (fun q h => small_prime_dvd h q.isLt)

def bases : Finset ℕ := {17, 19, 23, 181, 29, 37, 41, 43, 31, 47, 53, 67}

theorem even_residue {n m : ℕ} (he : Even n) (hm : 2 ∣ m) :
    Even (Nat.mod n m) := by
  apply Nat.even_iff.mpr
  exact (Nat.mod_mod_of_dvd n hm).trans (Nat.even_iff.mp he)

theorem choose_base (n : ℕ) (he : Even n) :
    ∃ b ∈ bases, (Nat.mod (Nat.mod n 30030 + 30030 - b) 30030).Coprime 30030 := by
  obtain ⟨b, hb, _, hc⟩ := finiteWheelUnitBase
    (Nat.mod n 30030) (Nat.mod_lt _ (by decide)) (even_residue he (by decide))
  exact ⟨b, hb, hc⟩


end FiniteG3
