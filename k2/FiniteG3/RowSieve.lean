import FiniteG3.Sieve
import FiniteG3.Wheel

/-!
# Sieve on the wheel progressions

Each seed identifies a residue class of indices divisible by a small prime.
The marking rule retains the divisor itself if it belongs to the progression.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
Affine trial residues follow the offline RFC1 certificate FiniteRoughFourFourteen.
The exact wheel sieve and finite 1 + 3 certificate are contributed by SomeoneKong.
-/

namespace FiniteG3

abbrev Seed := ℕ × ℕ

def seedOK (b : ℕ) (s : Seed) : Bool :=
  decide (2 ≤ s.1) && decide (s.2 < s.1) && (candidate b s.2 % s.1 == 0)

private def first (b : ℕ) (s : Seed) : ℕ :=
  if candidate b s.2 == s.1 then s.2 + s.1 else s.2

private def crossRow (b width : ℕ) (s : Seed) : ℕ :=
  period width s.1 (first b s)

private theorem crossRow_spec {b width i : ℕ} {s : Seed} (hb : 2 ≤ b) (hi : i < width) (hs : seedOK b s = true)
    (hsC : s.1.Coprime 30030) :
    (crossRow b width s).testBit i = true ↔ s.1 ∣ candidate b i ∧ s.1 ≠ candidate b i := by
  obtain ⟨q, t⟩ := s
  simp only [seedOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  obtain ⟨⟨hq, ht⟩, hz⟩ := hs
  let f := first b (q,t)
  change (period width q f).testBit i = true ↔ q ∣ candidate b i ∧ q ≠ candidate b i
  have hf : f = if candidate b t = q then t + q else t := by simp [f, first, beq_iff_eq]
  have hpos : 0 < q := by omega
  rw [period_spec hi hpos]
  have htD := Nat.dvd_of_mod_eq_zero hz
  constructor
  · rintro ⟨j, rfl⟩
    have he : ∃ j', f + q * j = t + q * j' := by
      rw [hf]
      split
      · exact ⟨1 + j, by rw [Nat.mul_add, mul_one]; omega⟩
      · exact ⟨j, rfl⟩
    obtain ⟨j', he⟩ := he
    refine ⟨?_, ?_⟩
    · rw [he, show candidate b (t + q * j') = candidate b t + q * (30030 * j') by
        unfold candidate; ring]
      exact Nat.dvd_add htD (dvd_mul_right _ _)
    · intro hn
      have hle : t ≤ f + q * j := by rw [hf]; split <;> omega
      have hm := Nat.mul_le_mul_left 30030 hle
      by_cases h : candidate b t = q
      · rw [hf, ite_eq_left h] at hn
        have hgt : t < t + q + q * j := by omega
        have hstrict := Nat.mul_lt_mul_of_pos_left hgt (by decide : 0 < 30030)
        unfold candidate at h hn
        omega
      · have hp : 0 < candidate b t := by unfold candidate; omega
        have hmin := Nat.le_of_dvd hp htD
        have hmono : candidate b t ≤ candidate b (f + q * j) :=
          Nat.add_le_add_left hm b
        have heq : candidate b t = q := Nat.le_antisymm (hmono.trans_eq hn.symm) hmin
        exact h heq
  · rintro ⟨hd, hne⟩
    have hs : candidate b i ≡ candidate b t [MOD q] :=
      (Nat.mod_eq_zero_of_dvd hd).trans hz.symm
    have hit : i ≡ t [MOD q] :=
      Nat.ModEq.cancel_left_of_coprime hsC (Nat.ModEq.add_left_cancel' b hs)
    change i % q = t % q at hit
    rw [Nat.mod_eq_of_lt ht] at hit
    have hrep : t + q * (i / q) = i := by
      rw [← hit, Nat.mod_add_div]
    rw [hf]
    by_cases h : candidate b t = q
    · rw [ite_eq_left h]
      have hj : 1 ≤ i / q := by
        by_cases h0 : i / q = 0
        · have he : i = t := by simpa [h0] using hrep.symm
          exact (hne (he ▸ h).symm).elim
        · exact Nat.pos_of_ne_zero h0
      refine ⟨i / q - 1, ?_⟩
      rw [Nat.mul_sub_left_distrib, mul_one]
      have hmul := Nat.mul_le_mul_left q hj
      omega
    · exact ⟨i / q, by simpa [h] using hrep.symm⟩

def rowCrossed (b width : ℕ) (acc : ℕ) (ss : List Seed) : ℕ :=
  ss.foldl (fun a s => a ||| crossRow b width s) acc

def rowSieve (b width : ℕ) (blocks : List (List Seed)) : ℕ :=
  let mask := lowBits width
  let crossed := blocks.foldl (rowCrossed b width) 0
  mask ^^^ (crossed &&& mask)

private theorem blocks_spec (b width : ℕ) (blocks : List (List Seed)) (acc i : ℕ) :
    (blocks.foldl (rowCrossed b width) acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ ss ∈ blocks, ∃ s ∈ ss, (crossRow b width s).testBit i = true := by
  induction blocks generalizing acc with
  | nil => simp
  | cons ss blocks ih =>
    rw [List.foldl_cons, ih, rowCrossed, fold_or_spec]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | ⟨s, hmem, hx⟩) | ⟨ss', hmem, s, hs, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨ss, Or.inl rfl, s, hmem, hx⟩
      · exact Or.inr ⟨ss', Or.inr hmem, s, hs, hx⟩
    · rintro (h | ⟨ss', (rfl | hmem), s, hs, hx⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨s, hs, hx⟩)
      · exact Or.inr ⟨ss', hmem, s, hs, hx⟩

def ValidSeeds (b lo hi : ℕ) (ss : List Seed) : Prop :=
  (∀ q, q.Prime → lo ≤ q → q < hi → ∃ s ∈ ss, s.1 = q) ∧
    ∀ s ∈ ss, seedOK b s = true ∧ s.1.Prime ∧ 17 ≤ s.1

theorem validSeeds_of_eq {b lo hi : ℕ} {ss : List Seed} {qs : List ℕ}
    (hlo : 17 ≤ lo) (hh : lo ≤ hi)
    (hr : (qs.all fun q => lo ≤ q && q < hi) = true)
    (hs : (ss.all (seedOK b)) = true)
    (hq : ss.map Prod.fst = qs)
    (hqs : codes (qs.map (fun q => q - lo)) = segment lo (hi - lo) (denseBase hi)) :
    ValidSeeds b lo hi ss := by
  have hqr (q : ℕ) (hm : q ∈ qs) : lo ≤ q ∧ q < hi := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.mp hr q hm
  have hbase (q : ℕ) (_ : q.Prime) (hq : q * q < hi) : q ∈ denseBase hi :=
    denseBase_complete hq.le
  constructor
  · intro q hp hl hu
    apply List.mem_map.mp
    rw [hq]
    exact listed hqs (fun q h => (hqr q h).1) hbase hl hu hp 
  · intro s hsm
    have hm : s.1 ∈ qs := hq ▸ List.mem_map_of_mem hsm
    obtain ⟨hl, hu⟩ := hqr s.1 hm
    have hb := (codes_spec (qs.map (fun q => q - lo)) (s.1 - lo)).2 (List.mem_map_of_mem hm)
    rw [hqs] at hb
    have hp := ((segment_spec (fun q h hq => hbase q h (by omega))).1 hb).2
    exact ⟨List.all_eq_true.mp hs s hsm, by simpa [Nat.add_sub_of_le hl] using hp, hlo.trans hl⟩

def ValidBlocks (b lo hi : ℕ) (blocks : List (List Seed)) : Prop :=
  (∀ q, q.Prime → lo ≤ q → q < hi → ∃ ss ∈ blocks, ∃ s ∈ ss, s.1 = q) ∧
    ∀ ss ∈ blocks, ∀ s ∈ ss, seedOK b s = true ∧ s.1.Prime ∧ 17 ≤ s.1

theorem ValidSeeds.block {b lo hi : ℕ} {ss : List Seed} (h : ValidSeeds b lo hi ss) :
    ValidBlocks b lo hi [ss] := by
  refine ⟨?_, ?_⟩
  · intro q hp hl hu
    exact ⟨ss, by simp, h.1 q hp hl hu⟩
  · intro xs hx
    have he := List.mem_singleton.mp hx
    subst xs
    exact h.2

theorem ValidBlocks.join {b lo mid hi : ℕ} {xs ys : List (List Seed)}
    (hx : ValidBlocks b lo mid xs) (hy : ValidBlocks b mid hi ys) :
    ValidBlocks b lo hi (xs ++ ys) := by
  constructor
  · intro q hp hl hu
    by_cases hm : q < mid
    · obtain ⟨ss, hss, ht⟩ := hx.1 q hp hl hm
      exact ⟨ss, List.mem_append_left _ hss, ht⟩
    · obtain ⟨ss, hss, ht⟩ := hy.1 q hp (by omega) hu
      exact ⟨ss, List.mem_append_right _ hss, ht⟩
  · intro ss hss
    exact (List.mem_append.mp hss).elim (hx.2 ss) (hy.2 ss)

theorem rowSieve_padding {b width i : ℕ} {blocks : List (List Seed)} (hi : width ≤ i) :
    (rowSieve b width blocks).testBit i = false := by
  simp [rowSieve, testBit_lowBits, Nat.not_lt.mpr hi]

theorem rowSieve_spec {b width i : ℕ} {blocks : List (List Seed)}
    (hb : 2 ≤ b) (hcop : b.Coprime 30030)
    (hs : ∀ ss ∈ blocks, ∀ s ∈ ss, seedOK b s = true ∧ s.1.Prime ∧ 17 ≤ s.1)
    (hcomplete : i < width → ∀ q, q.Prime → 17 ≤ q → q^2 ≤ candidate b i →
      ∃ ss ∈ blocks, ∃ s ∈ ss, s.1 = q) :
    (rowSieve b width blocks).testBit i = true ↔ i < width ∧ (candidate b i).Prime := by
  by_cases hi : i < width
  · have hm : (lowBits width).testBit i = true := by simp [testBit_lowBits, hi]
    simp only [rowSieve, Nat.testBit_xor, Nat.testBit_and, hm,
      Bool.and_true, Bool.true_xor, Bool.not_eq_true', hi, true_and]
    constructor
    · intro hclear
      by_contra hnp
      let q := (candidate b i).minFac
      have hc2 : 2 ≤ candidate b i := by unfold candidate; omega
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqd : q ∣ candidate b i := Nat.minFac_dvd _
      have hq2 : q ^ 2 ≤ candidate b i := Nat.minFac_sq_le_self (by omega) hnp
      have hq17 : 17 ≤ q := by
        by_contra! h
        have hc : (candidate b i).Coprime 30030 :=
          (Nat.coprime_add_mul_left_left b 30030 i).mpr hcop
        exact hq.ne_one (Nat.eq_one_of_dvd_coprimes hc hqd (small_prime_dvd hq h))
      obtain ⟨ss, hss, s, hsm, he⟩ := hcomplete hi q hq hq17 hq2
      have hx := crossRow_spec hb hi (hs ss hss s hsm).1
        (wheel_coprime (hs ss hss s hsm).2.1 (hs ss hss s hsm).2.2)
      have hnq : s.1 ≠ candidate b i := fun eq => hnp (eq ▸ (hs ss hss s hsm).2.1)
      have hmark := (blocks_spec b width blocks 0 i).2
        (Or.inr ⟨ss, hss, s, hsm, hx.mpr ⟨he.symm ▸ hqd, hnq⟩⟩)
      rw [hmark] at hclear
      contradiction
    · intro hp
      apply Bool.eq_false_iff.mpr
      intro hmark
      obtain ⟨ss, hss, s, hsm, hx⟩ := ((blocks_spec b width blocks 0 i).mp hmark).resolve_left (by simp)
      obtain ⟨hso, hsp, hsl⟩ := hs ss hss s hsm
      obtain ⟨hd, hn⟩ := (crossRow_spec hb hi hso (wheel_coprime hsp hsl)).mp hx
      exact (Nat.dvd_prime hp).mp hd |>.elim hsp.ne_one hn
  · simp [rowSieve_padding (Nat.le_of_not_gt hi), hi]

theorem rowSieve_exact {b width limit : ℕ} {blocks : List (List Seed)}
    (hb : 2 ≤ b) (hcop : b.Coprime 30030)
    (hlimit : b + 30030 * (width - 1) < limit ^ 2)
    (valid : ValidBlocks b 17 limit blocks) (i : ℕ) :
    (rowSieve b width blocks).testBit i = true ↔ i < width ∧ (candidate b i).Prime := by
  apply rowSieve_spec hb hcop valid.2
  intro hi q hp hq hsq
  apply valid.1 q hp hq
  by_contra! hn
  have hm := Nat.pow_le_pow_left hn 2
  have hc := Nat.mul_le_mul_left 30030 (show i ≤ width - 1 by omega)
  unfold candidate at hsq
  omega

end FiniteG3
