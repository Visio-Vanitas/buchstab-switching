import FiniteG3.RowSieve

/-!
# Segments of a wheel progression

A segment shifts the wheel base by its starting index. The seed positions
shift by the same amount modulo each divisor. A verified slice gives an
exact primality test on the corresponding part of the packed row.
The finite prime table framework comes from RFC1 and the finite-range tasks
of CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The segmented wheel certificate is contributed by SomeoneKong.
-/

namespace FiniteG3

def shiftSeed (lo : ℕ) (s : Seed) : Seed :=
  (s.1, (s.1 + s.2 - lo % s.1) % s.1)

theorem candidate_add (b lo i : ℕ) :
    candidate (candidate b lo) i = candidate b (lo + i) := by
  unfold candidate
  ring

private theorem shiftSeed_ok {b lo : ℕ} {s : Seed} (h : seedOK b s = true) :
    seedOK (candidate b lo) (shiftSeed lo s) = true := by
  obtain ⟨q, t⟩ := s
  simp only [seedOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hq, _⟩, hz⟩ := h
  have hmod := Nat.mod_lt lo (by omega : 0 < q)
  have ha : lo ≡ lo % q [MOD q] := (Nat.mod_mod _ _).symm
  have ht : (q + t - lo % q) % q ≡ q + t - lo % q [MOD q] := Nat.mod_mod _ _
  have he : lo % q + (q + t - lo % q) = q + t := by omega
  have hq0 : q ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hv : lo + (q + t - lo % q) % q ≡ t [MOD q] := calc
    _ ≡ lo % q + (q + t - lo % q) [MOD q] := ha.add ht
    _ = q + t := he
    _ ≡ t [MOD q] := by simpa only [Nat.zero_add] using hq0.add_right t
  have hcan := (hv.mul_left 30030).add_left b
  change candidate b (lo + (q + t - lo % q) % q) % q = candidate b t % q at hcan
  have hpos : 0 < q := by omega
  simp only [seedOK, shiftSeed, candidate_add, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨decide_eq_true hq, decide_eq_true (Nat.mod_lt _ hpos)⟩, hcan.trans hz⟩

def shiftedSeeds (lo : ℕ) (blocks : List (List Seed)) : List (List Seed) :=
  blocks.map (List.map (shiftSeed lo))

theorem ValidBlocks.shift {b a z : ℕ} {ss : List (List Seed)}
    (h : ValidBlocks b a z ss) (lo : ℕ) :
    ValidBlocks (candidate b lo) a z (shiftedSeeds lo ss) := by
  constructor
  · intro q hp hl hu
    obtain ⟨xs, hx, s, hs, he⟩ := h.1 q hp hl hu
    exact ⟨xs.map (shiftSeed lo), List.mem_map_of_mem hx, shiftSeed lo s, List.mem_map_of_mem hs, he⟩
  · intro xs hx s hs
    obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hseed, hprime, hlo⟩ := h.2 ys hy t ht
    exact ⟨shiftSeed_ok hseed, hprime, hlo⟩

def slice (bits lo width : ℕ) : ℕ := (bits >>> lo) &&& lowBits width

def SliceValid (b bits lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → (bits.testBit i = true ↔ (candidate b i).Prime)

theorem SliceValid.join {b bits lo mid hi : ℕ}
    (a : SliceValid b bits lo mid) (z : SliceValid b bits mid hi) :
    SliceValid b bits lo hi := by
  intro i hlo hhi
  by_cases h : i < mid
  · exact a i hlo h
  · exact z i (by omega) hhi

theorem slice_of_check {b bits lo hi limit : ℕ} {ss : List (List Seed)}
    (hb : 2 ≤ b) (hcop : b.Coprime 30030)
    (hlim : candidate (candidate b lo) (hi - lo - 1) < limit ^ 2)
    (hvalid : ValidBlocks b 17 limit ss)
    (check : slice bits lo (hi-lo) = rowSieve (candidate b lo) (hi-lo) (shiftedSeeds lo ss)) :
    SliceValid b bits lo hi := by
  intro i hlo hhi
  have hbase : 2 ≤ candidate b lo := by unfold candidate; omega
  have hbaseC : (candidate b lo).Coprime 30030 :=
    (Nat.coprime_add_mul_left_left b 30030 lo).mpr hcop
  have spec := rowSieve_exact hbase hbaseC hlim (hvalid.shift lo) (i - lo)
  rw [← check] at spec
  simpa [slice, Nat.testBit_shiftRight, testBit_lowBits, show i - lo < hi - lo by omega,
    Nat.sub_add_cancel hlo, candidate_add, Nat.add_sub_of_le hlo] using spec

theorem padding_of_shift {bits width i : ℕ} (h : bits >>> width = 0) (hi : width ≤ i) :
    bits.testBit i = false := by
  have he := congrArg (fun b : ℕ => b.testBit (i - width)) h
  simpa only [Nat.testBit_shiftRight, Nat.add_comm width, Nat.sub_add_cancel hi,
    Nat.zero_testBit] using he

end FiniteG3
