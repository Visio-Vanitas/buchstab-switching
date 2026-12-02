import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Generic covering lemma for the ray

A ray segment is a pair `(L1, Λ)` of rationals and stands for the log-interval `[L1, Λ·L1]`.
`covers segs lo hi` is a Boolean check, evaluated by `decide`, that the segments, in order, cover
`[lo, hi]`:
- the first `L1 ≤ lo`;
- each seam closes: the next `L1` is at most the previous top `Λ·L1`;
- the last top reached is at least `hi`.

The check may stop early. Once a top reaches `hi`, the remaining segments are not inspected.
`covers_sound` turns it into a statement about reals. `of_covers` combines it with one theorem per
segment to give any predicate `P N` on the whole interval `lo ≤ log N ≤ hi`.
-/

namespace ChenRay.Ray.Cover

/-- The segments `[s.1, s.2 * s.1]` cover `[lo, hi]`, in order (see the module doc). -/
def covers : List (ℚ × ℚ) → ℚ → ℚ → Bool
  | [], _, _ => false
  | s :: rest, lo, hi =>
    decide (s.1 ≤ lo) && (decide (hi ≤ s.2 * s.1) || covers rest (s.2 * s.1) hi)

theorem covers_sound : ∀ (segs : List (ℚ × ℚ)) (lo hi : ℚ), covers segs lo hi = true →
    ∀ x : ℝ, (lo : ℝ) ≤ x → x ≤ (hi : ℝ) → ∃ s ∈ segs, (s.1 : ℝ) ≤ x ∧ x ≤ (s.2 : ℝ) * s.1
  | [], _, _, h => by simp [covers] at h
  | s :: rest, lo, hi, h => by
    intro x hx1 hx2
    simp only [covers, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    by_cases hx : x ≤ (s.2 : ℝ) * s.1
    · exact ⟨s, List.mem_cons_self .., le_trans (by exact_mod_cast h1) hx1, hx⟩
    · rcases h2 with h2 | h2
      · exact absurd (hx2.trans (by exact_mod_cast h2)) hx
      · obtain ⟨t, ht, h⟩ := covers_sound rest _ _ h2 x
          (by push_cast; exact (not_le.mp hx).le) hx2
        exact ⟨t, List.mem_cons_of_mem _ ht, h⟩

/-- The predicate `P` holds for every even `N` with `log N` in the segment `s`. -/
def SegOK (P : ℕ → Prop) (s : ℚ × ℚ) : Prop :=
  ∀ N : ℕ, Even N → (s.1 : ℝ) ≤ Real.log N → Real.log N ≤ (s.2 : ℝ) * s.1 → P N

/-- **Covering lemma.** A covering list of segments, each with its theorem, gives `P` on the
whole interval. -/
theorem of_covers {P : ℕ → Prop} {segs : List (ℚ × ℚ)} {lo hi : ℚ}
    (hc : covers segs lo hi = true) (hs : ∀ s ∈ segs, SegOK P s) {N : ℕ} (he : Even N)
    (h1 : (lo : ℝ) ≤ Real.log N) (h2 : Real.log N ≤ (hi : ℝ)) : P N := by
  obtain ⟨s, hm, hs1, hs2⟩ := covers_sound segs lo hi hc _ h1 h2
  exact hs s hm N he hs1 hs2

/-- Monotonicity in the upper end. -/
theorem covers_mono_hi : ∀ (segs : List (ℚ × ℚ)) (lo hi hi' : ℚ), hi' ≤ hi →
    covers segs lo hi = true → covers segs lo hi' = true
  | [], _, _, _, _, h => by simp [covers] at h
  | s :: rest, lo, hi, hi', hle, h => by
    simp only [covers, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨h.1, ?_⟩
    rcases h.2 with h2 | h2
    · exact Or.inl (hle.trans h2)
    · exact Or.inr (covers_mono_hi rest _ hi hi' hle h2)

end ChenRay.Ray.Cover
