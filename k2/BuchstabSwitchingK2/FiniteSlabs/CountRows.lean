import BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertSound

/-!
# Certified support-count rows

`CountRowsOK bins18 stepInv zBin cap cr` says that the two `SciHi18` rows `cr` have the shape and
the upper bound that `runCountDp18_sound` proves for `runCountDp18 bins18 zBin cap`. The
ordinary-cell certificate only uses this property, so any producer of rows (the list DP or the
tilted SWAR packed DP of `PackedCount`) can feed it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BuchstabSwitchingK2.FiniteSlabs

/-- Rows `cr = (side 0, side 1)` of length `cap + 1`, upper-bounding
`rosserSupportCount false/true k (allPrimesOfBins stepInv zBin)` as `SciHi18`, for valid bins. -/
def CountRowsOK (bins18 : ℕ → PrimeBin18) (stepInv zBin cap : ℕ)
    (cr : List SciHi18 × List SciHi18) : Prop :=
  0 < stepInv → (∀ j, 1 ≤ j → j ≤ zBin → PrimeBin18Valid stepInv j (bins18 j)) →
    cr.1.length = cap + 1 ∧ cr.2.length = cap + 1 ∧
    (∀ k ≤ cap, SciHi18.MemUpper (rosserSupportCount false k (allPrimesOfBins stepInv zBin) : ℝ)
      (cr.1.getD k SciHi18.zero)) ∧
    (∀ k ≤ cap, SciHi18.MemUpper (rosserSupportCount true k (allPrimesOfBins stepInv zBin) : ℝ)
      (cr.2.getD k SciHi18.zero))

/-- The list DP produces certified support-count rows. -/
theorem countRowsOK_runCountDp18 {bins18 : ℕ → PrimeBin18} {stepInv zBin cap : ℕ} :
    CountRowsOK bins18 stepInv zBin cap (runCountDp18 bins18 zBin cap) :=
  fun _ hb => runCountDp18_sound hb

end BuchstabSwitchingK2.FiniteSlabs
