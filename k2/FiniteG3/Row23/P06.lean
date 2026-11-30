import FiniteG3.Row23.Table
import FiniteG3.Row23.Seeds00
import FiniteG3.Row23.Seeds01
import FiniteG3.Row23.Seeds02
import FiniteG3.Row23.Seeds03
import FiniteG3.Row23.Seeds04
import FiniteG3.RowSlice

/-!
# Primality of a wheel row slice

Both directions of primality on indices 786432 through 917503.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row23.P06

private def seeds : List (List Seed) := ((FiniteG3.Row23.Seeds00.blocks ++ FiniteG3.Row23.Seeds01.blocks) ++ (FiniteG3.Row23.Seeds02.blocks ++ (FiniteG3.Row23.Seeds03.blocks ++ FiniteG3.Row23.Seeds04.blocks)))

private theorem trialCoverage : ValidBlocks 23 17 168409 seeds :=
  (ValidBlocks.join (ValidBlocks.join FiniteG3.Row23.Seeds00.valid FiniteG3.Row23.Seeds01.valid) (ValidBlocks.join FiniteG3.Row23.Seeds02.valid (ValidBlocks.join FiniteG3.Row23.Seeds03.valid FiniteG3.Row23.Seeds04.valid)))

theorem valid : SliceValid 23 Table.bits 786432 917504 := by
  have check : slice Table.bits 786432 131072 =
      rowSieve (candidate 23 786432) 131072 (shiftedSeeds 786432 seeds) := by
    decide +kernel
  exact slice_of_check (lo := 786432) (hi := 917504) (by decide) (by decide) (by decide) trialCoverage check

end FiniteG3.Row23.P06
