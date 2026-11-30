import FiniteG3.Row17.Table
import FiniteG3.Row17.Seeds00
import FiniteG3.Row17.Seeds01
import FiniteG3.Row17.Seeds02
import FiniteG3.Row17.Seeds03
import FiniteG3.Row17.Seeds04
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

namespace FiniteG3.Row17.P06

private def seeds : List (List Seed) := ((FiniteG3.Row17.Seeds00.blocks ++ FiniteG3.Row17.Seeds01.blocks) ++ (FiniteG3.Row17.Seeds02.blocks ++ (FiniteG3.Row17.Seeds03.blocks ++ FiniteG3.Row17.Seeds04.blocks)))

private theorem trialCoverage : ValidBlocks 17 17 168409 seeds :=
  (ValidBlocks.join (ValidBlocks.join FiniteG3.Row17.Seeds00.valid FiniteG3.Row17.Seeds01.valid) (ValidBlocks.join FiniteG3.Row17.Seeds02.valid (ValidBlocks.join FiniteG3.Row17.Seeds03.valid FiniteG3.Row17.Seeds04.valid)))

theorem valid : SliceValid 17 Table.bits 786432 917504 := by
  have check : slice Table.bits 786432 131072 =
      rowSieve (candidate 17 786432) 131072 (shiftedSeeds 786432 seeds) := by
    decide +kernel
  exact slice_of_check (lo := 786432) (hi := 917504) (by decide) (by decide) (by decide) trialCoverage check

end FiniteG3.Row17.P06
