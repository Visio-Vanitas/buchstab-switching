import FiniteG3.Row17.Table
import FiniteG3.Row17.Seeds00
import FiniteG3.Row17.Seeds01
import FiniteG3.Row17.Seeds02
import FiniteG3.Row17.Seeds03
import FiniteG3.Row17.Seeds04
import FiniteG3.Row17.Seeds05
import FiniteG3.RowSlice

/-!
# Primality of a wheel row slice

Both directions of primality on indices 1048576 through 1179647.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row17.P08

private def seeds : List (List Seed) := ((FiniteG3.Row17.Seeds00.blocks ++ (FiniteG3.Row17.Seeds01.blocks ++ FiniteG3.Row17.Seeds02.blocks)) ++ (FiniteG3.Row17.Seeds03.blocks ++ (FiniteG3.Row17.Seeds04.blocks ++ FiniteG3.Row17.Seeds05.blocks)))

private theorem trialCoverage : ValidBlocks 17 17 205633 seeds :=
  (ValidBlocks.join (ValidBlocks.join FiniteG3.Row17.Seeds00.valid (ValidBlocks.join FiniteG3.Row17.Seeds01.valid FiniteG3.Row17.Seeds02.valid)) (ValidBlocks.join FiniteG3.Row17.Seeds03.valid (ValidBlocks.join FiniteG3.Row17.Seeds04.valid FiniteG3.Row17.Seeds05.valid)))

theorem valid : SliceValid 17 Table.bits 1048576 1179648 := by
  have check : slice Table.bits 1048576 131072 =
      rowSieve (candidate 17 1048576) 131072 (shiftedSeeds 1048576 seeds) := by
    decide +kernel
  exact slice_of_check (lo := 1048576) (hi := 1179648) (by decide) (by decide) (by decide) trialCoverage check

end FiniteG3.Row17.P08
