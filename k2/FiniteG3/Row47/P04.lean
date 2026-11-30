import FiniteG3.Row47.Table
import FiniteG3.Row47.Seeds00
import FiniteG3.Row47.Seeds01
import FiniteG3.Row47.Seeds02
import FiniteG3.Row47.Seeds03
import FiniteG3.Row47.Seeds04
import FiniteG3.RowSlice

/-!
# Primality of a wheel row slice

Both directions of primality on indices 524288 through 655359.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row47.P04

private def seeds : List (List Seed) := ((FiniteG3.Row47.Seeds00.blocks ++ FiniteG3.Row47.Seeds01.blocks) ++ (FiniteG3.Row47.Seeds02.blocks ++ (FiniteG3.Row47.Seeds03.blocks ++ FiniteG3.Row47.Seeds04.blocks)))

private theorem trialCoverage : ValidBlocks 47 17 168409 seeds :=
  (ValidBlocks.join (ValidBlocks.join FiniteG3.Row47.Seeds00.valid FiniteG3.Row47.Seeds01.valid) (ValidBlocks.join FiniteG3.Row47.Seeds02.valid (ValidBlocks.join FiniteG3.Row47.Seeds03.valid FiniteG3.Row47.Seeds04.valid)))

theorem valid : SliceValid 47 Table.bits 524288 655360 := by
  have check : slice Table.bits 524288 131072 =
      rowSieve (candidate 47 524288) 131072 (shiftedSeeds 524288 seeds) := by
    decide +kernel
  exact slice_of_check (lo := 524288) (hi := 655360) (by decide) (by decide) (by decide) trialCoverage check

end FiniteG3.Row47.P04
