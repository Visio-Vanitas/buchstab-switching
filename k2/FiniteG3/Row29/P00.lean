import FiniteG3.Row29.Table
import FiniteG3.Row29.Seeds00
import FiniteG3.Row29.Seeds01
import FiniteG3.Row29.Seeds02
import FiniteG3.Row29.Seeds03
import FiniteG3.RowSlice

/-!
# Primality of a wheel row slice

Both directions of primality on indices 0 through 524287.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row29.P00

private def seeds : List (List Seed) := ((FiniteG3.Row29.Seeds00.blocks ++ FiniteG3.Row29.Seeds01.blocks) ++ (FiniteG3.Row29.Seeds02.blocks ++ FiniteG3.Row29.Seeds03.blocks))

private theorem trialCoverage : ValidBlocks 29 17 131627 seeds :=
  (ValidBlocks.join (ValidBlocks.join FiniteG3.Row29.Seeds00.valid FiniteG3.Row29.Seeds01.valid) (ValidBlocks.join FiniteG3.Row29.Seeds02.valid FiniteG3.Row29.Seeds03.valid))

theorem valid : SliceValid 29 Table.bits 0 524288 := by
  have check : slice Table.bits 0 524288 =
      rowSieve (candidate 29 0) 524288 (shiftedSeeds 0 seeds) := by
    decide +kernel
  exact slice_of_check (lo := 0) (hi := 524288) (by decide) (by decide) (by decide) trialCoverage check

end FiniteG3.Row29.P00
