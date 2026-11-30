import FiniteG3.Row47.Table
import FiniteG3.Row47.Seeds00
import FiniteG3.Row47.Seeds01
import FiniteG3.Row47.Seeds02
import FiniteG3.Row47.Seeds03
import FiniteG3.Row47.Seeds04
import FiniteG3.Row47.Seeds05
import FiniteG3.Row47.Seeds06
import FiniteG3.RowSlice

/-!
# Primality of a wheel row slice

Both directions of primality on indices 1441792 through 1572863.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row47.P11

private def seeds : List (List Seed) := ((FiniteG3.Row47.Seeds00.blocks ++ (FiniteG3.Row47.Seeds01.blocks ++ FiniteG3.Row47.Seeds02.blocks)) ++ ((FiniteG3.Row47.Seeds03.blocks ++ FiniteG3.Row47.Seeds04.blocks) ++ (FiniteG3.Row47.Seeds05.blocks ++ FiniteG3.Row47.Seeds06.blocks)))

private theorem trialCoverage : ValidBlocks 47 17 243539 seeds :=
  (ValidBlocks.join (ValidBlocks.join FiniteG3.Row47.Seeds00.valid (ValidBlocks.join FiniteG3.Row47.Seeds01.valid FiniteG3.Row47.Seeds02.valid)) (ValidBlocks.join (ValidBlocks.join FiniteG3.Row47.Seeds03.valid FiniteG3.Row47.Seeds04.valid) (ValidBlocks.join FiniteG3.Row47.Seeds05.valid FiniteG3.Row47.Seeds06.valid)))

theorem valid : SliceValid 47 Table.bits 1441792 1572864 := by
  have check : slice Table.bits 1441792 131072 =
      rowSieve (candidate 47 1441792) 131072 (shiftedSeeds 1441792 seeds) := by
    decide +kernel
  exact slice_of_check (lo := 1441792) (hi := 1572864) (by decide) (by decide) (by decide) trialCoverage check

end FiniteG3.Row47.P11
