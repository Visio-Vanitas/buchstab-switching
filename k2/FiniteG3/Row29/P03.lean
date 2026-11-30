import FiniteG3.Row29.Table
import FiniteG3.Row29.Seeds00
import FiniteG3.Row29.Seeds01
import FiniteG3.Row29.Seeds02
import FiniteG3.Row29.Seeds03
import FiniteG3.Row29.Seeds04
import FiniteG3.Row29.Seeds05
import FiniteG3.Row29.Seeds06
import FiniteG3.Row29.Seeds07
import FiniteG3.RowSlice

/-!
# Primality of a wheel row slice

Both directions of primality on indices 1572864 through 2097151.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row29.P03

private def seeds : List (List Seed) := (((FiniteG3.Row29.Seeds00.blocks ++ FiniteG3.Row29.Seeds01.blocks) ++ (FiniteG3.Row29.Seeds02.blocks ++ FiniteG3.Row29.Seeds03.blocks)) ++ ((FiniteG3.Row29.Seeds04.blocks ++ FiniteG3.Row29.Seeds05.blocks) ++ (FiniteG3.Row29.Seeds06.blocks ++ FiniteG3.Row29.Seeds07.blocks)))

private theorem trialCoverage : ValidBlocks 29 17 281783 seeds :=
  (ValidBlocks.join (ValidBlocks.join (ValidBlocks.join FiniteG3.Row29.Seeds00.valid FiniteG3.Row29.Seeds01.valid) (ValidBlocks.join FiniteG3.Row29.Seeds02.valid FiniteG3.Row29.Seeds03.valid)) (ValidBlocks.join (ValidBlocks.join FiniteG3.Row29.Seeds04.valid FiniteG3.Row29.Seeds05.valid) (ValidBlocks.join FiniteG3.Row29.Seeds06.valid FiniteG3.Row29.Seeds07.valid)))

theorem valid : SliceValid 29 Table.bits 1572864 2097152 := by
  have check : slice Table.bits 1572864 524288 =
      rowSieve (candidate 29 1572864) 524288 (shiftedSeeds 1572864 seeds) := by
    decide +kernel
  exact slice_of_check (lo := 1572864) (hi := 2097152) (by decide) (by decide) (by decide) trialCoverage check

end FiniteG3.Row29.P03
