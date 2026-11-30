import FiniteG3.Row67.Table
import FiniteG3.Row67.Seeds00
import FiniteG3.Row67.Seeds01
import FiniteG3.Row67.Seeds02
import FiniteG3.Row67.Seeds03
import FiniteG3.Row67.Seeds04
import FiniteG3.Row67.Seeds05
import FiniteG3.Row67.Seeds06
import FiniteG3.Row67.Seeds07
import FiniteG3.Row67.Seeds08
import FiniteG3.RowSlice

/-!
# Primality of a wheel row slice

Both directions of primality on indices 3145728 through 3276799.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row67.P24

private def seeds : List (List Seed) := (((FiniteG3.Row67.Seeds00.blocks ++ FiniteG3.Row67.Seeds01.blocks) ++ (FiniteG3.Row67.Seeds02.blocks ++ FiniteG3.Row67.Seeds03.blocks)) ++ ((FiniteG3.Row67.Seeds04.blocks ++ FiniteG3.Row67.Seeds05.blocks) ++ (FiniteG3.Row67.Seeds06.blocks ++ (FiniteG3.Row67.Seeds07.blocks ++ FiniteG3.Row67.Seeds08.blocks))))

private theorem trialCoverage : ValidBlocks 67 17 320539 seeds :=
  (ValidBlocks.join (ValidBlocks.join (ValidBlocks.join FiniteG3.Row67.Seeds00.valid FiniteG3.Row67.Seeds01.valid) (ValidBlocks.join FiniteG3.Row67.Seeds02.valid FiniteG3.Row67.Seeds03.valid)) (ValidBlocks.join (ValidBlocks.join FiniteG3.Row67.Seeds04.valid FiniteG3.Row67.Seeds05.valid) (ValidBlocks.join FiniteG3.Row67.Seeds06.valid (ValidBlocks.join FiniteG3.Row67.Seeds07.valid FiniteG3.Row67.Seeds08.valid))))

theorem valid : SliceValid 67 Table.bits 3145728 3276800 := by
  have check : slice Table.bits 3145728 131072 =
      rowSieve (candidate 67 3145728) 131072 (shiftedSeeds 3145728 seeds) := by
    decide +kernel
  exact slice_of_check (lo := 3145728) (hi := 3276800) (by decide) (by decide) (by decide) trialCoverage check

end FiniteG3.Row67.P24
