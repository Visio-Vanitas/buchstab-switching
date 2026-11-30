import FiniteG3.Row41.Table
import FiniteG3.Row41.Seeds00
import FiniteG3.Row41.Seeds01
import FiniteG3.Row41.Seeds02
import FiniteG3.Row41.Seeds03
import FiniteG3.Row41.Seeds04
import FiniteG3.Row41.Seeds05
import FiniteG3.Row41.Seeds06
import FiniteG3.Row41.Seeds07
import FiniteG3.Row41.Seeds08
import FiniteG3.RowSlice

/-!
# Primality of a wheel row slice

Both directions of primality on indices 2883584 through 3014655.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row41.P22

private def seeds : List (List Seed) := (((FiniteG3.Row41.Seeds00.blocks ++ FiniteG3.Row41.Seeds01.blocks) ++ (FiniteG3.Row41.Seeds02.blocks ++ FiniteG3.Row41.Seeds03.blocks)) ++ ((FiniteG3.Row41.Seeds04.blocks ++ FiniteG3.Row41.Seeds05.blocks) ++ (FiniteG3.Row41.Seeds06.blocks ++ (FiniteG3.Row41.Seeds07.blocks ++ FiniteG3.Row41.Seeds08.blocks))))

private theorem trialCoverage : ValidBlocks 41 17 320539 seeds :=
  (ValidBlocks.join (ValidBlocks.join (ValidBlocks.join FiniteG3.Row41.Seeds00.valid FiniteG3.Row41.Seeds01.valid) (ValidBlocks.join FiniteG3.Row41.Seeds02.valid FiniteG3.Row41.Seeds03.valid)) (ValidBlocks.join (ValidBlocks.join FiniteG3.Row41.Seeds04.valid FiniteG3.Row41.Seeds05.valid) (ValidBlocks.join FiniteG3.Row41.Seeds06.valid (ValidBlocks.join FiniteG3.Row41.Seeds07.valid FiniteG3.Row41.Seeds08.valid))))

theorem valid : SliceValid 41 Table.bits 2883584 3014656 := by
  have check : slice Table.bits 2883584 131072 =
      rowSieve (candidate 41 2883584) 131072 (shiftedSeeds 2883584 seeds) := by
    decide +kernel
  exact slice_of_check (lo := 2883584) (hi := 3014656) (by decide) (by decide) (by decide) trialCoverage check

end FiniteG3.Row41.P22
