import FiniteG3.Row19.Table
import FiniteG3.Row19.Seeds00
import FiniteG3.Row19.Seeds01
import FiniteG3.Row19.Seeds02
import FiniteG3.Row19.Seeds03
import FiniteG3.Row19.Seeds04
import FiniteG3.Row19.Seeds05
import FiniteG3.Row19.Seeds06
import FiniteG3.Row19.Seeds07
import FiniteG3.Row19.Seeds08
import FiniteG3.Row19.Seeds09
import FiniteG3.Row19.Seeds10
import FiniteG3.Row19.Seeds11
import FiniteG3.RowSlice

/-!
# Primality of a wheel row slice

Both directions of primality on indices 5636096 through 5767167.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row19.P43

private def seeds : List (List Seed) := (((FiniteG3.Row19.Seeds00.blocks ++ (FiniteG3.Row19.Seeds01.blocks ++ FiniteG3.Row19.Seeds02.blocks)) ++ (FiniteG3.Row19.Seeds03.blocks ++ (FiniteG3.Row19.Seeds04.blocks ++ FiniteG3.Row19.Seeds05.blocks))) ++ ((FiniteG3.Row19.Seeds06.blocks ++ (FiniteG3.Row19.Seeds07.blocks ++ FiniteG3.Row19.Seeds08.blocks)) ++ (FiniteG3.Row19.Seeds09.blocks ++ (FiniteG3.Row19.Seeds10.blocks ++ FiniteG3.Row19.Seeds11.blocks))))

private theorem trialCoverage : ValidBlocks 19 17 417342 seeds :=
  (ValidBlocks.join (ValidBlocks.join (ValidBlocks.join FiniteG3.Row19.Seeds00.valid (ValidBlocks.join FiniteG3.Row19.Seeds01.valid FiniteG3.Row19.Seeds02.valid)) (ValidBlocks.join FiniteG3.Row19.Seeds03.valid (ValidBlocks.join FiniteG3.Row19.Seeds04.valid FiniteG3.Row19.Seeds05.valid))) (ValidBlocks.join (ValidBlocks.join FiniteG3.Row19.Seeds06.valid (ValidBlocks.join FiniteG3.Row19.Seeds07.valid FiniteG3.Row19.Seeds08.valid)) (ValidBlocks.join FiniteG3.Row19.Seeds09.valid (ValidBlocks.join FiniteG3.Row19.Seeds10.valid FiniteG3.Row19.Seeds11.valid))))

theorem valid : SliceValid 19 Table.bits 5636096 5767168 := by
  have check : slice Table.bits 5636096 131072 =
      rowSieve (candidate 19 5636096) 131072 (shiftedSeeds 5636096 seeds) := by
    decide +kernel
  exact slice_of_check (lo := 5636096) (hi := 5767168) (by decide) (by decide) (by decide) trialCoverage check

end FiniteG3.Row19.P43
