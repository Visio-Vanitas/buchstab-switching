import FiniteG3.Row53.Table
import FiniteG3.Row53.Seeds00
import FiniteG3.Row53.Seeds01
import FiniteG3.Row53.Seeds02
import FiniteG3.Row53.Seeds03
import FiniteG3.Row53.Seeds04
import FiniteG3.Row53.Seeds05
import FiniteG3.Row53.Seeds06
import FiniteG3.Row53.Seeds07
import FiniteG3.Row53.Seeds08
import FiniteG3.Row53.Seeds09
import FiniteG3.RowSlice

/-!
# Primality of a wheel row slice

Both directions of primality on indices 3932160 through 4063231.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row53.P30

private def seeds : List (List Seed) := (((FiniteG3.Row53.Seeds00.blocks ++ FiniteG3.Row53.Seeds01.blocks) ++ (FiniteG3.Row53.Seeds02.blocks ++ (FiniteG3.Row53.Seeds03.blocks ++ FiniteG3.Row53.Seeds04.blocks))) ++ ((FiniteG3.Row53.Seeds05.blocks ++ FiniteG3.Row53.Seeds06.blocks) ++ (FiniteG3.Row53.Seeds07.blocks ++ (FiniteG3.Row53.Seeds08.blocks ++ FiniteG3.Row53.Seeds09.blocks))))

private theorem trialCoverage : ValidBlocks 53 17 359501 seeds :=
  (ValidBlocks.join (ValidBlocks.join (ValidBlocks.join FiniteG3.Row53.Seeds00.valid FiniteG3.Row53.Seeds01.valid) (ValidBlocks.join FiniteG3.Row53.Seeds02.valid (ValidBlocks.join FiniteG3.Row53.Seeds03.valid FiniteG3.Row53.Seeds04.valid))) (ValidBlocks.join (ValidBlocks.join FiniteG3.Row53.Seeds05.valid FiniteG3.Row53.Seeds06.valid) (ValidBlocks.join FiniteG3.Row53.Seeds07.valid (ValidBlocks.join FiniteG3.Row53.Seeds08.valid FiniteG3.Row53.Seeds09.valid))))

theorem valid : SliceValid 53 Table.bits 3932160 4063232 := by
  have check : slice Table.bits 3932160 131072 =
      rowSieve (candidate 53 3932160) 131072 (shiftedSeeds 3932160 seeds) := by
    decide +kernel
  exact slice_of_check (lo := 3932160) (hi := 4063232) (by decide) (by decide) (by decide) trialCoverage check

end FiniteG3.Row53.P30
