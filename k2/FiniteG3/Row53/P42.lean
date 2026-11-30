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
import FiniteG3.Row53.Seeds10
import FiniteG3.Row53.Seeds11
import FiniteG3.RowSlice

/-!
# Primality of a wheel row slice

Both directions of primality on indices 5505024 through 5636095.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row53.P42

private def seeds : List (List Seed) := (((FiniteG3.Row53.Seeds00.blocks ++ (FiniteG3.Row53.Seeds01.blocks ++ FiniteG3.Row53.Seeds02.blocks)) ++ (FiniteG3.Row53.Seeds03.blocks ++ (FiniteG3.Row53.Seeds04.blocks ++ FiniteG3.Row53.Seeds05.blocks))) ++ ((FiniteG3.Row53.Seeds06.blocks ++ (FiniteG3.Row53.Seeds07.blocks ++ FiniteG3.Row53.Seeds08.blocks)) ++ (FiniteG3.Row53.Seeds09.blocks ++ (FiniteG3.Row53.Seeds10.blocks ++ FiniteG3.Row53.Seeds11.blocks))))

private theorem trialCoverage : ValidBlocks 53 17 417342 seeds :=
  (ValidBlocks.join (ValidBlocks.join (ValidBlocks.join FiniteG3.Row53.Seeds00.valid (ValidBlocks.join FiniteG3.Row53.Seeds01.valid FiniteG3.Row53.Seeds02.valid)) (ValidBlocks.join FiniteG3.Row53.Seeds03.valid (ValidBlocks.join FiniteG3.Row53.Seeds04.valid FiniteG3.Row53.Seeds05.valid))) (ValidBlocks.join (ValidBlocks.join FiniteG3.Row53.Seeds06.valid (ValidBlocks.join FiniteG3.Row53.Seeds07.valid FiniteG3.Row53.Seeds08.valid)) (ValidBlocks.join FiniteG3.Row53.Seeds09.valid (ValidBlocks.join FiniteG3.Row53.Seeds10.valid FiniteG3.Row53.Seeds11.valid))))

theorem valid : SliceValid 53 Table.bits 5505024 5636096 := by
  have check : slice Table.bits 5505024 131072 =
      rowSieve (candidate 53 5505024) 131072 (shiftedSeeds 5505024 seeds) := by
    decide +kernel
  exact slice_of_check (lo := 5505024) (hi := 5636096) (by decide) (by decide) (by decide) trialCoverage check

end FiniteG3.Row53.P42
