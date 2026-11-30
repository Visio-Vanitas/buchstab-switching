import FiniteG3.Row37.Table
import FiniteG3.Row37.Seeds00
import FiniteG3.Row37.Seeds01
import FiniteG3.Row37.Seeds02
import FiniteG3.Row37.Seeds03
import FiniteG3.Row37.Seeds04
import FiniteG3.Row37.Seeds05
import FiniteG3.Row37.Seeds06
import FiniteG3.Row37.Seeds07
import FiniteG3.Row37.Seeds08
import FiniteG3.Row37.Seeds09
import FiniteG3.Row37.Seeds10
import FiniteG3.RowSlice

/-!
# Primality of a wheel row slice

Both directions of primality on indices 4194304 through 4325375.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row37.P32

private def seeds : List (List Seed) := (((FiniteG3.Row37.Seeds00.blocks ++ FiniteG3.Row37.Seeds01.blocks) ++ (FiniteG3.Row37.Seeds02.blocks ++ (FiniteG3.Row37.Seeds03.blocks ++ FiniteG3.Row37.Seeds04.blocks))) ++ ((FiniteG3.Row37.Seeds05.blocks ++ (FiniteG3.Row37.Seeds06.blocks ++ FiniteG3.Row37.Seeds07.blocks)) ++ (FiniteG3.Row37.Seeds08.blocks ++ (FiniteG3.Row37.Seeds09.blocks ++ FiniteG3.Row37.Seeds10.blocks))))

private theorem trialCoverage : ValidBlocks 37 17 399227 seeds :=
  (ValidBlocks.join (ValidBlocks.join (ValidBlocks.join FiniteG3.Row37.Seeds00.valid FiniteG3.Row37.Seeds01.valid) (ValidBlocks.join FiniteG3.Row37.Seeds02.valid (ValidBlocks.join FiniteG3.Row37.Seeds03.valid FiniteG3.Row37.Seeds04.valid))) (ValidBlocks.join (ValidBlocks.join FiniteG3.Row37.Seeds05.valid (ValidBlocks.join FiniteG3.Row37.Seeds06.valid FiniteG3.Row37.Seeds07.valid)) (ValidBlocks.join FiniteG3.Row37.Seeds08.valid (ValidBlocks.join FiniteG3.Row37.Seeds09.valid FiniteG3.Row37.Seeds10.valid))))

theorem valid : SliceValid 37 Table.bits 4194304 4325376 := by
  have check : slice Table.bits 4194304 131072 =
      rowSieve (candidate 37 4194304) 131072 (shiftedSeeds 4194304 seeds) := by
    decide +kernel
  exact slice_of_check (lo := 4194304) (hi := 4325376) (by decide) (by decide) (by decide) trialCoverage check

end FiniteG3.Row37.P32
