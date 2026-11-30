import FiniteG3.Row31.Table
import FiniteG3.Row31.Seeds00
import FiniteG3.Row31.Seeds01
import FiniteG3.Row31.Seeds02
import FiniteG3.Row31.Seeds03
import FiniteG3.Row31.Seeds04
import FiniteG3.Row31.Seeds05
import FiniteG3.Row31.Seeds06
import FiniteG3.Row31.Seeds07
import FiniteG3.Row31.Seeds08
import FiniteG3.Row31.Seeds09
import FiniteG3.Row31.Seeds10
import FiniteG3.RowSlice

/-!
# Primality of a wheel row slice

Both directions of primality on indices 5111808 through 5242879.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row31.P39

private def seeds : List (List Seed) := (((FiniteG3.Row31.Seeds00.blocks ++ FiniteG3.Row31.Seeds01.blocks) ++ (FiniteG3.Row31.Seeds02.blocks ++ (FiniteG3.Row31.Seeds03.blocks ++ FiniteG3.Row31.Seeds04.blocks))) ++ ((FiniteG3.Row31.Seeds05.blocks ++ (FiniteG3.Row31.Seeds06.blocks ++ FiniteG3.Row31.Seeds07.blocks)) ++ (FiniteG3.Row31.Seeds08.blocks ++ (FiniteG3.Row31.Seeds09.blocks ++ FiniteG3.Row31.Seeds10.blocks))))

private theorem trialCoverage : ValidBlocks 31 17 399227 seeds :=
  (ValidBlocks.join (ValidBlocks.join (ValidBlocks.join FiniteG3.Row31.Seeds00.valid FiniteG3.Row31.Seeds01.valid) (ValidBlocks.join FiniteG3.Row31.Seeds02.valid (ValidBlocks.join FiniteG3.Row31.Seeds03.valid FiniteG3.Row31.Seeds04.valid))) (ValidBlocks.join (ValidBlocks.join FiniteG3.Row31.Seeds05.valid (ValidBlocks.join FiniteG3.Row31.Seeds06.valid FiniteG3.Row31.Seeds07.valid)) (ValidBlocks.join FiniteG3.Row31.Seeds08.valid (ValidBlocks.join FiniteG3.Row31.Seeds09.valid FiniteG3.Row31.Seeds10.valid))))

theorem valid : SliceValid 31 Table.bits 5111808 5242880 := by
  have check : slice Table.bits 5111808 131072 =
      rowSieve (candidate 31 5111808) 131072 (shiftedSeeds 5111808 seeds) := by
    decide +kernel
  exact slice_of_check (lo := 5111808) (hi := 5242880) (by decide) (by decide) (by decide) trialCoverage check

end FiniteG3.Row31.P39
