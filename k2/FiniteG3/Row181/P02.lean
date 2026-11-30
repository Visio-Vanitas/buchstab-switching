import FiniteG3.Row181.Table
import FiniteG3.Row181.Seeds00
import FiniteG3.Row181.Seeds01
import FiniteG3.Row181.Seeds02
import FiniteG3.Row181.Seeds03
import FiniteG3.RowSlice

/-!
# Primality of a wheel row slice

Both directions of primality on indices 262144 through 393215.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.P02

private def seeds : List (List Seed) := ((FiniteG3.Row181.Seeds00.blocks ++ FiniteG3.Row181.Seeds01.blocks) ++ (FiniteG3.Row181.Seeds02.blocks ++ FiniteG3.Row181.Seeds03.blocks))

private theorem trialCoverage : ValidBlocks 181 17 131627 seeds :=
  (ValidBlocks.join (ValidBlocks.join FiniteG3.Row181.Seeds00.valid FiniteG3.Row181.Seeds01.valid) (ValidBlocks.join FiniteG3.Row181.Seeds02.valid FiniteG3.Row181.Seeds03.valid))

theorem valid : SliceValid 181 Table.bits 262144 393216 := by
  have check : slice Table.bits 262144 131072 =
      rowSieve (candidate 181 262144) 131072 (shiftedSeeds 262144 seeds) := by
    decide +kernel
  exact slice_of_check (lo := 262144) (hi := 393216) (by decide) (by decide) (by decide) trialCoverage check

end FiniteG3.Row181.P02
