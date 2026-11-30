import FiniteG3.Row181.Table
import FiniteG3.Row181.Seeds00
import FiniteG3.Row181.Seeds01
import FiniteG3.Row181.Seeds02
import FiniteG3.RowSlice

/-!
# Primality of a wheel row slice

Both directions of primality on indices 131072 through 262143.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.P01

private def seeds : List (List Seed) := (FiniteG3.Row181.Seeds00.blocks ++ (FiniteG3.Row181.Seeds01.blocks ++ FiniteG3.Row181.Seeds02.blocks))

private theorem trialCoverage : ValidBlocks 181 17 95707 seeds :=
  (ValidBlocks.join FiniteG3.Row181.Seeds00.valid (ValidBlocks.join FiniteG3.Row181.Seeds01.valid FiniteG3.Row181.Seeds02.valid))

theorem valid : SliceValid 181 Table.bits 131072 262144 := by
  have check : slice Table.bits 131072 131072 =
      rowSieve (candidate 181 131072) 131072 (shiftedSeeds 131072 seeds) := by
    decide +kernel
  exact slice_of_check (lo := 131072) (hi := 262144) (by decide) (by decide) (by decide) trialCoverage check

end FiniteG3.Row181.P01
