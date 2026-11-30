import FiniteG3.Row181.Table
import FiniteG3.Head.B21

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [31481, 33527).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B21

theorem budget : BudgetOn Table.bits tableWidth 181 31481 33527 2244298 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B21.p00 = 6062 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 31481 32488 1109346 :=
    headBound (by decide) FiniteG3.Head.B21.weight00 FiniteG3.Head.B21.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B21.p01 = 6236 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 32488 33527 1134952 :=
    headBound (by decide) FiniteG3.Head.B21.weight01 FiniteG3.Head.B21.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row181.B21
