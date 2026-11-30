import FiniteG3.Row181.Table
import FiniteG3.Head.B62

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [121123, 123377).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B62

theorem budget : BudgetOn Table.bits tableWidth 181 121123 123377 656340 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B62.p00 = 1560 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 121123 121882 219960 :=
    headBound (by decide) FiniteG3.Head.B62.weight00 FiniteG3.Head.B62.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B62.p01 = 3117 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 121882 123377 436380 :=
    headBound (by decide) FiniteG3.Head.B62.weight01 FiniteG3.Head.B62.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row181.B62
