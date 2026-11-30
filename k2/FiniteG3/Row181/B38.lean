import FiniteG3.Row181.Table
import FiniteG3.Head.B38

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [64939, 67015).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B38

theorem budget : BudgetOn Table.bits tableWidth 181 64939 67015 1109600 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B38.p00 = 4780 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 64939 66373 764800 :=
    headBound (by decide) FiniteG3.Head.B38.weight00 FiniteG3.Head.B38.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B38.p01 = 2155 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 66373 67015 344800 :=
    headBound (by decide) FiniteG3.Head.B38.weight01 FiniteG3.Head.B38.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row181.B38
