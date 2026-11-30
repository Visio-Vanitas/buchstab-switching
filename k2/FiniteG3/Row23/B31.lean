import FiniteG3.Row23.Table
import FiniteG3.Head.B31

/-!
# Residue maxima for wheel base 23

Richert head bound on primes in [52096, 53762).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row23.B31

theorem budget : BudgetOn Table.bits tableWidth 23 52096 53762 1082995 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B31.p00 = 5541 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 23 52096 53549 925347 :=
    headBound (by decide) FiniteG3.Head.B31.weight00 FiniteG3.Head.B31.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B31.p01 = 944 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 23 53549 53762 157648 :=
    headBound (by decide) FiniteG3.Head.B31.weight01 FiniteG3.Head.B31.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row23.B31
