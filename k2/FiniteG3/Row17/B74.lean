import FiniteG3.Row17.Table
import FiniteG3.Head.B74

/-!
# Residue maxima for wheel base 17

Richert head bound on primes in [153469, 156631).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row17.B74

theorem budget : BudgetOn Table.bits tableWidth 17 153469 156631 720195 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B74.p00 = 2712 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 17 153469 155027 360696 :=
    headBound (by decide) FiniteG3.Head.B74.weight00 FiniteG3.Head.B74.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B74.p01 = 2703 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 17 155027 156631 359499 :=
    headBound (by decide) FiniteG3.Head.B74.weight01 FiniteG3.Head.B74.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row17.B74
