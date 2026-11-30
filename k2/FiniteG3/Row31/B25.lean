import FiniteG3.Row31.Table
import FiniteG3.Head.B25

/-!
# Residue maxima for wheel base 31

Richert head bound on primes in [40497, 43037).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row31.B25

theorem budget : BudgetOn Table.bits tableWidth 31 40497 43037 2243875 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B25.p00 = 6409 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 31 40497 41793 1121575 :=
    headBound (by decide) FiniteG3.Head.B25.weight00 FiniteG3.Head.B25.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B25.p01 = 6450 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 31 41793 43037 1122300 :=
    headBound (by decide) FiniteG3.Head.B25.weight01 FiniteG3.Head.B25.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row31.B25
