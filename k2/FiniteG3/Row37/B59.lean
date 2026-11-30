import FiniteG3.Row37.Table
import FiniteG3.Head.B59

/-!
# Residue maxima for wheel base 37

Richert head bound on primes in [113903, 115877).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row37.B59

theorem budget : BudgetOn Table.bits tableWidth 37 113903 115877 623667 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B59.p00 = 1139 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 37 113903 114445 162877 :=
    headBound (by decide) FiniteG3.Head.B59.weight00 FiniteG3.Head.B59.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B59.p01 = 3245 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 37 114445 115877 460790 :=
    headBound (by decide) FiniteG3.Head.B59.weight01 FiniteG3.Head.B59.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row37.B59
