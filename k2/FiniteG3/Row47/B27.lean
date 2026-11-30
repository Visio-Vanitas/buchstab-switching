import FiniteG3.Row47.Table
import FiniteG3.Head.B27

/-!
# Residue maxima for wheel base 47

Richert head bound on primes in [44508, 47353).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row47.B27

theorem budget : BudgetOn Table.bits tableWidth 47 44508 47353 2096308 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B27.p00 = 6175 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 47 44508 45932 1062100 :=
    headBound (by decide) FiniteG3.Head.B27.weight00 FiniteG3.Head.B27.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B27.p01 = 6048 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 47 45932 47353 1034208 :=
    headBound (by decide) FiniteG3.Head.B27.weight01 FiniteG3.Head.B27.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row47.B27
