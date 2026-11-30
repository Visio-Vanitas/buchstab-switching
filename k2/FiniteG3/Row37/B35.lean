import FiniteG3.Row37.Table
import FiniteG3.Head.B35

/-!
# Residue maxima for wheel base 37

Richert head bound on primes in [59086, 60976).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row37.B35

theorem budget : BudgetOn Table.bits tableWidth 37 59086 60976 1104977 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B35.p00 = 5088 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 37 59086 60527 829344 :=
    headBound (by decide) FiniteG3.Head.B35.weight00 FiniteG3.Head.B35.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B35.p01 = 1691 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 37 60527 60976 275633 :=
    headBound (by decide) FiniteG3.Head.B35.weight01 FiniteG3.Head.B35.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row37.B35
