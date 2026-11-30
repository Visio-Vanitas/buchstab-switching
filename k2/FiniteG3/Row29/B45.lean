import FiniteG3.Row29.Table
import FiniteG3.Head.B45

/-!
# Residue maxima for wheel base 29

Richert head bound on primes in [80948, 83537).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row29.B45

theorem budget : BudgetOn Table.bits tableWidth 29 80948 83537 1103436 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B45.p00 = 4034 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 29 80948 82349 617202 :=
    headBound (by decide) FiniteG3.Head.B45.weight00 FiniteG3.Head.B45.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B45.p01 = 3178 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 29 82349 83537 486234 :=
    headBound (by decide) FiniteG3.Head.B45.weight01 FiniteG3.Head.B45.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row29.B45
