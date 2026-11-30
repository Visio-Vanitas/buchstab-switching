import FiniteG3.Row37.Table
import FiniteG3.Head.B36

/-!
# Residue maxima for wheel base 37

Richert head bound on primes in [60976, 62926).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row37.B36

theorem budget : BudgetOn Table.bits tableWidth 37 60976 62926 1043928 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B36.p00 = 4982 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 37 60976 62483 807084 :=
    headBound (by decide) FiniteG3.Head.B36.weight00 FiniteG3.Head.B36.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B36.p01 = 1462 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 37 62483 62926 236844 :=
    headBound (by decide) FiniteG3.Head.B36.weight01 FiniteG3.Head.B36.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row37.B36
