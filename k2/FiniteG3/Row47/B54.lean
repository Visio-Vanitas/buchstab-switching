import FiniteG3.Row47.Table
import FiniteG3.Head.B54

/-!
# Residue maxima for wheel base 47

Richert head bound on primes in [102233, 104131).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row47.B54

theorem budget : BudgetOn Table.bits tableWidth 47 102233 104131 613930 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B54.p00 = 3482 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 47 102233 103867 508372 :=
    headBound (by decide) FiniteG3.Head.B54.weight00 FiniteG3.Head.B54.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B54.p01 = 723 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 47 103867 104131 105558 :=
    headBound (by decide) FiniteG3.Head.B54.weight01 FiniteG3.Head.B54.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row47.B54
