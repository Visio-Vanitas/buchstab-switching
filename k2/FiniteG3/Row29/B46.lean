import FiniteG3.Row29.Table
import FiniteG3.Head.B46

/-!
# Residue maxima for wheel base 29

Richert head bound on primes in [83537, 86208).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row29.B46

theorem budget : BudgetOn Table.bits tableWidth 29 83537 86208 1065824 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B46.p00 = 3937 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 29 83537 85037 598424 :=
    headBound (by decide) FiniteG3.Head.B46.weight00 FiniteG3.Head.B46.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B46.p01 = 3075 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 29 85037 86208 467400 :=
    headBound (by decide) FiniteG3.Head.B46.weight01 FiniteG3.Head.B46.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row29.B46
