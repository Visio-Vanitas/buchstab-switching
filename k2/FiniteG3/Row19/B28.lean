import FiniteG3.Row19.Table
import FiniteG3.Head.B28

/-!
# Residue maxima for wheel base 19

Richert head bound on primes in [47353, 48917).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row19.B28

theorem budget : BudgetOn Table.bits tableWidth 19 47353 48917 1158275 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B28.p00 = 235 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 19 47353 47401 40185 :=
    headBound (by decide) FiniteG3.Head.B28.weight00 FiniteG3.Head.B28.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B28.p01 = 5893 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 19 47401 48781 1001810 :=
    headBound (by decide) FiniteG3.Head.B28.weight01 FiniteG3.Head.B28.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B28.p02 = 684 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 19 48781 48917 116280 :=
    headBound (by decide) FiniteG3.Head.B28.weight02 FiniteG3.Head.B28.complete02 c02
  exact (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02))

end FiniteG3.Row19.B28
