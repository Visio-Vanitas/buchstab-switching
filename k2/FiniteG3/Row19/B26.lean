import FiniteG3.Row19.Table
import FiniteG3.Head.B26

/-!
# Residue maxima for wheel base 19

Richert head bound on primes in [43037, 44508).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row19.B26

theorem budget : BudgetOn Table.bits tableWidth 19 43037 44508 1100505 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B26.p00 = 398 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 19 43037 43129 69252 :=
    headBound (by decide) FiniteG3.Head.B26.weight00 FiniteG3.Head.B26.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B26.p01 = 5961 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 19 43129 44508 1031253 :=
    headBound (by decide) FiniteG3.Head.B26.weight01 FiniteG3.Head.B26.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row19.B26
