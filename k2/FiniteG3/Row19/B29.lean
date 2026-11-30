import FiniteG3.Row19.Table
import FiniteG3.Head.B29

/-!
# Residue maxima for wheel base 19

Richert head bound on primes in [48917, 50481).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row19.B29

theorem budget : BudgetOn Table.bits tableWidth 19 48917 50481 1123681 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B29.p00 = 5762 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 19 48917 50263 973778 :=
    headBound (by decide) FiniteG3.Head.B29.weight00 FiniteG3.Head.B29.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B29.p01 = 887 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 19 50263 50481 149903 :=
    headBound (by decide) FiniteG3.Head.B29.weight01 FiniteG3.Head.B29.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row19.B29
