import FiniteG3.Row23.Table
import FiniteG3.Head.B29

/-!
# Residue maxima for wheel base 23

Richert head bound on primes in [48917, 50481).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row23.B29

theorem budget : BudgetOn Table.bits tableWidth 23 48917 50481 1126554 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B29.p00 = 5771 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 23 48917 50263 975299 :=
    headBound (by decide) FiniteG3.Head.B29.weight00 FiniteG3.Head.B29.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B29.p01 = 895 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 23 50263 50481 151255 :=
    headBound (by decide) FiniteG3.Head.B29.weight01 FiniteG3.Head.B29.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row23.B29
