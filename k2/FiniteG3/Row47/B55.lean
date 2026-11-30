import FiniteG3.Row47.Table
import FiniteG3.Head.B55

/-!
# Residue maxima for wheel base 47

Richert head bound on primes in [104131, 107069).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row47.B55

theorem budget : BudgetOn Table.bits tableWidth 47 104131 107069 985420 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B55.p00 = 3408 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 47 104131 105607 494160 :=
    headBound (by decide) FiniteG3.Head.B55.weight00 FiniteG3.Head.B55.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B55.p01 = 3388 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 47 105607 107069 491260 :=
    headBound (by decide) FiniteG3.Head.B55.weight01 FiniteG3.Head.B55.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row47.B55
