import FiniteG3.Row47.Table
import FiniteG3.Head.B73

/-!
# Residue maxima for wheel base 47

Richert head bound on primes in [151643, 153469).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row47.B73

theorem budget : BudgetOn Table.bits tableWidth 47 151643 153469 442538 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B73.p00 = 579 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 47 151643 151929 77586 :=
    headBound (by decide) FiniteG3.Head.B73.weight00 FiniteG3.Head.B73.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B73.p01 = 2744 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 47 151929 153469 364952 :=
    headBound (by decide) FiniteG3.Head.B73.weight01 FiniteG3.Head.B73.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row47.B73
