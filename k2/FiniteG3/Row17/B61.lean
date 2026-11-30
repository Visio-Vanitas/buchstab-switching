import FiniteG3.Row17.Table
import FiniteG3.Head.B61

/-!
# Residue maxima for wheel base 17

Richert head bound on primes in [118105, 121123).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row17.B61

theorem budget : BudgetOn Table.bits tableWidth 17 118105 121123 891684 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B61.p00 = 3174 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 17 118105 119689 447534 :=
    headBound (by decide) FiniteG3.Head.B61.weight00 FiniteG3.Head.B61.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B61.p01 = 3150 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 17 119689 121123 444150 :=
    headBound (by decide) FiniteG3.Head.B61.weight01 FiniteG3.Head.B61.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row17.B61
