import FiniteG3.Row53.Table
import FiniteG3.Head.B58

/-!
# Residue maxima for wheel base 53

Richert head bound on primes in [110898, 113903).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row53.B58

theorem budget : BudgetOn Table.bits tableWidth 53 110898 113903 940940 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B58.p00 = 3306 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 53 110898 112331 472758 :=
    headBound (by decide) FiniteG3.Head.B58.weight00 FiniteG3.Head.B58.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B58.p01 = 3274 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 53 112331 113903 468182 :=
    headBound (by decide) FiniteG3.Head.B58.weight01 FiniteG3.Head.B58.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row53.B58
