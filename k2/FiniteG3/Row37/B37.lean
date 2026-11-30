import FiniteG3.Row37.Table
import FiniteG3.Head.B37

/-!
# Residue maxima for wheel base 37

Richert head bound on primes in [62926, 64939).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row37.B37

theorem budget : BudgetOn Table.bits tableWidth 37 62926 64939 1093673 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B37.p00 = 4879 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 37 62926 64319 785519 :=
    headBound (by decide) FiniteG3.Head.B37.weight00 FiniteG3.Head.B37.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B37.p01 = 1914 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 37 64319 64939 308154 :=
    headBound (by decide) FiniteG3.Head.B37.weight01 FiniteG3.Head.B37.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row37.B37
