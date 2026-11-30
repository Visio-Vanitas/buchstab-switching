import FiniteG3.Row41.Table
import FiniteG3.Head.B37

/-!
# Residue maxima for wheel base 41

Richert head bound on primes in [62926, 64939).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row41.B37

theorem budget : BudgetOn Table.bits tableWidth 41 62926 64939 1091741 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B37.p00 = 4850 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 41 62926 64319 780850 :=
    headBound (by decide) FiniteG3.Head.B37.weight00 FiniteG3.Head.B37.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B37.p01 = 1931 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 41 64319 64939 310891 :=
    headBound (by decide) FiniteG3.Head.B37.weight01 FiniteG3.Head.B37.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row41.B37
