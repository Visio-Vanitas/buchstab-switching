import FiniteG3.Row41.Table
import FiniteG3.Head.B16

/-!
# Residue maxima for wheel base 41

Richert head bound on primes in [20909, 22979).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row41.B16

theorem budget : BudgetOn Table.bits tableWidth 41 20909 22979 3405024 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B16.p00 = 5852 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 41 20909 21577 1146992 :=
    headBound (by decide) FiniteG3.Head.B16.weight00 FiniteG3.Head.B16.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B16.p01 = 5886 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 41 21577 22267 1147770 :=
    headBound (by decide) FiniteG3.Head.B16.weight01 FiniteG3.Head.B16.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B16.p02 = 5723 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 41 22267 22979 1110262 :=
    headBound (by decide) FiniteG3.Head.B16.weight02 FiniteG3.Head.B16.complete02 c02
  exact (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02))

end FiniteG3.Row41.B16
