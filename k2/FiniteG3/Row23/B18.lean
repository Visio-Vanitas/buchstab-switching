import FiniteG3.Row23.Table
import FiniteG3.Head.B18

/-!
# Residue maxima for wheel base 23

Richert head bound on primes in [25255, 27757).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row23.B18

theorem budget : BudgetOn Table.bits tableWidth 23 25255 27757 3250061 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B18.p00 = 5756 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 23 25255 26063 1093640 :=
    headBound (by decide) FiniteG3.Head.B18.weight00 FiniteG3.Head.B18.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B18.p01 = 6077 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 23 26063 26896 1148553 :=
    headBound (by decide) FiniteG3.Head.B18.weight01 FiniteG3.Head.B18.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B18.p02 = 5361 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 23 26896 27757 1007868 :=
    headBound (by decide) FiniteG3.Head.B18.weight02 FiniteG3.Head.B18.complete02 c02
  exact (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02))

end FiniteG3.Row23.B18
