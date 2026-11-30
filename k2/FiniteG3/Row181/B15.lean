import FiniteG3.Row181.Table
import FiniteG3.Head.B15

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [18435, 20909).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B15

theorem budget : BudgetOn Table.bits tableWidth 181 18435 20909 4323179 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B15.p00 = 4697 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 18435 19024 939400 :=
    headBound (by decide) FiniteG3.Head.B15.weight00 FiniteG3.Head.B15.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B15.p01 = 5857 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 19024 19633 1165543 :=
    headBound (by decide) FiniteG3.Head.B15.weight01 FiniteG3.Head.B15.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B15.p02 = 5729 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 181 19633 20261 1134342 :=
    headBound (by decide) FiniteG3.Head.B15.weight02 FiniteG3.Head.B15.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B15.p03 = 5502 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 181 20261 20909 1083894 :=
    headBound (by decide) FiniteG3.Head.B15.weight03 FiniteG3.Head.B15.complete03 c03
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 p03))

end FiniteG3.Row181.B15
