import FiniteG3.Row37.Table
import FiniteG3.Head.B40

/-!
# Residue maxima for wheel base 37

Richert head bound on primes in [69159, 71370).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row37.B40

theorem budget : BudgetOn Table.bits tableWidth 37 69159 71370 1124802 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B40.p00 = 4575 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 37 69159 70621 722850 :=
    headBound (by decide) FiniteG3.Head.B40.weight00 FiniteG3.Head.B40.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B40.p01 = 2402 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 37 70621 71346 379516 :=
    headBound (by decide) FiniteG3.Head.B40.weight01 FiniteG3.Head.B40.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B40.p02 = 142 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 37 71346 71370 22436 :=
    headBound (by decide) FiniteG3.Head.B40.weight02 FiniteG3.Head.B40.complete02 c02
  exact (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02))

end FiniteG3.Row37.B40
