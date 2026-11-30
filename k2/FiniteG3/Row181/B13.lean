import FiniteG3.Row181.Table
import FiniteG3.Head.B13

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [13887, 16254).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B13

theorem budget : BudgetOn Table.bits tableWidth 181 13887 16254 5747594 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B13.p00 = 4732 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 13887 14331 988988 :=
    headBound (by decide) FiniteG3.Head.B13.weight00 FiniteG3.Head.B13.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B13.p01 = 5991 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 14331 14789 1246128 :=
    headBound (by decide) FiniteG3.Head.B13.weight01 FiniteG3.Head.B13.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B13.p02 = 5284 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 181 14789 15262 1093788 :=
    headBound (by decide) FiniteG3.Head.B13.weight02 FiniteG3.Head.B13.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B13.p03 = 6250 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 181 15262 15750 1287500 :=
    headBound (by decide) FiniteG3.Head.B13.weight03 FiniteG3.Head.B13.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B13.p04 = 5518 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 181 15750 16254 1131190 :=
    headBound (by decide) FiniteG3.Head.B13.weight04 FiniteG3.Head.B13.complete04 c04
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 (BudgetOn.join (by decide) (by decide) p03 p04)))

end FiniteG3.Row181.B13
