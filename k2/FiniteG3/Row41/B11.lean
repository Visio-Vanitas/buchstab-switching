import FiniteG3.Row41.Table
import FiniteG3.Head.B11

/-!
# Residue maxima for wheel base 41

Richert head bound on primes in [9223, 11497).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row41.B11

theorem budget : BudgetOn Table.bits tableWidth 41 9223 11497 8199942 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B11.p00 = 5839 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 41 9223 9518 1296258 :=
    headBound (by decide) FiniteG3.Head.B11.weight00 FiniteG3.Head.B11.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B11.p01 = 5371 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 41 9518 9822 1186991 :=
    headBound (by decide) FiniteG3.Head.B11.weight01 FiniteG3.Head.B11.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B11.p02 = 5071 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 41 9822 10136 1115620 :=
    headBound (by decide) FiniteG3.Head.B11.weight02 FiniteG3.Head.B11.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B11.p03 = 5717 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 41 10136 10460 1252023 :=
    headBound (by decide) FiniteG3.Head.B11.weight03 FiniteG3.Head.B11.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B11.p04 = 5109 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 41 10460 10795 1113762 :=
    headBound (by decide) FiniteG3.Head.B11.weight04 FiniteG3.Head.B11.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B11.p05 = 5088 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 41 10795 11140 1104096 :=
    headBound (by decide) FiniteG3.Head.B11.weight05 FiniteG3.Head.B11.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B11.p06 = 5237 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 41 11140 11497 1131192 :=
    headBound (by decide) FiniteG3.Head.B11.weight06 FiniteG3.Head.B11.complete06 c06
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02)) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p03 p04) (BudgetOn.join (by decide) (by decide) p05 p06)))

end FiniteG3.Row41.B11
