import FiniteG3.Row41.Table
import FiniteG3.Head.B10

/-!
# Residue maxima for wheel base 41

Richert head bound on primes in [7170, 9223).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row41.B10

theorem budget : BudgetOn Table.bits tableWidth 41 7170 9223 9651832 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B10.p00 = 4742 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 41 7170 7399 1090660 :=
    headBound (by decide) FiniteG3.Head.B10.weight00 FiniteG3.Head.B10.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B10.p01 = 5840 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 41 7399 7636 1337360 :=
    headBound (by decide) FiniteG3.Head.B10.weight01 FiniteG3.Head.B10.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B10.p02 = 5487 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 41 7636 7880 1251036 :=
    headBound (by decide) FiniteG3.Head.B10.weight02 FiniteG3.Head.B10.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B10.p03 = 4952 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 41 7880 8132 1124104 :=
    headBound (by decide) FiniteG3.Head.B10.weight03 FiniteG3.Head.B10.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B10.p04 = 5413 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 41 8132 8392 1223338 :=
    headBound (by decide) FiniteG3.Head.B10.weight04 FiniteG3.Head.B10.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B10.p05 = 4696 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 41 8392 8660 1056600 :=
    headBound (by decide) FiniteG3.Head.B10.weight05 FiniteG3.Head.B10.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B10.p06 = 6018 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 41 8660 8937 1348032 :=
    headBound (by decide) FiniteG3.Head.B10.weight06 FiniteG3.Head.B10.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B10.p07 = 5474 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 41 8937 9223 1220702 :=
    headBound (by decide) FiniteG3.Head.B10.weight07 FiniteG3.Head.B10.complete07 c07
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 p03)) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p04 p05) (BudgetOn.join (by decide) (by decide) p06 p07)))

end FiniteG3.Row41.B10
