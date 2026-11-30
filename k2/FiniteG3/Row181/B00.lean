import FiniteG3.Row181.Table
import FiniteG3.Head.B00

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [17, 38).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B00

theorem budget : BudgetOn Table.bits tableWidth 181 17 38 137948611 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p00 = 81439 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 17 18 34448697 :=
    headBound (by decide) FiniteG3.Head.B00.weight00 FiniteG3.Head.B00.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p01 = 0 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 18 19 0 :=
    headBound (by decide) FiniteG3.Head.B00.weight01 FiniteG3.Head.B00.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p02 = 71782 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 181 19 20 30076658 :=
    headBound (by decide) FiniteG3.Head.B00.weight02 FiniteG3.Head.B00.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p03 = 0 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 181 20 21 0 :=
    headBound (by decide) FiniteG3.Head.B00.weight03 FiniteG3.Head.B00.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p04 = 0 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 181 21 22 0 :=
    headBound (by decide) FiniteG3.Head.B00.weight04 FiniteG3.Head.B00.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p05 = 0 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 181 22 23 0 :=
    headBound (by decide) FiniteG3.Head.B00.weight05 FiniteG3.Head.B00.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p06 = 58167 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 181 23 24 24022971 :=
    headBound (by decide) FiniteG3.Head.B00.weight06 FiniteG3.Head.B00.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p07 = 0 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 181 24 25 0 :=
    headBound (by decide) FiniteG3.Head.B00.weight07 FiniteG3.Head.B00.complete07 c07
  have c08 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p08 = 0 := by decide +kernel
  have p08 : BudgetOn Table.bits tableWidth 181 25 26 0 :=
    headBound (by decide) FiniteG3.Head.B00.weight08 FiniteG3.Head.B00.complete08 c08
  have c09 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p09 = 0 := by decide +kernel
  have p09 : BudgetOn Table.bits tableWidth 181 26 27 0 :=
    headBound (by decide) FiniteG3.Head.B00.weight09 FiniteG3.Head.B00.complete09 c09
  have c10 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p10 = 0 := by decide +kernel
  have p10 : BudgetOn Table.bits tableWidth 181 27 28 0 :=
    headBound (by decide) FiniteG3.Head.B00.weight10 FiniteG3.Head.B00.complete10 c10
  have c11 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p11 = 0 := by decide +kernel
  have p11 : BudgetOn Table.bits tableWidth 181 28 29 0 :=
    headBound (by decide) FiniteG3.Head.B00.weight11 FiniteG3.Head.B00.complete11 c11
  have c12 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p12 = 45407 := by decide +kernel
  have p12 : BudgetOn Table.bits tableWidth 181 29 30 18435242 :=
    headBound (by decide) FiniteG3.Head.B00.weight12 FiniteG3.Head.B00.complete12 c12
  have c13 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p13 = 0 := by decide +kernel
  have p13 : BudgetOn Table.bits tableWidth 181 30 31 0 :=
    headBound (by decide) FiniteG3.Head.B00.weight13 FiniteG3.Head.B00.complete13 c13
  have c14 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p14 = 42237 := by decide +kernel
  have p14 : BudgetOn Table.bits tableWidth 181 31 32 17021511 :=
    headBound (by decide) FiniteG3.Head.B00.weight14 FiniteG3.Head.B00.complete14 c14
  have c15 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p15 = 0 := by decide +kernel
  have p15 : BudgetOn Table.bits tableWidth 181 32 33 0 :=
    headBound (by decide) FiniteG3.Head.B00.weight15 FiniteG3.Head.B00.complete15 c15
  have c16 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p16 = 0 := by decide +kernel
  have p16 : BudgetOn Table.bits tableWidth 181 33 34 0 :=
    headBound (by decide) FiniteG3.Head.B00.weight16 FiniteG3.Head.B00.complete16 c16
  have c17 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p17 = 0 := by decide +kernel
  have p17 : BudgetOn Table.bits tableWidth 181 34 36 0 :=
    headBound (by decide) FiniteG3.Head.B00.weight17 FiniteG3.Head.B00.complete17 c17
  have c18 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p18 = 0 := by decide +kernel
  have p18 : BudgetOn Table.bits tableWidth 181 36 37 0 :=
    headBound (by decide) FiniteG3.Head.B00.weight18 FiniteG3.Head.B00.complete18 c18
  have c19 : exactCost Table.bits tableWidth FiniteG3.Head.B00.p19 = 35034 := by decide +kernel
  have p19 : BudgetOn Table.bits tableWidth 181 37 38 13943532 :=
    headBound (by decide) FiniteG3.Head.B00.weight19 FiniteG3.Head.B00.complete19 c19
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 (BudgetOn.join (by decide) (by decide) p03 p04))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p05 p06) (BudgetOn.join (by decide) (by decide) p07 (BudgetOn.join (by decide) (by decide) p08 p09)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p10 p11) (BudgetOn.join (by decide) (by decide) p12 (BudgetOn.join (by decide) (by decide) p13 p14))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p15 p16) (BudgetOn.join (by decide) (by decide) p17 (BudgetOn.join (by decide) (by decide) p18 p19)))))

end FiniteG3.Row181.B00
