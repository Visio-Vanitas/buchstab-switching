import FiniteG3.Row181.Table
import FiniteG3.Head.B01

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [38, 71).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B01

theorem budget : BudgetOn Table.bits tableWidth 181 38 71 67612612 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p00 = 0 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 38 39 0 :=
    headBound (by decide) FiniteG3.Head.B01.weight00 FiniteG3.Head.B01.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p01 = 0 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 39 40 0 :=
    headBound (by decide) FiniteG3.Head.B01.weight01 FiniteG3.Head.B01.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p02 = 31460 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 181 40 42 12426700 :=
    headBound (by decide) FiniteG3.Head.B01.weight02 FiniteG3.Head.B01.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p03 = 0 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 181 42 43 0 :=
    headBound (by decide) FiniteG3.Head.B01.weight03 FiniteG3.Head.B01.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p04 = 29952 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 181 43 44 11771136 :=
    headBound (by decide) FiniteG3.Head.B01.weight04 FiniteG3.Head.B01.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p05 = 0 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 181 44 46 0 :=
    headBound (by decide) FiniteG3.Head.B01.weight05 FiniteG3.Head.B01.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p06 = 0 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 181 46 47 0 :=
    headBound (by decide) FiniteG3.Head.B01.weight06 FiniteG3.Head.B01.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p07 = 27336 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 181 47 49 10661040 :=
    headBound (by decide) FiniteG3.Head.B01.weight07 FiniteG3.Head.B01.complete07 c07
  have c08 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p08 = 0 := by decide +kernel
  have p08 : BudgetOn Table.bits tableWidth 181 49 50 0 :=
    headBound (by decide) FiniteG3.Head.B01.weight08 FiniteG3.Head.B01.complete08 c08
  have c09 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p09 = 0 := by decide +kernel
  have p09 : BudgetOn Table.bits tableWidth 181 50 52 0 :=
    headBound (by decide) FiniteG3.Head.B01.weight09 FiniteG3.Head.B01.complete09 c09
  have c10 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p10 = 0 := by decide +kernel
  have p10 : BudgetOn Table.bits tableWidth 181 52 53 0 :=
    headBound (by decide) FiniteG3.Head.B01.weight10 FiniteG3.Head.B01.complete10 c10
  have c11 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p11 = 24071 := by decide +kernel
  have p11 : BudgetOn Table.bits tableWidth 181 53 55 9291406 :=
    headBound (by decide) FiniteG3.Head.B01.weight11 FiniteG3.Head.B01.complete11 c11
  have c12 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p12 = 0 := by decide +kernel
  have p12 : BudgetOn Table.bits tableWidth 181 55 57 0 :=
    headBound (by decide) FiniteG3.Head.B01.weight12 FiniteG3.Head.B01.complete12 c12
  have c13 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p13 = 0 := by decide +kernel
  have p13 : BudgetOn Table.bits tableWidth 181 57 59 0 :=
    headBound (by decide) FiniteG3.Head.B01.weight13 FiniteG3.Head.B01.complete13 c13
  have c14 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p14 = 21559 := by decide +kernel
  have p14 : BudgetOn Table.bits tableWidth 181 59 60 8257097 :=
    headBound (by decide) FiniteG3.Head.B01.weight14 FiniteG3.Head.B01.complete14 c14
  have c15 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p15 = 20889 := by decide +kernel
  have p15 : BudgetOn Table.bits tableWidth 181 60 62 7979598 :=
    headBound (by decide) FiniteG3.Head.B01.weight15 FiniteG3.Head.B01.complete15 c15
  have c16 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p16 = 0 := by decide +kernel
  have p16 : BudgetOn Table.bits tableWidth 181 62 64 0 :=
    headBound (by decide) FiniteG3.Head.B01.weight16 FiniteG3.Head.B01.complete16 c16
  have c17 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p17 = 0 := by decide +kernel
  have p17 : BudgetOn Table.bits tableWidth 181 64 66 0 :=
    headBound (by decide) FiniteG3.Head.B01.weight17 FiniteG3.Head.B01.complete17 c17
  have c18 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p18 = 19065 := by decide +kernel
  have p18 : BudgetOn Table.bits tableWidth 181 66 68 7225635 :=
    headBound (by decide) FiniteG3.Head.B01.weight18 FiniteG3.Head.B01.complete18 c18
  have c19 : exactCost Table.bits tableWidth FiniteG3.Head.B01.p19 = 0 := by decide +kernel
  have p19 : BudgetOn Table.bits tableWidth 181 68 71 0 :=
    headBound (by decide) FiniteG3.Head.B01.weight19 FiniteG3.Head.B01.complete19 c19
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 (BudgetOn.join (by decide) (by decide) p03 p04))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p05 p06) (BudgetOn.join (by decide) (by decide) p07 (BudgetOn.join (by decide) (by decide) p08 p09)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p10 p11) (BudgetOn.join (by decide) (by decide) p12 (BudgetOn.join (by decide) (by decide) p13 p14))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p15 p16) (BudgetOn.join (by decide) (by decide) p17 (BudgetOn.join (by decide) (by decide) p18 p19)))))

end FiniteG3.Row181.B01
