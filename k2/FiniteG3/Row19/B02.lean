import FiniteG3.Row19.Table
import FiniteG3.Head.B02

/-!
# Residue maxima for wheel base 19

Richert head bound on primes in [71, 132).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row19.B02

theorem budget : BudgetOn Table.bits tableWidth 19 71 132 63635571 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p00 = 17798 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 19 71 73 6709846 :=
    headBound (by decide) FiniteG3.Head.B02.weight00 FiniteG3.Head.B02.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p01 = 17362 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 19 73 75 6528112 :=
    headBound (by decide) FiniteG3.Head.B02.weight01 FiniteG3.Head.B02.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p02 = 0 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 19 75 78 0 :=
    headBound (by decide) FiniteG3.Head.B02.weight02 FiniteG3.Head.B02.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p03 = 16060 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 19 78 80 6006440 :=
    headBound (by decide) FiniteG3.Head.B02.weight03 FiniteG3.Head.B02.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p04 = 0 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 19 80 83 0 :=
    headBound (by decide) FiniteG3.Head.B02.weight04 FiniteG3.Head.B02.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p05 = 15259 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 19 83 85 5676348 :=
    headBound (by decide) FiniteG3.Head.B02.weight05 FiniteG3.Head.B02.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p06 = 0 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 19 85 88 0 :=
    headBound (by decide) FiniteG3.Head.B02.weight06 FiniteG3.Head.B02.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p07 = 14241 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 19 88 91 5269170 :=
    headBound (by decide) FiniteG3.Head.B02.weight07 FiniteG3.Head.B02.complete07 c07
  have c08 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p08 = 0 := by decide +kernel
  have p08 : BudgetOn Table.bits tableWidth 19 91 94 0 :=
    headBound (by decide) FiniteG3.Head.B02.weight08 FiniteG3.Head.B02.complete08 c08
  have c09 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p09 = 0 := by decide +kernel
  have p09 : BudgetOn Table.bits tableWidth 19 94 97 0 :=
    headBound (by decide) FiniteG3.Head.B02.weight09 FiniteG3.Head.B02.complete09 c09
  have c10 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p10 = 13105 := by decide +kernel
  have p10 : BudgetOn Table.bits tableWidth 19 97 100 4809535 :=
    headBound (by decide) FiniteG3.Head.B02.weight10 FiniteG3.Head.B02.complete10 c10
  have c11 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p11 = 12533 := by decide +kernel
  have p11 : BudgetOn Table.bits tableWidth 19 100 103 4587078 :=
    headBound (by decide) FiniteG3.Head.B02.weight11 FiniteG3.Head.B02.complete11 c11
  have c12 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p12 = 12312 := by decide +kernel
  have p12 : BudgetOn Table.bits tableWidth 19 103 106 4493880 :=
    headBound (by decide) FiniteG3.Head.B02.weight12 FiniteG3.Head.B02.complete12 c12
  have c13 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p13 = 11823 := by decide +kernel
  have p13 : BudgetOn Table.bits tableWidth 19 106 109 4303572 :=
    headBound (by decide) FiniteG3.Head.B02.weight13 FiniteG3.Head.B02.complete13 c13
  have c14 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p14 = 11574 := by decide +kernel
  have p14 : BudgetOn Table.bits tableWidth 19 109 113 4201362 :=
    headBound (by decide) FiniteG3.Head.B02.weight14 FiniteG3.Head.B02.complete14 c14
  have c15 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p15 = 11168 := by decide +kernel
  have p15 : BudgetOn Table.bits tableWidth 19 113 116 4042816 :=
    headBound (by decide) FiniteG3.Head.B02.weight15 FiniteG3.Head.B02.complete15 c15
  have c16 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p16 = 0 := by decide +kernel
  have p16 : BudgetOn Table.bits tableWidth 19 116 120 0 :=
    headBound (by decide) FiniteG3.Head.B02.weight16 FiniteG3.Head.B02.complete16 c16
  have c17 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p17 = 0 := by decide +kernel
  have p17 : BudgetOn Table.bits tableWidth 19 120 124 0 :=
    headBound (by decide) FiniteG3.Head.B02.weight17 FiniteG3.Head.B02.complete17 c17
  have c18 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p18 = 9944 := by decide +kernel
  have p18 : BudgetOn Table.bits tableWidth 19 124 128 3569896 :=
    headBound (by decide) FiniteG3.Head.B02.weight18 FiniteG3.Head.B02.complete18 c18
  have c19 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p19 = 9602 := by decide +kernel
  have p19 : BudgetOn Table.bits tableWidth 19 128 132 3437516 :=
    headBound (by decide) FiniteG3.Head.B02.weight19 FiniteG3.Head.B02.complete19 c19
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 (BudgetOn.join (by decide) (by decide) p03 p04))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p05 p06) (BudgetOn.join (by decide) (by decide) p07 (BudgetOn.join (by decide) (by decide) p08 p09)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p10 p11) (BudgetOn.join (by decide) (by decide) p12 (BudgetOn.join (by decide) (by decide) p13 p14))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p15 p16) (BudgetOn.join (by decide) (by decide) p17 (BudgetOn.join (by decide) (by decide) p18 p19)))))

end FiniteG3.Row19.B02
