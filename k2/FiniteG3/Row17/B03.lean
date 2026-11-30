import FiniteG3.Row17.Table
import FiniteG3.Head.B03

/-!
# Residue maxima for wheel base 17

Richert head bound on primes in [132, 247).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row17.B03

theorem budget : BudgetOn Table.bits tableWidth 17 132 247 50046685 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p00 = 0 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 17 132 136 0 :=
    headBound (by decide) FiniteG3.Head.B03.weight00 FiniteG3.Head.B03.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p01 = 18252 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 17 136 141 6497712 :=
    headBound (by decide) FiniteG3.Head.B03.weight01 FiniteG3.Head.B03.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p02 = 0 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 17 141 145 0 :=
    headBound (by decide) FiniteG3.Head.B03.weight02 FiniteG3.Head.B03.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p03 = 8472 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 17 145 150 2999088 :=
    headBound (by decide) FiniteG3.Head.B03.weight03 FiniteG3.Head.B03.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p04 = 8320 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 17 150 154 2936960 :=
    headBound (by decide) FiniteG3.Head.B03.weight04 FiniteG3.Head.B03.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p05 = 7997 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 17 154 159 2814944 :=
    headBound (by decide) FiniteG3.Head.B03.weight05 FiniteG3.Head.B03.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p06 = 7736 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 17 159 164 2715336 :=
    headBound (by decide) FiniteG3.Head.B03.weight06 FiniteG3.Head.B03.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p07 = 7552 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 17 164 170 2643200 :=
    headBound (by decide) FiniteG3.Head.B03.weight07 FiniteG3.Head.B03.complete07 c07
  have c08 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p08 = 7308 := by decide +kernel
  have p08 : BudgetOn Table.bits tableWidth 17 170 175 2550492 :=
    headBound (by decide) FiniteG3.Head.B03.weight08 FiniteG3.Head.B03.complete08 c08
  have c09 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p09 = 7036 := by decide +kernel
  have p09 : BudgetOn Table.bits tableWidth 17 175 181 2448528 :=
    headBound (by decide) FiniteG3.Head.B03.weight09 FiniteG3.Head.B03.complete09 c09
  have c10 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p10 = 6933 := by decide +kernel
  have p10 : BudgetOn Table.bits tableWidth 17 181 187 2405751 :=
    headBound (by decide) FiniteG3.Head.B03.weight10 FiniteG3.Head.B03.complete10 c10
  have c11 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p11 = 6616 := by decide +kernel
  have p11 : BudgetOn Table.bits tableWidth 17 187 192 2289136 :=
    headBound (by decide) FiniteG3.Head.B03.weight11 FiniteG3.Head.B03.complete11 c11
  have c12 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p12 = 12908 := by decide +kernel
  have p12 : BudgetOn Table.bits tableWidth 17 192 199 4453260 :=
    headBound (by decide) FiniteG3.Head.B03.weight12 FiniteG3.Head.B03.complete12 c12
  have c13 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p13 = 6335 := by decide +kernel
  have p13 : BudgetOn Table.bits tableWidth 17 199 205 2179240 :=
    headBound (by decide) FiniteG3.Head.B03.weight13 FiniteG3.Head.B03.complete13 c13
  have c14 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p14 = 0 := by decide +kernel
  have p14 : BudgetOn Table.bits tableWidth 17 205 211 0 :=
    headBound (by decide) FiniteG3.Head.B03.weight14 FiniteG3.Head.B03.complete14 c14
  have c15 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p15 = 5978 := by decide +kernel
  have p15 : BudgetOn Table.bits tableWidth 17 211 218 2044476 :=
    headBound (by decide) FiniteG3.Head.B03.weight15 FiniteG3.Head.B03.complete15 c15
  have c16 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p16 = 5651 := by decide +kernel
  have p16 : BudgetOn Table.bits tableWidth 17 218 225 1926991 :=
    headBound (by decide) FiniteG3.Head.B03.weight16 FiniteG3.Head.B03.complete16 c16
  have c17 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p17 = 11067 := by decide +kernel
  have p17 : BudgetOn Table.bits tableWidth 17 225 232 3762780 :=
    headBound (by decide) FiniteG3.Head.B03.weight17 FiniteG3.Head.B03.complete17 c17
  have c18 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p18 = 10675 := by decide +kernel
  have p18 : BudgetOn Table.bits tableWidth 17 232 240 3618825 :=
    headBound (by decide) FiniteG3.Head.B03.weight18 FiniteG3.Head.B03.complete18 c18
  have c19 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p19 = 5207 := by decide +kernel
  have p19 : BudgetOn Table.bits tableWidth 17 240 247 1759966 :=
    headBound (by decide) FiniteG3.Head.B03.weight19 FiniteG3.Head.B03.complete19 c19
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 (BudgetOn.join (by decide) (by decide) p03 p04))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p05 p06) (BudgetOn.join (by decide) (by decide) p07 (BudgetOn.join (by decide) (by decide) p08 p09)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p10 p11) (BudgetOn.join (by decide) (by decide) p12 (BudgetOn.join (by decide) (by decide) p13 p14))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p15 p16) (BudgetOn.join (by decide) (by decide) p17 (BudgetOn.join (by decide) (by decide) p18 p19)))))

end FiniteG3.Row17.B03
