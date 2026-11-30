import FiniteG3.Row41.Table
import FiniteG3.Head.B03

/-!
# Residue maxima for wheel base 41

Richert head bound on primes in [132, 247).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row41.B03

theorem budget : BudgetOn Table.bits tableWidth 41 132 247 50106510 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p00 = 0 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 41 132 136 0 :=
    headBound (by decide) FiniteG3.Head.B03.weight00 FiniteG3.Head.B03.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p01 = 18289 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 41 136 141 6510884 :=
    headBound (by decide) FiniteG3.Head.B03.weight01 FiniteG3.Head.B03.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p02 = 0 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 41 141 145 0 :=
    headBound (by decide) FiniteG3.Head.B03.weight02 FiniteG3.Head.B03.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p03 = 8447 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 41 145 150 2990238 :=
    headBound (by decide) FiniteG3.Head.B03.weight03 FiniteG3.Head.B03.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p04 = 8354 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 41 150 154 2948962 :=
    headBound (by decide) FiniteG3.Head.B03.weight04 FiniteG3.Head.B03.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p05 = 7995 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 41 154 159 2814240 :=
    headBound (by decide) FiniteG3.Head.B03.weight05 FiniteG3.Head.B03.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p06 = 7753 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 41 159 164 2721303 :=
    headBound (by decide) FiniteG3.Head.B03.weight06 FiniteG3.Head.B03.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p07 = 7542 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 41 164 170 2639700 :=
    headBound (by decide) FiniteG3.Head.B03.weight07 FiniteG3.Head.B03.complete07 c07
  have c08 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p08 = 7318 := by decide +kernel
  have p08 : BudgetOn Table.bits tableWidth 41 170 175 2553982 :=
    headBound (by decide) FiniteG3.Head.B03.weight08 FiniteG3.Head.B03.complete08 c08
  have c09 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p09 = 7053 := by decide +kernel
  have p09 : BudgetOn Table.bits tableWidth 41 175 181 2454444 :=
    headBound (by decide) FiniteG3.Head.B03.weight09 FiniteG3.Head.B03.complete09 c09
  have c10 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p10 = 6929 := by decide +kernel
  have p10 : BudgetOn Table.bits tableWidth 41 181 187 2404363 :=
    headBound (by decide) FiniteG3.Head.B03.weight10 FiniteG3.Head.B03.complete10 c10
  have c11 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p11 = 6609 := by decide +kernel
  have p11 : BudgetOn Table.bits tableWidth 41 187 192 2286714 :=
    headBound (by decide) FiniteG3.Head.B03.weight11 FiniteG3.Head.B03.complete11 c11
  have c12 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p12 = 12931 := by decide +kernel
  have p12 : BudgetOn Table.bits tableWidth 41 192 199 4461195 :=
    headBound (by decide) FiniteG3.Head.B03.weight12 FiniteG3.Head.B03.complete12 c12
  have c13 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p13 = 6366 := by decide +kernel
  have p13 : BudgetOn Table.bits tableWidth 41 199 205 2189904 :=
    headBound (by decide) FiniteG3.Head.B03.weight13 FiniteG3.Head.B03.complete13 c13
  have c14 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p14 = 0 := by decide +kernel
  have p14 : BudgetOn Table.bits tableWidth 41 205 211 0 :=
    headBound (by decide) FiniteG3.Head.B03.weight14 FiniteG3.Head.B03.complete14 c14
  have c15 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p15 = 5965 := by decide +kernel
  have p15 : BudgetOn Table.bits tableWidth 41 211 218 2040030 :=
    headBound (by decide) FiniteG3.Head.B03.weight15 FiniteG3.Head.B03.complete15 c15
  have c16 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p16 = 5641 := by decide +kernel
  have p16 : BudgetOn Table.bits tableWidth 41 218 225 1923581 :=
    headBound (by decide) FiniteG3.Head.B03.weight16 FiniteG3.Head.B03.complete16 c16
  have c17 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p17 = 11074 := by decide +kernel
  have p17 : BudgetOn Table.bits tableWidth 41 225 232 3765160 :=
    headBound (by decide) FiniteG3.Head.B03.weight17 FiniteG3.Head.B03.complete17 c17
  have c18 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p18 = 10710 := by decide +kernel
  have p18 : BudgetOn Table.bits tableWidth 41 232 240 3630690 :=
    headBound (by decide) FiniteG3.Head.B03.weight18 FiniteG3.Head.B03.complete18 c18
  have c19 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p19 = 5240 := by decide +kernel
  have p19 : BudgetOn Table.bits tableWidth 41 240 247 1771120 :=
    headBound (by decide) FiniteG3.Head.B03.weight19 FiniteG3.Head.B03.complete19 c19
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 (BudgetOn.join (by decide) (by decide) p03 p04))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p05 p06) (BudgetOn.join (by decide) (by decide) p07 (BudgetOn.join (by decide) (by decide) p08 p09)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p10 p11) (BudgetOn.join (by decide) (by decide) p12 (BudgetOn.join (by decide) (by decide) p13 p14))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p15 p16) (BudgetOn.join (by decide) (by decide) p17 (BudgetOn.join (by decide) (by decide) p18 p19)))))

end FiniteG3.Row41.B03
