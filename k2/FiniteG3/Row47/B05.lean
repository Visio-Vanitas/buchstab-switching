import FiniteG3.Row47.Table
import FiniteG3.Head.B05

/-!
# Residue maxima for wheel base 47

Richert head bound on primes in [464, 870).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row47.B05

theorem budget : BudgetOn Table.bits tableWidth 47 464 870 36581640 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p00 = 2741 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 47 464 479 868897 :=
    headBound (by decide) FiniteG3.Head.B05.weight00 FiniteG3.Head.B05.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p01 = 7924 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 47 479 494 2503984 :=
    headBound (by decide) FiniteG3.Head.B05.weight01 FiniteG3.Head.B05.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p02 = 7592 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 47 494 510 2391480 :=
    headBound (by decide) FiniteG3.Head.B05.weight02 FiniteG3.Head.B05.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p03 = 4964 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 47 510 526 1558696 :=
    headBound (by decide) FiniteG3.Head.B05.weight03 FiniteG3.Head.B05.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p04 = 2376 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 47 526 543 743688 :=
    headBound (by decide) FiniteG3.Head.B05.weight04 FiniteG3.Head.B05.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p05 = 4669 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 47 543 560 1456728 :=
    headBound (by decide) FiniteG3.Head.B05.weight05 FiniteG3.Head.B05.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p06 = 9024 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 47 560 578 2806464 :=
    headBound (by decide) FiniteG3.Head.B05.weight06 FiniteG3.Head.B05.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p07 = 4342 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 47 578 597 1346020 :=
    headBound (by decide) FiniteG3.Head.B05.weight07 FiniteG3.Head.B05.complete07 c07
  have c08 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p08 = 8516 := by decide +kernel
  have p08 : BudgetOn Table.bits tableWidth 47 597 616 2631444 :=
    headBound (by decide) FiniteG3.Head.B05.weight08 FiniteG3.Head.B05.complete08 c08
  have c09 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p09 = 6188 := by decide +kernel
  have p09 : BudgetOn Table.bits tableWidth 47 616 635 1905904 :=
    headBound (by decide) FiniteG3.Head.B05.weight09 FiniteG3.Head.B05.complete09 c09
  have c10 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p10 = 7964 := by decide +kernel
  have p10 : BudgetOn Table.bits tableWidth 47 635 656 2444948 :=
    headBound (by decide) FiniteG3.Head.B05.weight10 FiniteG3.Head.B05.complete10 c10
  have c11 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p11 = 5816 := by decide +kernel
  have p11 : BudgetOn Table.bits tableWidth 47 656 677 1779696 :=
    headBound (by decide) FiniteG3.Head.B05.weight11 FiniteG3.Head.B05.complete11 c11
  have c12 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p12 = 5655 := by decide +kernel
  have p12 : BudgetOn Table.bits tableWidth 47 677 698 1724775 :=
    headBound (by decide) FiniteG3.Head.B05.weight12 FiniteG3.Head.B05.complete12 c12
  have c13 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p13 = 5486 := by decide +kernel
  have p13 : BudgetOn Table.bits tableWidth 47 698 721 1667744 :=
    headBound (by decide) FiniteG3.Head.B05.weight13 FiniteG3.Head.B05.complete13 c13
  have c14 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p14 = 7012 := by decide +kernel
  have p14 : BudgetOn Table.bits tableWidth 47 721 744 2124636 :=
    headBound (by decide) FiniteG3.Head.B05.weight14 FiniteG3.Head.B05.complete14 c14
  have c15 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p15 = 5091 := by decide +kernel
  have p15 : BudgetOn Table.bits tableWidth 47 744 767 1537482 :=
    headBound (by decide) FiniteG3.Head.B05.weight15 FiniteG3.Head.B05.complete15 c15
  have c16 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p16 = 4986 := by decide +kernel
  have p16 : BudgetOn Table.bits tableWidth 47 767 792 1500786 :=
    headBound (by decide) FiniteG3.Head.B05.weight16 FiniteG3.Head.B05.complete16 c16
  have c17 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p17 = 4823 := by decide +kernel
  have p17 : BudgetOn Table.bits tableWidth 47 792 817 1446900 :=
    headBound (by decide) FiniteG3.Head.B05.weight17 FiniteG3.Head.B05.complete17 c17
  have c18 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p18 = 7810 := by decide +kernel
  have p18 : BudgetOn Table.bits tableWidth 47 817 843 2335190 :=
    headBound (by decide) FiniteG3.Head.B05.weight18 FiniteG3.Head.B05.complete18 c18
  have c19 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p19 = 6061 := by decide +kernel
  have p19 : BudgetOn Table.bits tableWidth 47 843 870 1806178 :=
    headBound (by decide) FiniteG3.Head.B05.weight19 FiniteG3.Head.B05.complete19 c19
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 (BudgetOn.join (by decide) (by decide) p03 p04))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p05 p06) (BudgetOn.join (by decide) (by decide) p07 (BudgetOn.join (by decide) (by decide) p08 p09)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p10 p11) (BudgetOn.join (by decide) (by decide) p12 (BudgetOn.join (by decide) (by decide) p13 p14))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p15 p16) (BudgetOn.join (by decide) (by decide) p17 (BudgetOn.join (by decide) (by decide) p18 p19)))))

end FiniteG3.Row47.B05
