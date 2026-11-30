import FiniteG3.Row29.Sift
import FiniteG3.Tail.All
import FiniteG3.Row29.B00
import FiniteG3.Row29.B01
import FiniteG3.Row29.B02
import FiniteG3.Row29.B03
import FiniteG3.Row29.B04
import FiniteG3.Row29.B05
import FiniteG3.Row29.B06
import FiniteG3.Row29.B07
import FiniteG3.Row29.B08
import FiniteG3.Row29.B09
import FiniteG3.Row29.B10
import FiniteG3.Row29.B11
import FiniteG3.Row29.B12
import FiniteG3.Row29.B13
import FiniteG3.Row29.B14
import FiniteG3.Row29.B15
import FiniteG3.Row29.B16
import FiniteG3.Row29.B17
import FiniteG3.Row29.B18
import FiniteG3.Row29.B19
import FiniteG3.Row29.B20
import FiniteG3.Row29.B21
import FiniteG3.Row29.B22
import FiniteG3.Row29.B23
import FiniteG3.Row29.B24
import FiniteG3.Row29.B25
import FiniteG3.Row29.B26
import FiniteG3.Row29.B27
import FiniteG3.Row29.B28
import FiniteG3.Row29.B29
import FiniteG3.Row29.B30
import FiniteG3.Row29.B31
import FiniteG3.Row29.B32
import FiniteG3.Row29.B33
import FiniteG3.Row29.B34
import FiniteG3.Row29.B35
import FiniteG3.Row29.B36
import FiniteG3.Row29.B37
import FiniteG3.Row29.B38
import FiniteG3.Row29.B39
import FiniteG3.Row29.B40
import FiniteG3.Row29.B41
import FiniteG3.Row29.B42
import FiniteG3.Row29.B43
import FiniteG3.Row29.B44
import FiniteG3.Row29.B45
import FiniteG3.Row29.B46
import FiniteG3.Row29.B47
import FiniteG3.Row29.B48
import FiniteG3.Row29.B49
import FiniteG3.Row29.B50
import FiniteG3.Row29.B51
import FiniteG3.Row29.B52
import FiniteG3.Row29.B53
import FiniteG3.Row29.B54
import FiniteG3.Row29.B55
import FiniteG3.Row29.B56
import FiniteG3.Row29.B57
import FiniteG3.Row29.B58
import FiniteG3.Row29.B59
import FiniteG3.Row29.B60
import FiniteG3.Row29.B61
import FiniteG3.Row29.B62
import FiniteG3.Row29.B63
import FiniteG3.Row29.B64
import FiniteG3.Row29.B65
import FiniteG3.Row29.B66
import FiniteG3.Row29.B67
import FiniteG3.Row29.B68
import FiniteG3.Row29.B69
import FiniteG3.Row29.B70
import FiniteG3.Row29.B71
import FiniteG3.Row29.B72
import FiniteG3.Row29.B73
import FiniteG3.Row29.B74
import FiniteG3.Row29.B75
import FiniteG3.Row29.B76
import FiniteG3.Row29.B77
import FiniteG3.Row29.B78
import FiniteG3.Row29.B79
import FiniteG3.Row29.B80

/-!
# Positive Richert row for wheel base 29

The certified head and tail costs leave a strictly positive margin.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

namespace FiniteG3.Row29.Witness

theorem witness {n : ℕ} (hn : rowStart tableWidth ≤ n) (hN : n ≤ endpoint)
    (hw : ((n % 30030 + 30030 - 29) % 30030).Coprime 30030) : Good n := by
  have hhead : BudgetOn Table.bits tableWidth 29 17 splitPrime 611074899 :=
    (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B00.budget FiniteG3.Row29.B01.budget) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B02.budget (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B03.budget FiniteG3.Row29.B04.budget))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B05.budget FiniteG3.Row29.B06.budget) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B07.budget (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B08.budget FiniteG3.Row29.B09.budget)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B10.budget FiniteG3.Row29.B11.budget) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B12.budget (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B13.budget FiniteG3.Row29.B14.budget))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B15.budget FiniteG3.Row29.B16.budget) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B17.budget (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B18.budget FiniteG3.Row29.B19.budget))))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B20.budget FiniteG3.Row29.B21.budget) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B22.budget (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B23.budget FiniteG3.Row29.B24.budget))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B25.budget FiniteG3.Row29.B26.budget) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B27.budget (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B28.budget FiniteG3.Row29.B29.budget)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B30.budget FiniteG3.Row29.B31.budget) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B32.budget (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B33.budget FiniteG3.Row29.B34.budget))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B35.budget FiniteG3.Row29.B36.budget) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B37.budget (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B38.budget FiniteG3.Row29.B39.budget)))))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B40.budget FiniteG3.Row29.B41.budget) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B42.budget (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B43.budget FiniteG3.Row29.B44.budget))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B45.budget FiniteG3.Row29.B46.budget) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B47.budget (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B48.budget FiniteG3.Row29.B49.budget)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B50.budget FiniteG3.Row29.B51.budget) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B52.budget (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B53.budget FiniteG3.Row29.B54.budget))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B55.budget FiniteG3.Row29.B56.budget) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B57.budget (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B58.budget FiniteG3.Row29.B59.budget))))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B60.budget FiniteG3.Row29.B61.budget) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B62.budget (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B63.budget FiniteG3.Row29.B64.budget))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B65.budget FiniteG3.Row29.B66.budget) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B67.budget (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B68.budget FiniteG3.Row29.B69.budget)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B70.budget FiniteG3.Row29.B71.budget) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B72.budget (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B73.budget FiniteG3.Row29.B74.budget))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B75.budget (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B76.budget FiniteG3.Row29.B77.budget)) (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B78.budget (BudgetOn.join (by decide) (by decide) FiniteG3.Row29.B79.budget FiniteG3.Row29.B80.budget)))))))
  have hbudget : BudgetOn Table.bits tableWidth 29 17 weightEnd 763952334 :=
    hhead.join (by decide) (by decide) (Tail.All.budget Table.bits 29)
  exact positiveRow (by decide)
    (fun i hi => ((Sift.bitsExact i).mp (mem_indices.mp hi).2).2)
    Sift.countExact hbudget (by decide) hn hN hw

end FiniteG3.Row29.Witness
