import FiniteG3.Tail.B00
import FiniteG3.Tail.B01
import FiniteG3.Tail.B02
import FiniteG3.Tail.B03
import FiniteG3.Tail.B04
import FiniteG3.Tail.B05
import FiniteG3.Tail.B06
import FiniteG3.Tail.B07
import FiniteG3.Tail.B08
import FiniteG3.Tail.B09
import FiniteG3.Tail.B10
import FiniteG3.Tail.B11
import FiniteG3.Tail.B12
import FiniteG3.Tail.B13
import FiniteG3.Tail.B14

/-!
# Shared tail bound

The sum of the certified consecutive tail charges applies to every wheel row.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

namespace FiniteG3.Tail.All

theorem budget (bits b : ℕ) : BudgetOn bits tableWidth b splitPrime weightEnd 152877435 :=
  (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (FiniteG3.Tail.B00.budget bits b) (BudgetOn.join (by decide) (by decide) (FiniteG3.Tail.B01.budget bits b) (FiniteG3.Tail.B02.budget bits b))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (FiniteG3.Tail.B03.budget bits b) (FiniteG3.Tail.B04.budget bits b)) (BudgetOn.join (by decide) (by decide) (FiniteG3.Tail.B05.budget bits b) (FiniteG3.Tail.B06.budget bits b)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (FiniteG3.Tail.B07.budget bits b) (FiniteG3.Tail.B08.budget bits b)) (BudgetOn.join (by decide) (by decide) (FiniteG3.Tail.B09.budget bits b) (FiniteG3.Tail.B10.budget bits b))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (FiniteG3.Tail.B11.budget bits b) (FiniteG3.Tail.B12.budget bits b)) (BudgetOn.join (by decide) (by decide) (FiniteG3.Tail.B13.budget bits b) (FiniteG3.Tail.B14.budget bits b)))))

end FiniteG3.Tail.All
