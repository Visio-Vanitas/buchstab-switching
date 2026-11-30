import FiniteG3.Small.Pairs
import FiniteG3.Small.W64
import FiniteG3.Small.W128
import FiniteG3.Small.W384
import FiniteG3.Small.W2048
import FiniteG3.Small.W32768

/-!
# Coverage below the main wheel table

Consecutive rough bridges extend the initial prime-pair range.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

namespace FiniteG3.Small.All

theorem witness (n : ℕ) (hn : 4 ≤ n) (he : Even n) (hu : n < rowStart tableWidth) : Good n := by
  by_cases h32768 : rowStart 32768 ≤ n
  · exact FiniteG3.Small.W32768.witness n he h32768 (hu
      |>.trans_le (by decide : 174173970153 ≤ 683 ^ 4))
  by_cases h2048 : rowStart 2048 ≤ n
  · exact FiniteG3.Small.W2048.witness n he h2048 (Nat.lt_of_not_ge h32768
      |>.trans_le (by decide : 983993193 ≤ 227 ^ 4))
  by_cases h384 : rowStart 384 ≤ n
  · exact FiniteG3.Small.W384.witness n he h384 (Nat.lt_of_not_ge h2048
      |>.trans_le (by decide : 61471593 ≤ 89 ^ 4))
  by_cases h128 : rowStart 128 ≤ n
  · exact FiniteG3.Small.W128.witness n he h128 (Nat.lt_of_not_ge h384
      |>.trans_le (by decide : 11501673 ≤ 61 ^ 4))
  by_cases h64 : rowStart 64 ≤ n
  · exact FiniteG3.Small.W64.witness n he h64 (Nat.lt_of_not_ge h128
      |>.trans_le (by decide : 3813993 ≤ 47 ^ 4))
  exact Pairs.witness n hn he (Nat.lt_of_not_ge h64)

end FiniteG3.Small.All
