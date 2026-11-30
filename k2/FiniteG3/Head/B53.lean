import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 100741 through 102232

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B53

def p00 : List ℕ := [100741, 100747, 100769, 100787, 100799, 100801, 100811, 100823, 100829, 100847, 100853]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 100741 ≤ q) (hh : q < 100904) :
    q ∈ p00 := by
  exact listed (lo := 100741) (hi := 100904) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 100741 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 100904 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 147) ≤ (100741 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [100907, 100913, 100927, 100931, 100937, 100943, 100957, 100981, 100987, 100999, 101009, 101021, 101027, 101051, 101063, 101081, 101089, 101107, 101111, 101113, 101117, 101119, 101141, 101149, 101159, 101161, 101173, 101183, 101197, 101203, 101207, 101209, 101221, 101267, 101273, 101279, 101281, 101287, 101293, 101323, 101333, 101341, 101347, 101359, 101363, 101377, 101383, 101399, 101411, 101419, 101429, 101449, 101467, 101477, 101483, 101489, 101501, 101503, 101513, 101527, 101531, 101533, 101537, 101561, 101573, 101581, 101599, 101603, 101611, 101627, 101641, 101653, 101663, 101681, 101693, 101701, 101719, 101723, 101737, 101741, 101747, 101749, 101771, 101789, 101797, 101807, 101833, 101837, 101839, 101863, 101869, 101873, 101879, 101891, 101917, 101921, 101929, 101939, 101957, 101963, 101977, 101987, 101999, 102001, 102013, 102019, 102023, 102031, 102043, 102059, 102061, 102071, 102077, 102079, 102101, 102103, 102107, 102121, 102139, 102149, 102161, 102181, 102191, 102197, 102199, 102203, 102217, 102229]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 100904 ≤ q) (hh : q < 102233) :
    q ∈ p01 := by
  exact listed (lo := 100904) (hi := 102233) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 100904 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 102233 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 146) ≤ (100904 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B53
