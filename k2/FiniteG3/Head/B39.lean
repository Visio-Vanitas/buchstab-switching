import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 67015 through 69158

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B39

def p00 : List ℕ := [67021, 67033, 67043, 67049, 67057, 67061, 67073, 67079, 67103, 67121, 67129, 67139, 67141, 67153, 67157, 67169, 67181, 67187, 67189, 67211, 67213, 67217, 67219, 67231, 67247, 67261, 67271, 67273, 67289, 67307, 67339, 67343, 67349, 67369, 67391, 67399, 67409, 67411, 67421, 67427, 67429, 67433, 67447, 67453, 67477, 67481, 67489, 67493, 67499, 67511, 67523, 67531, 67537, 67547, 67559, 67567, 67577, 67579, 67589, 67601, 67607, 67619, 67631, 67651, 67679, 67699, 67709, 67723, 67733, 67741, 67751, 67757, 67759, 67763, 67777, 67783, 67789, 67801, 67807, 67819, 67829, 67843, 67853, 67867, 67883, 67891, 67901, 67927, 67931, 67933, 67939, 67943, 67957, 67961, 67967, 67979, 67987, 67993, 68023, 68041, 68053, 68059, 68071, 68087, 68099, 68111, 68113, 68141, 68147, 68161, 68171, 68207, 68209, 68213, 68219, 68227, 68239, 68261, 68279, 68281, 68311, 68329, 68351, 68371, 68389, 68399, 68437, 68443]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 67015 ≤ q) (hh : q < 68447) :
    q ∈ p00 := by
  exact listed (lo := 67015) (hi := 68447) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 67015 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 68447 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 159) ≤ (67015 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [68447, 68449, 68473, 68477, 68483, 68489, 68491, 68501, 68507, 68521, 68531, 68539, 68543, 68567, 68581, 68597, 68611, 68633, 68639, 68659, 68669, 68683, 68687, 68699, 68711, 68713, 68729, 68737, 68743, 68749, 68767, 68771, 68777, 68791, 68813, 68819, 68821, 68863, 68879, 68881, 68891, 68897, 68899, 68903, 68909, 68917, 68927, 68947, 68963, 68993, 69001, 69011, 69019, 69029, 69031, 69061, 69067, 69073, 69109, 69119, 69127, 69143, 69149, 69151]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 68447 ≤ q) (hh : q < 69159) :
    q ∈ p01 := by
  exact listed (lo := 68447) (hi := 69159) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 68447 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 69159 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 159) ≤ (68447 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B39
