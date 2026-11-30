import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 107069 through 108958

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B56

def p00 : List ℕ := [107069, 107071, 107077, 107089, 107099, 107101, 107119, 107123, 107137, 107171, 107183, 107197, 107201, 107209, 107227, 107243, 107251, 107269, 107273, 107279, 107309, 107323, 107339, 107347, 107351, 107357, 107377, 107441, 107449, 107453]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 107069 ≤ q) (hh : q < 107461) :
    q ∈ p00 := by
  exact listed (lo := 107069) (hi := 107461) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 107069 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 107461 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 145) ≤ (107069 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [107467, 107473, 107507, 107509, 107563, 107581, 107599, 107603, 107609, 107621, 107641, 107647, 107671, 107687, 107693, 107699, 107713, 107717, 107719, 107741, 107747, 107761, 107773, 107777, 107791, 107827, 107837, 107839, 107843, 107857, 107867, 107873, 107881, 107897, 107903, 107923, 107927, 107941, 107951, 107971, 107981, 107999, 108007, 108011, 108013, 108023, 108037, 108041, 108061, 108079, 108089, 108107, 108109, 108127, 108131, 108139, 108161, 108179, 108187, 108191, 108193, 108203, 108211, 108217, 108223, 108233, 108247, 108263, 108271, 108287, 108289, 108293, 108301, 108343, 108347, 108359, 108377, 108379, 108401, 108413, 108421, 108439, 108457, 108461, 108463, 108497, 108499, 108503, 108517, 108529, 108533, 108541, 108553, 108557, 108571, 108587, 108631, 108637, 108643, 108649, 108677, 108707, 108709, 108727, 108739, 108751, 108761, 108769, 108791, 108793, 108799, 108803, 108821, 108827, 108863, 108869, 108877, 108881, 108883, 108887, 108893, 108907, 108917, 108923, 108929, 108943, 108947, 108949]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 107461 ≤ q) (hh : q < 108959) :
    q ∈ p01 := by
  exact listed (lo := 107461) (hi := 108959) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 107461 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 108959 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 144) ≤ (107461 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B56
