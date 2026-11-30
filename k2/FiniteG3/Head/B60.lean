import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 115877 through 118104

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B60

def p00 : List ℕ := [115877, 115879, 115883, 115891, 115901, 115903, 115931, 115933, 115963, 115979, 115981, 115987, 116009, 116027, 116041, 116047, 116089, 116099, 116101, 116107, 116113, 116131, 116141, 116159, 116167, 116177, 116189, 116191, 116201, 116239, 116243, 116257, 116269, 116273, 116279, 116293, 116329, 116341, 116351, 116359, 116371, 116381, 116387, 116411, 116423, 116437, 116443, 116447, 116461, 116471, 116483, 116491, 116507, 116531, 116533, 116537, 116539, 116549, 116579, 116593, 116639, 116657, 116663, 116681, 116687, 116689, 116707, 116719, 116731, 116741, 116747, 116789, 116791, 116797, 116803, 116819, 116827, 116833, 116849, 116867, 116881, 116903, 116911, 116923, 116927, 116929, 116933, 116953, 116959, 116969, 116981, 116989, 116993, 117017, 117023, 117037, 117041, 117043, 117053, 117071, 117101, 117109, 117119, 117127, 117133, 117163, 117167, 117191, 117193, 117203, 117209, 117223, 117239, 117241, 117251, 117259, 117269, 117281, 117307, 117319, 117329, 117331, 117353, 117361, 117371, 117373, 117389, 117413]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 115877 ≤ q) (hh : q < 117427) :
    q ∈ p00 := by
  exact listed (lo := 115877) (hi := 117427) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 115877 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 117427 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 142) ≤ (115877 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [117427, 117431, 117437, 117443, 117497, 117499, 117503, 117511, 117517, 117529, 117539, 117541, 117563, 117571, 117577, 117617, 117619, 117643, 117659, 117671, 117673, 117679, 117701, 117703, 117709, 117721, 117727, 117731, 117751, 117757, 117763, 117773, 117779, 117787, 117797, 117809, 117811, 117833, 117839, 117841, 117851, 117877, 117881, 117883, 117889, 117899, 117911, 117917, 117937, 117959, 117973, 117977, 117979, 117989, 117991, 118033, 118037, 118043, 118051, 118057, 118061, 118081, 118093]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 117427 ≤ q) (hh : q < 118105) :
    q ∈ p01 := by
  exact listed (lo := 117427) (hi := 118105) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 117427 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 118105 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 142) ≤ (117427 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B60
