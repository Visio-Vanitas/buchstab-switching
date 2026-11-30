import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 113903 through 115876

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B59

def p00 : List ℕ := [113903, 113909, 113921, 113933, 113947, 113957, 113963, 113969, 113983, 113989, 114001, 114013, 114031, 114041, 114043, 114067, 114073, 114077, 114083, 114089, 114113, 114143, 114157, 114161, 114167, 114193, 114197, 114199, 114203, 114217, 114221, 114229, 114259, 114269, 114277, 114281, 114299, 114311, 114319, 114329, 114343, 114371, 114377, 114407, 114419]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 113903 ≤ q) (hh : q < 114445) :
    q ∈ p00 := by
  exact listed (lo := 113903) (hi := 114445) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 113903 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 114445 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 143) ≤ (113903 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [114451, 114467, 114473, 114479, 114487, 114493, 114547, 114553, 114571, 114577, 114593, 114599, 114601, 114613, 114617, 114641, 114643, 114649, 114659, 114661, 114671, 114679, 114689, 114691, 114713, 114743, 114749, 114757, 114761, 114769, 114773, 114781, 114797, 114799, 114809, 114827, 114833, 114847, 114859, 114883, 114889, 114901, 114913, 114941, 114967, 114973, 114997, 115001, 115013, 115019, 115021, 115057, 115061, 115067, 115079, 115099, 115117, 115123, 115127, 115133, 115151, 115153, 115163, 115183, 115201, 115211, 115223, 115237, 115249, 115259, 115279, 115301, 115303, 115309, 115319, 115321, 115327, 115331, 115337, 115343, 115361, 115363, 115399, 115421, 115429, 115459, 115469, 115471, 115499, 115513, 115523, 115547, 115553, 115561, 115571, 115589, 115597, 115601, 115603, 115613, 115631, 115637, 115657, 115663, 115679, 115693, 115727, 115733, 115741, 115751, 115757, 115763, 115769, 115771, 115777, 115781, 115783, 115793, 115807, 115811, 115823, 115831, 115837, 115849, 115853, 115859, 115861, 115873]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 114445 ≤ q) (hh : q < 115877) :
    q ∈ p01 := by
  exact listed (lo := 114445) (hi := 115877) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 114445 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 115877 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 142) ≤ (114445 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B59
