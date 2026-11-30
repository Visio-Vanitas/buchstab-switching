import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 76009 through 78438

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B43

def p00 : List ℕ := [76031, 76039, 76079, 76081, 76091, 76099, 76103, 76123, 76129, 76147, 76157, 76159, 76163, 76207, 76213, 76231, 76243, 76249, 76253, 76259, 76261, 76283, 76289, 76303, 76333, 76343, 76367, 76369, 76379, 76387, 76403, 76421, 76423, 76441, 76463, 76471, 76481, 76487, 76493, 76507, 76511, 76519, 76537, 76541, 76543, 76561, 76579, 76597, 76603, 76607, 76631, 76649, 76651, 76667, 76673, 76679, 76697, 76717, 76733, 76753, 76757, 76771, 76777, 76781, 76801, 76819, 76829, 76831, 76837, 76847, 76871, 76873, 76883, 76907, 76913, 76919, 76943, 76949, 76961, 76963, 76991, 77003, 77017, 77023, 77029, 77041, 77047, 77069, 77081, 77093, 77101, 77137, 77141, 77153, 77167, 77171, 77191, 77201, 77213, 77237, 77239, 77243, 77249, 77261, 77263, 77267, 77269, 77279, 77291, 77317, 77323, 77339, 77347, 77351, 77359, 77369, 77377, 77383, 77417, 77419, 77431, 77447, 77471, 77477, 77479, 77489, 77491, 77509]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 76009 ≤ q) (hh : q < 77513) :
    q ∈ p00 := by
  exact listed (lo := 76009) (hi := 77513) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 76009 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 77513 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 155) ≤ (76009 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [77513, 77521, 77527, 77543, 77549, 77551, 77557, 77563, 77569, 77573, 77587, 77591, 77611, 77617, 77621, 77641, 77647, 77659, 77681, 77687, 77689, 77699, 77711, 77713, 77719, 77723, 77731, 77743, 77747, 77761, 77773, 77783, 77797, 77801, 77813, 77839, 77849, 77863, 77867, 77893, 77899, 77929, 77933, 77951, 77969, 77977, 77983, 77999, 78007, 78017, 78031, 78041, 78049, 78059, 78079, 78101, 78121, 78137, 78139, 78157, 78163, 78167, 78173, 78179, 78191, 78193, 78203, 78229, 78233, 78241, 78259, 78277, 78283, 78301, 78307, 78311, 78317, 78341, 78347, 78367, 78401, 78427, 78437]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 77513 ≤ q) (hh : q < 78439) :
    q ∈ p01 := by
  exact listed (lo := 77513) (hi := 78439) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 77513 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 78439 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 155) ≤ (77513 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B43
