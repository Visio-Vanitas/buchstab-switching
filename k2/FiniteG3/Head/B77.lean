import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 161453 through 163392

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B77

def p00 : List ℕ := [161453, 161459, 161461, 161471, 161503, 161507, 161521, 161527, 161531, 161543, 161561, 161563, 161569, 161573, 161591, 161599, 161611, 161627, 161639, 161641, 161659, 161683, 161717, 161729, 161731, 161741, 161743, 161753, 161761, 161771, 161773, 161779, 161783]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 161453 ≤ q) (hh : q < 161803) :
    q ∈ p00 := by
  exact listed (lo := 161453) (hi := 161803) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 161453 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 161803 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 132) ≤ (161453 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [161807, 161831, 161839, 161869, 161873, 161879, 161881, 161911, 161921, 161923, 161947, 161957, 161969, 161971, 161977, 161983, 161999, 162007, 162011, 162017, 162053, 162059, 162079, 162091, 162109, 162119, 162143, 162209, 162221, 162229, 162251, 162257, 162263, 162269, 162277, 162287, 162289, 162293, 162343, 162359, 162389, 162391, 162413, 162419, 162439, 162451, 162457, 162473, 162493, 162499, 162517, 162523, 162527, 162529, 162553, 162557, 162563, 162577, 162593, 162601, 162611, 162623, 162629, 162641, 162649, 162671, 162677, 162683, 162691, 162703, 162709, 162713, 162727, 162731, 162739, 162749, 162751, 162779, 162787, 162791, 162821, 162823, 162829, 162839, 162847, 162853, 162859, 162881, 162889, 162901, 162907, 162917, 162937, 162947, 162971, 162973, 162989, 162997, 163003, 163019, 163021, 163027, 163061, 163063, 163109, 163117, 163127, 163129, 163147, 163151, 163169, 163171, 163181, 163193, 163199, 163211, 163223, 163243, 163249, 163259, 163307, 163309, 163321, 163327, 163337, 163351, 163363, 163367]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 161803 ≤ q) (hh : q < 163393) :
    q ∈ p01 := by
  exact listed (lo := 161803) (hi := 163393) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 161803 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 163393 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 131) ≤ (161803 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B77
