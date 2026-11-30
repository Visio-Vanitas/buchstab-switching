import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 59086 through 60975

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B35

def p00 : List ℕ := [59093, 59107, 59113, 59119, 59123, 59141, 59149, 59159, 59167, 59183, 59197, 59207, 59209, 59219, 59221, 59233, 59239, 59243, 59263, 59273, 59281, 59333, 59341, 59351, 59357, 59359, 59369, 59377, 59387, 59393, 59399, 59407, 59417, 59419, 59441, 59443, 59447, 59453, 59467, 59471, 59473, 59497, 59509, 59513, 59539, 59557, 59561, 59567, 59581, 59611, 59617, 59621, 59627, 59629, 59651, 59659, 59663, 59669, 59671, 59693, 59699, 59707, 59723, 59729, 59743, 59747, 59753, 59771, 59779, 59791, 59797, 59809, 59833, 59863, 59879, 59887, 59921, 59929, 59951, 59957, 59971, 59981, 59999, 60013, 60017, 60029, 60037, 60041, 60077, 60083, 60089, 60091, 60101, 60103, 60107, 60127, 60133, 60139, 60149, 60161, 60167, 60169, 60209, 60217, 60223, 60251, 60257, 60259, 60271, 60289, 60293, 60317, 60331, 60337, 60343, 60353, 60373, 60383, 60397, 60413, 60427, 60443, 60449, 60457, 60493, 60497, 60509, 60521]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 59086 ≤ q) (hh : q < 60527) :
    q ∈ p00 := by
  exact listed (lo := 59086) (hi := 60527) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 59086 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 60527 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 163) ≤ (59086 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [60527, 60539, 60589, 60601, 60607, 60611, 60617, 60623, 60631, 60637, 60647, 60649, 60659, 60661, 60679, 60689, 60703, 60719, 60727, 60733, 60737, 60757, 60761, 60763, 60773, 60779, 60793, 60811, 60821, 60859, 60869, 60887, 60889, 60899, 60901, 60913, 60917, 60919, 60923, 60937, 60943, 60953, 60961]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 60527 ≤ q) (hh : q < 60976) :
    q ∈ p01 := by
  exact listed (lo := 60527) (hi := 60976) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 60527 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 60976 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 163) ≤ (60527 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B35
