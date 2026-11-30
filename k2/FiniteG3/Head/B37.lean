import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 62926 through 64938

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B37

def p00 : List ℕ := [62927, 62929, 62939, 62969, 62971, 62981, 62983, 62987, 62989, 63029, 63031, 63059, 63067, 63073, 63079, 63097, 63103, 63113, 63127, 63131, 63149, 63179, 63197, 63199, 63211, 63241, 63247, 63277, 63281, 63299, 63311, 63313, 63317, 63331, 63337, 63347, 63353, 63361, 63367, 63377, 63389, 63391, 63397, 63409, 63419, 63421, 63439, 63443, 63463, 63467, 63473, 63487, 63493, 63499, 63521, 63527, 63533, 63541, 63559, 63577, 63587, 63589, 63599, 63601, 63607, 63611, 63617, 63629, 63647, 63649, 63659, 63667, 63671, 63689, 63691, 63697, 63703, 63709, 63719, 63727, 63737, 63743, 63761, 63773, 63781, 63793, 63799, 63803, 63809, 63823, 63839, 63841, 63853, 63857, 63863, 63901, 63907, 63913, 63929, 63949, 63977, 63997, 64007, 64013, 64019, 64033, 64037, 64063, 64067, 64081, 64091, 64109, 64123, 64151, 64153, 64157, 64171, 64187, 64189, 64217, 64223, 64231, 64237, 64271, 64279, 64283, 64301, 64303]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 62926 ≤ q) (hh : q < 64319) :
    q ∈ p00 := by
  exact listed (lo := 62926) (hi := 64319) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 62926 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 64319 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 161) ≤ (62926 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [64319, 64327, 64333, 64373, 64381, 64399, 64403, 64433, 64439, 64451, 64453, 64483, 64489, 64499, 64513, 64553, 64567, 64577, 64579, 64591, 64601, 64609, 64613, 64621, 64627, 64633, 64661, 64663, 64667, 64679, 64693, 64709, 64717, 64747, 64763, 64781, 64783, 64793, 64811, 64817, 64849, 64853, 64871, 64877, 64879, 64891, 64901, 64919, 64921, 64927, 64937]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 64319 ≤ q) (hh : q < 64939) :
    q ∈ p01 := by
  exact listed (lo := 64319) (hi := 64939) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 64319 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 64939 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 161) ≤ (64319 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B37
