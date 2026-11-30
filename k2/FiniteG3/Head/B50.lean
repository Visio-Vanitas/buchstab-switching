import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 94621 through 96156

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B50

def p00 : List ℕ := [94621, 94649, 94651, 94687, 94693, 94709, 94723, 94727]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 94621 ≤ q) (hh : q < 94747) :
    q ∈ p00 := by
  exact listed (lo := 94621) (hi := 94747) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 94621 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 94747 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 149) ≤ (94621 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [94747, 94771, 94777, 94781, 94789, 94793, 94811, 94819, 94823, 94837, 94841, 94847, 94849, 94873, 94889, 94903, 94907, 94933, 94949, 94951, 94961, 94993, 94999, 95003, 95009, 95021, 95027, 95063, 95071, 95083, 95087, 95089, 95093, 95101, 95107, 95111, 95131, 95143, 95153, 95177, 95189, 95191, 95203, 95213, 95219, 95231, 95233, 95239, 95257, 95261, 95267, 95273, 95279, 95287, 95311, 95317, 95327, 95339, 95369, 95383, 95393, 95401, 95413, 95419, 95429, 95441, 95443, 95461, 95467, 95471, 95479, 95483, 95507, 95527, 95531, 95539, 95549, 95561, 95569, 95581, 95597, 95603, 95617, 95621, 95629, 95633, 95651, 95701, 95707, 95713, 95717, 95723, 95731, 95737, 95747, 95773, 95783, 95789, 95791, 95801, 95803, 95813, 95819, 95857, 95869, 95873, 95881, 95891, 95911, 95917, 95923, 95929, 95947, 95957, 95959, 95971, 95987, 95989, 96001, 96013, 96017, 96043, 96053, 96059, 96079, 96097, 96137, 96149]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 94747 ≤ q) (hh : q < 96157) :
    q ∈ p01 := by
  exact listed (lo := 94747) (hi := 96157) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 94747 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 96157 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 148) ≤ (94747 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B50
