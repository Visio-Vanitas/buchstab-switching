import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 64939 through 67014

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B38

def p00 : List ℕ := [64951, 64969, 64997, 65003, 65011, 65027, 65029, 65033, 65053, 65063, 65071, 65089, 65099, 65101, 65111, 65119, 65123, 65129, 65141, 65147, 65167, 65171, 65173, 65179, 65183, 65203, 65213, 65239, 65257, 65267, 65269, 65287, 65293, 65309, 65323, 65327, 65353, 65357, 65371, 65381, 65393, 65407, 65413, 65419, 65423, 65437, 65447, 65449, 65479, 65497, 65519, 65521, 65537, 65539, 65543, 65551, 65557, 65563, 65579, 65581, 65587, 65599, 65609, 65617, 65629, 65633, 65647, 65651, 65657, 65677, 65687, 65699, 65701, 65707, 65713, 65717, 65719, 65729, 65731, 65761, 65777, 65789, 65809, 65827, 65831, 65837, 65839, 65843, 65851, 65867, 65881, 65899, 65921, 65927, 65929, 65951, 65957, 65963, 65981, 65983, 65993, 66029, 66037, 66041, 66047, 66067, 66071, 66083, 66089, 66103, 66107, 66109, 66137, 66161, 66169, 66173, 66179, 66191, 66221, 66239, 66271, 66293, 66301, 66337, 66343, 66347, 66359, 66361]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 64939 ≤ q) (hh : q < 66373) :
    q ∈ p00 := by
  exact listed (lo := 64939) (hi := 66373) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 64939 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 66373 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 160) ≤ (64939 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [66373, 66377, 66383, 66403, 66413, 66431, 66449, 66457, 66463, 66467, 66491, 66499, 66509, 66523, 66529, 66533, 66541, 66553, 66569, 66571, 66587, 66593, 66601, 66617, 66629, 66643, 66653, 66683, 66697, 66701, 66713, 66721, 66733, 66739, 66749, 66751, 66763, 66791, 66797, 66809, 66821, 66841, 66851, 66853, 66863, 66877, 66883, 66889, 66919, 66923, 66931, 66943, 66947, 66949, 66959, 66973, 66977, 67003]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 66373 ≤ q) (hh : q < 67015) :
    q ∈ p01 := by
  exact listed (lo := 66373) (hi := 67015) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 66373 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 67015 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 160) ≤ (66373 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B38
