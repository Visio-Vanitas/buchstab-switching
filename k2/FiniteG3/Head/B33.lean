import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 55481 through 57254

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B33

def p00 : List ℕ := [55487, 55501, 55511, 55529, 55541, 55547, 55579, 55589, 55603, 55609, 55619, 55621, 55631, 55633, 55639, 55661, 55663, 55667, 55673, 55681, 55691, 55697, 55711, 55717, 55721, 55733, 55763, 55787, 55793, 55799, 55807, 55813, 55817, 55819, 55823, 55829, 55837, 55843, 55849, 55871, 55889, 55897, 55901, 55903, 55921, 55927, 55931, 55933, 55949, 55967, 55987, 55997, 56003, 56009, 56039, 56041, 56053, 56081, 56087, 56093, 56099, 56101, 56113, 56123, 56131, 56149, 56167, 56171, 56179, 56197, 56207, 56209, 56237, 56239, 56249, 56263, 56267, 56269, 56299, 56311, 56333, 56359, 56369, 56377, 56383, 56393, 56401, 56417, 56431, 56437, 56443, 56453, 56467, 56473, 56477, 56479, 56489, 56501, 56503, 56509, 56519, 56527, 56531, 56533, 56543, 56569, 56591, 56597, 56599, 56611, 56629, 56633, 56659, 56663, 56671, 56681, 56687, 56701, 56711, 56713, 56731, 56737, 56747, 56767, 56773, 56779, 56783, 56807]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 55481 ≤ q) (hh : q < 56809) :
    q ∈ p00 := by
  exact listed (lo := 55481) (hi := 56809) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 55481 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 56809 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 165) ≤ (55481 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [56809, 56813, 56821, 56827, 56843, 56857, 56873, 56891, 56893, 56897, 56909, 56911, 56921, 56923, 56929, 56941, 56951, 56957, 56963, 56983, 56989, 56993, 56999, 57037, 57041, 57047, 57059, 57073, 57077, 57089, 57097, 57107, 57119, 57131, 57139, 57143, 57149, 57163, 57173, 57179, 57191, 57193, 57203, 57221, 57223, 57241, 57251]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 56809 ≤ q) (hh : q < 57255) :
    q ∈ p01 := by
  exact listed (lo := 56809) (hi := 57255) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 56809 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 57255 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 165) ≤ (56809 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B33
