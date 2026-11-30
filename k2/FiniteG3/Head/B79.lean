import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 166613 through 168598

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B79

def p00 : List ℕ := [166613, 166619, 166627, 166631, 166643, 166657, 166667, 166669, 166679, 166693, 166703, 166723, 166739, 166741, 166781, 166783, 166799, 166807, 166823, 166841, 166843, 166847, 166849, 166853, 166861, 166867, 166871, 166909, 166919, 166931, 166949, 166967, 166973]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 166613 ≤ q) (hh : q < 166977) :
    q ∈ p00 := by
  exact listed (lo := 166613) (hi := 166977) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 166613 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 166977 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 131) ≤ (166613 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [166979, 166987, 167009, 167017, 167021, 167023, 167033, 167039, 167047, 167051, 167071, 167077, 167081, 167087, 167099, 167107, 167113, 167117, 167119, 167149, 167159, 167173, 167177, 167191, 167197, 167213, 167221, 167249, 167261, 167267, 167269, 167309, 167311, 167317, 167329, 167339, 167341, 167381, 167393, 167407, 167413, 167423, 167429, 167437, 167441, 167443, 167449, 167471, 167483, 167491, 167521, 167537, 167543, 167593, 167597, 167611, 167621, 167623, 167627, 167633, 167641, 167663, 167677, 167683, 167711, 167729, 167747, 167759, 167771, 167777, 167779, 167801, 167809, 167861, 167863, 167873, 167879, 167887, 167891, 167899, 167911, 167917, 167953, 167971, 167987, 168013, 168023, 168029, 168037, 168043, 168067, 168071, 168083, 168089, 168109, 168127, 168143, 168151, 168193, 168197, 168211, 168227, 168247, 168253, 168263, 168269, 168277, 168281, 168293, 168323, 168331, 168347, 168353, 168391, 168409, 168433, 168449, 168451, 168457, 168463, 168481, 168491, 168499, 168523, 168527, 168533, 168541, 168559]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 166977 ≤ q) (hh : q < 168599) :
    q ∈ p01 := by
  exact listed (lo := 166977) (hi := 168599) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 166977 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 168599 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 130) ≤ (166977 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B79
