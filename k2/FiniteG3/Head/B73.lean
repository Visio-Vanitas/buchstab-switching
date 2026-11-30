import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 151643 through 153468

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B73

def p00 : List ℕ := [151643, 151651, 151667, 151673, 151681, 151687, 151693, 151703, 151717, 151729, 151733, 151769, 151771, 151783, 151787, 151799, 151813, 151817, 151841, 151847, 151849, 151871, 151883, 151897, 151901, 151903, 151909]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 151643 ≤ q) (hh : q < 151929) :
    q ∈ p00 := by
  exact listed (lo := 151643) (hi := 151929) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 151643 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 151929 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 134) ≤ (151643 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [151937, 151939, 151967, 151969, 152003, 152017, 152027, 152029, 152039, 152041, 152063, 152077, 152081, 152083, 152093, 152111, 152123, 152147, 152183, 152189, 152197, 152203, 152213, 152219, 152231, 152239, 152249, 152267, 152287, 152293, 152297, 152311, 152363, 152377, 152381, 152389, 152393, 152407, 152417, 152419, 152423, 152429, 152441, 152443, 152459, 152461, 152501, 152519, 152531, 152533, 152539, 152563, 152567, 152597, 152599, 152617, 152623, 152629, 152639, 152641, 152657, 152671, 152681, 152717, 152723, 152729, 152753, 152767, 152777, 152783, 152791, 152809, 152819, 152821, 152833, 152837, 152839, 152843, 152851, 152857, 152879, 152897, 152899, 152909, 152939, 152941, 152947, 152953, 152959, 152981, 152989, 152993, 153001, 153059, 153067, 153071, 153073, 153077, 153089, 153107, 153113, 153133, 153137, 153151, 153191, 153247, 153259, 153269, 153271, 153277, 153281, 153287, 153313, 153319, 153337, 153343, 153353, 153359, 153371, 153379, 153407, 153409, 153421, 153427, 153437, 153443, 153449, 153457]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 151929 ≤ q) (hh : q < 153469) :
    q ∈ p01 := by
  exact listed (lo := 151929) (hi := 153469) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 151929 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 153469 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 133) ≤ (151929 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B73
