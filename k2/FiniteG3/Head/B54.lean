import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 102233 through 104130

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B54

def p00 : List ℕ := [102233, 102241, 102251, 102253, 102259, 102293, 102299, 102301, 102317, 102329, 102337, 102359, 102367, 102397, 102407, 102409, 102433, 102437, 102451, 102461, 102481, 102497, 102499, 102503, 102523, 102533, 102539, 102547, 102551, 102559, 102563, 102587, 102593, 102607, 102611, 102643, 102647, 102653, 102667, 102673, 102677, 102679, 102701, 102761, 102763, 102769, 102793, 102797, 102811, 102829, 102841, 102859, 102871, 102877, 102881, 102911, 102913, 102929, 102931, 102953, 102967, 102983, 103001, 103007, 103043, 103049, 103067, 103069, 103079, 103087, 103091, 103093, 103099, 103123, 103141, 103171, 103177, 103183, 103217, 103231, 103237, 103289, 103291, 103307, 103319, 103333, 103349, 103357, 103387, 103391, 103393, 103399, 103409, 103421, 103423, 103451, 103457, 103471, 103483, 103511, 103529, 103549, 103553, 103561, 103567, 103573, 103577, 103583, 103591, 103613, 103619, 103643, 103651, 103657, 103669, 103681, 103687, 103699, 103703, 103723, 103769, 103787, 103801, 103811, 103813, 103837, 103841, 103843]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 102233 ≤ q) (hh : q < 103867) :
    q ∈ p00 := by
  exact listed (lo := 102233) (hi := 103867) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 102233 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 103867 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 146) ≤ (102233 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [103867, 103889, 103903, 103913, 103919, 103951, 103963, 103967, 103969, 103979, 103981, 103991, 103993, 103997, 104003, 104009, 104021, 104033, 104047, 104053, 104059, 104087, 104089, 104107, 104113, 104119, 104123]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 103867 ≤ q) (hh : q < 104131) :
    q ∈ p01 := by
  exact listed (lo := 103867) (hi := 104131) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 103867 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 104131 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 146) ≤ (103867 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B54
