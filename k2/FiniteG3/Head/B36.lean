import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 60976 through 62925

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B36

def p00 : List ℕ := [61001, 61007, 61027, 61031, 61043, 61051, 61057, 61091, 61099, 61121, 61129, 61141, 61151, 61153, 61169, 61211, 61223, 61231, 61253, 61261, 61283, 61291, 61297, 61331, 61333, 61339, 61343, 61357, 61363, 61379, 61381, 61403, 61409, 61417, 61441, 61463, 61469, 61471, 61483, 61487, 61493, 61507, 61511, 61519, 61543, 61547, 61553, 61559, 61561, 61583, 61603, 61609, 61613, 61627, 61631, 61637, 61643, 61651, 61657, 61667, 61673, 61681, 61687, 61703, 61717, 61723, 61729, 61751, 61757, 61781, 61813, 61819, 61837, 61843, 61861, 61871, 61879, 61909, 61927, 61933, 61949, 61961, 61967, 61979, 61981, 61987, 61991, 62003, 62011, 62017, 62039, 62047, 62053, 62057, 62071, 62081, 62099, 62119, 62129, 62131, 62137, 62141, 62143, 62171, 62189, 62191, 62201, 62207, 62213, 62219, 62233, 62273, 62297, 62299, 62303, 62311, 62323, 62327, 62347, 62351, 62383, 62401, 62417, 62423, 62459, 62467, 62473, 62477]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 60976 ≤ q) (hh : q < 62483) :
    q ∈ p00 := by
  exact listed (lo := 60976) (hi := 62483) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 60976 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 62483 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 162) ≤ (60976 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [62483, 62497, 62501, 62507, 62533, 62539, 62549, 62563, 62581, 62591, 62597, 62603, 62617, 62627, 62633, 62639, 62653, 62659, 62683, 62687, 62701, 62723, 62731, 62743, 62753, 62761, 62773, 62791, 62801, 62819, 62827, 62851, 62861, 62869, 62873, 62897, 62903, 62921]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 62483 ≤ q) (hh : q < 62926) :
    q ∈ p01 := by
  exact listed (lo := 62483) (hi := 62926) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 62483 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 62926 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 162) ≤ (62483 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B36
