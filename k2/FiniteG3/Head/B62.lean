import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 121123 through 123376

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B62

def p00 : List ℕ := [121123, 121139, 121151, 121157, 121169, 121171, 121181, 121189, 121229, 121259, 121267, 121271, 121283, 121291, 121309, 121313, 121321, 121327, 121333, 121343, 121349, 121351, 121357, 121367, 121369, 121379, 121403, 121421, 121439, 121441, 121447, 121453, 121469, 121487, 121493, 121501, 121507, 121523, 121531, 121547, 121553, 121559, 121571, 121577, 121579, 121591, 121607, 121609, 121621, 121631, 121633, 121637, 121661, 121687, 121697, 121711, 121721, 121727, 121763, 121787, 121789, 121843, 121853, 121867]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 121123 ≤ q) (hh : q < 121882) :
    q ∈ p00 := by
  exact listed (lo := 121123) (hi := 121882) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 121123 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 121882 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 141) ≤ (121123 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [121883, 121889, 121909, 121921, 121931, 121937, 121949, 121951, 121963, 121967, 121993, 121997, 122011, 122021, 122027, 122029, 122033, 122039, 122041, 122051, 122053, 122069, 122081, 122099, 122117, 122131, 122147, 122149, 122167, 122173, 122201, 122203, 122207, 122209, 122219, 122231, 122251, 122263, 122267, 122273, 122279, 122299, 122321, 122323, 122327, 122347, 122363, 122387, 122389, 122393, 122399, 122401, 122443, 122449, 122453, 122471, 122477, 122489, 122497, 122501, 122503, 122509, 122527, 122533, 122557, 122561, 122579, 122597, 122599, 122609, 122611, 122651, 122653, 122663, 122693, 122701, 122719, 122741, 122743, 122753, 122761, 122777, 122789, 122819, 122827, 122833, 122839, 122849, 122861, 122867, 122869, 122887, 122891, 122921, 122929, 122939, 122953, 122957, 122963, 122971, 123001, 123007, 123017, 123031, 123049, 123059, 123077, 123083, 123091, 123113, 123121, 123127, 123143, 123169, 123191, 123203, 123209, 123217, 123229, 123239, 123259, 123269, 123289, 123307, 123311, 123323, 123341, 123373]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 121882 ≤ q) (hh : q < 123377) :
    q ∈ p01 := by
  exact listed (lo := 121882) (hi := 123377) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 121882 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 123377 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 140) ≤ (121882 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B62
