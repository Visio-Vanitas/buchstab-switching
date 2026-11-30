import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 43037 through 44507

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B26

def p00 : List ℕ := [43037, 43049, 43051, 43063, 43067, 43093, 43103, 43117]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 43037 ≤ q) (hh : q < 43129) :
    q ∈ p00 := by
  exact listed (lo := 43037) (hi := 43129) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 43037 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 43129 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 174) ≤ (43037 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [43133, 43151, 43159, 43177, 43189, 43201, 43207, 43223, 43237, 43261, 43271, 43283, 43291, 43313, 43319, 43321, 43331, 43391, 43397, 43399, 43403, 43411, 43427, 43441, 43451, 43457, 43481, 43487, 43499, 43517, 43541, 43543, 43573, 43577, 43579, 43591, 43597, 43607, 43609, 43613, 43627, 43633, 43649, 43651, 43661, 43669, 43691, 43711, 43717, 43721, 43753, 43759, 43777, 43781, 43783, 43787, 43789, 43793, 43801, 43853, 43867, 43889, 43891, 43913, 43933, 43943, 43951, 43961, 43963, 43969, 43973, 43987, 43991, 43997, 44017, 44021, 44027, 44029, 44041, 44053, 44059, 44071, 44087, 44089, 44101, 44111, 44119, 44123, 44129, 44131, 44159, 44171, 44179, 44189, 44201, 44203, 44207, 44221, 44249, 44257, 44263, 44267, 44269, 44273, 44279, 44281, 44293, 44351, 44357, 44371, 44381, 44383, 44389, 44417, 44449, 44453, 44483, 44491, 44497, 44501, 44507]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 43129 ≤ q) (hh : q < 44508) :
    q ∈ p01 := by
  exact listed (lo := 43129) (hi := 44508) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 43129 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 44508 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 173) ≤ (43129 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B26
