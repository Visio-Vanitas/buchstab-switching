import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 47353 through 48916

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B28

def p00 : List ℕ := [47353, 47363, 47381, 47387, 47389]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 47353 ≤ q) (hh : q < 47401) :
    q ∈ p00 := by
  exact listed (lo := 47353) (hi := 47401) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 47353 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 47401 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 171) ≤ (47353 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [47407, 47417, 47419, 47431, 47441, 47459, 47491, 47497, 47501, 47507, 47513, 47521, 47527, 47533, 47543, 47563, 47569, 47581, 47591, 47599, 47609, 47623, 47629, 47639, 47653, 47657, 47659, 47681, 47699, 47701, 47711, 47713, 47717, 47737, 47741, 47743, 47777, 47779, 47791, 47797, 47807, 47809, 47819, 47837, 47843, 47857, 47869, 47881, 47903, 47911, 47917, 47933, 47939, 47947, 47951, 47963, 47969, 47977, 47981, 48017, 48023, 48029, 48049, 48073, 48079, 48091, 48109, 48119, 48121, 48131, 48157, 48163, 48179, 48187, 48193, 48197, 48221, 48239, 48247, 48259, 48271, 48281, 48299, 48311, 48313, 48337, 48341, 48353, 48371, 48383, 48397, 48407, 48409, 48413, 48437, 48449, 48463, 48473, 48479, 48481, 48487, 48491, 48497, 48523, 48527, 48533, 48539, 48541, 48563, 48571, 48589, 48593, 48611, 48619, 48623, 48647, 48649, 48661, 48673, 48677, 48679, 48731, 48733, 48751, 48757, 48761, 48767, 48779]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 47401 ≤ q) (hh : q < 48781) :
    q ∈ p01 := by
  exact listed (lo := 47401) (hi := 48781) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 47401 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 48781 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 170) ≤ (47401 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := [48781, 48787, 48799, 48809, 48817, 48821, 48823, 48847, 48857, 48859, 48869, 48871, 48883, 48889, 48907]

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 48781 ≤ q) (hh : q < 48917) :
    q ∈ p02 := by
  exact listed (lo := 48781) (hi := 48917) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 48781 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 48917 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 170) ≤ (48781 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B28
