import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 52096 through 53761

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B31

def p00 : List ℕ := [52103, 52121, 52127, 52147, 52153, 52163, 52177, 52181, 52183, 52189, 52201, 52223, 52237, 52249, 52253, 52259, 52267, 52289, 52291, 52301, 52313, 52321, 52361, 52363, 52369, 52379, 52387, 52391, 52433, 52453, 52457, 52489, 52501, 52511, 52517, 52529, 52541, 52543, 52553, 52561, 52567, 52571, 52579, 52583, 52609, 52627, 52631, 52639, 52667, 52673, 52691, 52697, 52709, 52711, 52721, 52727, 52733, 52747, 52757, 52769, 52783, 52807, 52813, 52817, 52837, 52859, 52861, 52879, 52883, 52889, 52901, 52903, 52919, 52937, 52951, 52957, 52963, 52967, 52973, 52981, 52999, 53003, 53017, 53047, 53051, 53069, 53077, 53087, 53089, 53093, 53101, 53113, 53117, 53129, 53147, 53149, 53161, 53171, 53173, 53189, 53197, 53201, 53231, 53233, 53239, 53267, 53269, 53279, 53281, 53299, 53309, 53323, 53327, 53353, 53359, 53377, 53381, 53401, 53407, 53411, 53419, 53437, 53441, 53453, 53479, 53503, 53507, 53527]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 52096 ≤ q) (hh : q < 53549) :
    q ∈ p00 := by
  exact listed (lo := 52096) (hi := 53549) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 52096 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 53549 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 167) ≤ (52096 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [53549, 53551, 53569, 53591, 53593, 53597, 53609, 53611, 53617, 53623, 53629, 53633, 53639, 53653, 53657, 53681, 53693, 53699, 53717, 53719, 53731, 53759]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 53549 ≤ q) (hh : q < 53762) :
    q ∈ p01 := by
  exact listed (lo := 53549) (hi := 53762) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 53549 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 53762 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 167) ≤ (53549 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B31
