import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 156631 through 158350

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B75

def p00 : List ℕ := [156631, 156641, 156659, 156671, 156677, 156679, 156683, 156691, 156703, 156707, 156719, 156727, 156733, 156749, 156781]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 156631 ≤ q) (hh : q < 156788) :
    q ∈ p00 := by
  exact listed (lo := 156631) (hi := 156788) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 156631 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 156788 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 133) ≤ (156631 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [156797, 156799, 156817, 156823, 156833, 156841, 156887, 156899, 156901, 156913, 156941, 156943, 156967, 156971, 156979, 157007, 157013, 157019, 157037, 157049, 157051, 157057, 157061, 157081, 157103, 157109, 157127, 157133, 157141, 157163, 157177, 157181, 157189, 157207, 157211, 157217, 157219, 157229, 157231, 157243, 157247, 157253, 157259, 157271, 157273, 157277, 157279, 157291, 157303, 157307, 157321, 157327, 157349, 157351, 157363, 157393, 157411, 157427, 157429, 157433, 157457, 157477, 157483, 157489, 157513, 157519, 157523, 157543, 157559, 157561, 157571, 157579, 157627, 157637, 157639, 157649, 157667, 157669, 157679, 157721, 157733, 157739, 157747, 157769, 157771, 157793, 157799, 157813, 157823, 157831, 157837, 157841, 157867, 157877, 157889, 157897, 157901, 157907, 157931, 157933, 157951, 157991, 157999, 158003, 158009, 158017, 158029, 158047, 158071, 158077, 158113, 158129, 158141, 158143, 158161, 158189, 158201, 158209, 158227, 158231, 158233, 158243, 158261, 158269, 158293, 158303, 158329, 158341]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 156788 ≤ q) (hh : q < 158351) :
    q ∈ p01 := by
  exact listed (lo := 156788) (hi := 158351) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 156788 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 158351 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 132) ≤ (156788 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B75
