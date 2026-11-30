import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 50481 through 52095

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B30

def p00 : List ℕ := [50497, 50503, 50513, 50527, 50539, 50543, 50549, 50551, 50581, 50587, 50591, 50593, 50599, 50627, 50647, 50651, 50671, 50683, 50707, 50723, 50741, 50753, 50767, 50773, 50777, 50789, 50821, 50833, 50839, 50849, 50857, 50867, 50873, 50891, 50893, 50909, 50923, 50929, 50951, 50957, 50969, 50971, 50989, 50993, 51001, 51031, 51043, 51047, 51059, 51061, 51071, 51109, 51131, 51133, 51137, 51151, 51157, 51169, 51193, 51197, 51199, 51203, 51217, 51229, 51239, 51241, 51257, 51263, 51283, 51287, 51307, 51329, 51341, 51343, 51347, 51349, 51361, 51383, 51407, 51413, 51419, 51421, 51427, 51431, 51437, 51439, 51449, 51461, 51473, 51479, 51481, 51487, 51503, 51511, 51517, 51521, 51539, 51551, 51563, 51577, 51581, 51593, 51599, 51607, 51613, 51631, 51637, 51647, 51659, 51673, 51679, 51683, 51691, 51713, 51719, 51721, 51749, 51767, 51769, 51787, 51797, 51803, 51817, 51827, 51829, 51839, 51853, 51859]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 50481 ≤ q) (hh : q < 51869) :
    q ∈ p00 := by
  exact listed (lo := 50481) (hi := 51869) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 50481 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 51869 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 168) ≤ (50481 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [51869, 51871, 51893, 51899, 51907, 51913, 51929, 51941, 51949, 51971, 51973, 51977, 51991, 52009, 52021, 52027, 52051, 52057, 52067, 52069, 52081]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 51869 ≤ q) (hh : q < 52096) :
    q ∈ p01 := by
  exact listed (lo := 51869) (hi := 52096) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 51869 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 52096 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 168) ≤ (51869 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B30
