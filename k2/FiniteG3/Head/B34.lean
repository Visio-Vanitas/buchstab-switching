import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 57255 through 59085

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B34

def p00 : List ℕ := [57259, 57269, 57271, 57283, 57287, 57301, 57329, 57331, 57347, 57349, 57367, 57373, 57383, 57389, 57397, 57413, 57427, 57457, 57467, 57487, 57493, 57503, 57527, 57529, 57557, 57559, 57571, 57587, 57593, 57601, 57637, 57641, 57649, 57653, 57667, 57679, 57689, 57697, 57709, 57713, 57719, 57727, 57731, 57737, 57751, 57773, 57781, 57787, 57791, 57793, 57803, 57809, 57829, 57839, 57847, 57853, 57859, 57881, 57899, 57901, 57917, 57923, 57943, 57947, 57973, 57977, 57991, 58013, 58027, 58031, 58043, 58049, 58057, 58061, 58067, 58073, 58099, 58109, 58111, 58129, 58147, 58151, 58153, 58169, 58171, 58189, 58193, 58199, 58207, 58211, 58217, 58229, 58231, 58237, 58243, 58271, 58309, 58313, 58321, 58337, 58363, 58367, 58369, 58379, 58391, 58393, 58403, 58411, 58417, 58427, 58439, 58441, 58451, 58453, 58477, 58481, 58511, 58537, 58543, 58549, 58567, 58573, 58579, 58601, 58603, 58613, 58631, 58657]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 57255 ≤ q) (hh : q < 58661) :
    q ∈ p00 := by
  exact listed (lo := 57255) (hi := 58661) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 57255 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 58661 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 164) ≤ (57255 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [58661, 58679, 58687, 58693, 58699, 58711, 58727, 58733, 58741, 58757, 58763, 58771, 58787, 58789, 58831, 58889, 58897, 58901, 58907, 58909, 58913, 58921, 58937, 58943, 58963, 58967, 58979, 58991, 58997, 59009, 59011, 59021, 59023, 59029, 59051, 59053, 59063, 59069, 59077, 59083]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 58661 ≤ q) (hh : q < 59086) :
    q ∈ p01 := by
  exact listed (lo := 58661) (hi := 59086) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 58661 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 59086 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 164) ≤ (58661 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B34
