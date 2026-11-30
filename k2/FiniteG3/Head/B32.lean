import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 53762 through 55480

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B32

def p00 : List ℕ := [53773, 53777, 53783, 53791, 53813, 53819, 53831, 53849, 53857, 53861, 53881, 53887, 53891, 53897, 53899, 53917, 53923, 53927, 53939, 53951, 53959, 53987, 53993, 54001, 54011, 54013, 54037, 54049, 54059, 54083, 54091, 54101, 54121, 54133, 54139, 54151, 54163, 54167, 54181, 54193, 54217, 54251, 54269, 54277, 54287, 54293, 54311, 54319, 54323, 54331, 54347, 54361, 54367, 54371, 54377, 54401, 54403, 54409, 54413, 54419, 54421, 54437, 54443, 54449, 54469, 54493, 54497, 54499, 54503, 54517, 54521, 54539, 54541, 54547, 54559, 54563, 54577, 54581, 54583, 54601, 54617, 54623, 54629, 54631, 54647, 54667, 54673, 54679, 54709, 54713, 54721, 54727, 54751, 54767, 54773, 54779, 54787, 54799, 54829, 54833, 54851, 54869, 54877, 54881, 54907, 54917, 54919, 54941, 54949, 54959, 54973, 54979, 54983, 55001, 55009, 55021, 55049, 55051, 55057, 55061, 55073, 55079, 55103, 55109, 55117, 55127, 55147, 55163]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 53762 ≤ q) (hh : q < 55171) :
    q ∈ p00 := by
  exact listed (lo := 53762) (hi := 55171) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 53762 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 55171 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 166) ≤ (53762 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [55171, 55201, 55207, 55213, 55217, 55219, 55229, 55243, 55249, 55259, 55291, 55313, 55331, 55333, 55337, 55339, 55343, 55351, 55373, 55381, 55399, 55411, 55439, 55441, 55457, 55469]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 55171 ≤ q) (hh : q < 55481) :
    q ∈ p01 := by
  exact listed (lo := 55171) (hi := 55481) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 55171 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 55481 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 166) ≤ (55171 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B32
