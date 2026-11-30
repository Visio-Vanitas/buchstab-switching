import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Head prime bands 9223 through 11496

Prime-list completeness and coefficients for consecutive head bands.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Head.B11

def p00 : List ℕ := [9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511]

theorem complete00 (q : ℕ) (hp : q.Prime) (hl : 9223 ≤ q) (hh : q < 9518) :
    q ∈ p00 := by
  exact listed (lo := 9223) (hi := 9518) (qs := p00) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p00.all fun p => 9223 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 9518 ≤ 10000000) h hq) hl hh hp

theorem weight00 : weightEnd ^ (scale - 222) ≤ (9223 : ℕ)^scale := by decide +kernel

def p01 : List ℕ := [9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817]

theorem complete01 (q : ℕ) (hp : q.Prime) (hl : 9518 ≤ q) (hh : q < 9822) :
    q ∈ p01 := by
  exact listed (lo := 9518) (hi := 9822) (qs := p01) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p01.all fun p => 9518 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 9822 ≤ 10000000) h hq) hl hh hp

theorem weight01 : weightEnd ^ (scale - 221) ≤ (9518 : ℕ)^scale := by decide +kernel

def p02 : List ℕ := [9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133]

theorem complete02 (q : ℕ) (hp : q.Prime) (hl : 9822 ≤ q) (hh : q < 10136) :
    q ∈ p02 := by
  exact listed (lo := 9822) (hi := 10136) (qs := p02) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p02.all fun p => 9822 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 10136 ≤ 10000000) h hq) hl hh hp

theorem weight02 : weightEnd ^ (scale - 220) ≤ (9822 : ℕ)^scale := by decide +kernel

def p03 : List ℕ := [10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459]

theorem complete03 (q : ℕ) (hp : q.Prime) (hl : 10136 ≤ q) (hh : q < 10460) :
    q ∈ p03 := by
  exact listed (lo := 10136) (hi := 10460) (qs := p03) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p03.all fun p => 10136 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 10460 ≤ 10000000) h hq) hl hh hp

theorem weight03 : weightEnd ^ (scale - 219) ≤ (10136 : ℕ)^scale := by decide +kernel

def p04 : List ℕ := [10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789]

theorem complete04 (q : ℕ) (hp : q.Prime) (hl : 10460 ≤ q) (hh : q < 10795) :
    q ∈ p04 := by
  exact listed (lo := 10460) (hi := 10795) (qs := p04) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p04.all fun p => 10460 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 10795 ≤ 10000000) h hq) hl hh hp

theorem weight04 : weightEnd ^ (scale - 218) ≤ (10460 : ℕ)^scale := by decide +kernel

def p05 : List ℕ := [10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131]

theorem complete05 (q : ℕ) (hp : q.Prime) (hl : 10795 ≤ q) (hh : q < 11140) :
    q ∈ p05 := by
  exact listed (lo := 10795) (hi := 11140) (qs := p05) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p05.all fun p => 10795 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 11140 ≤ 10000000) h hq) hl hh hp

theorem weight05 : weightEnd ^ (scale - 217) ≤ (10795 : ℕ)^scale := by decide +kernel

def p06 : List ℕ := [11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491]

theorem complete06 (q : ℕ) (hp : q.Prime) (hl : 11140 ≤ q) (hh : q < 11497) :
    q ∈ p06 := by
  exact listed (lo := 11140) (hi := 11497) (qs := p06) (ps := PrimeBase.divisors)
    (by decide +kernel)
    (fun p hm => of_decide_eq_true (List.all_eq_true.mp
      (by decide : (p06.all fun p => 11140 ≤ p) = true) p hm))
    (fun _ h hq => PrimeBase.complete (by decide : 11497 ≤ 10000000) h hq) hl hh hp

theorem weight06 : weightEnd ^ (scale - 216) ≤ (11140 : ℕ)^scale := by decide +kernel

end FiniteG3.Head.B11
